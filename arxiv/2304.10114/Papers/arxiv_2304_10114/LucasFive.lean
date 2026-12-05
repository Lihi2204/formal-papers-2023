module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Elif Tan, "Edge general
   position sets in Fibonacci and Lucas cubes", arXiv:2304.10114,
   https://arxiv.org/abs/2304.10114v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10114.LucasCubes

/-!
# Edge General Position Number of $\Lambda_5$ (Section 4, Proposition 4.7)

This module formalizes Proposition 4.7 of Klavžar and Tan,
*"Edge general position sets in Fibonacci and Lucas cubes"* (`arXiv:2304.10114v1`):

- `edgeGeneralPositionNum_lucasCube_five`: $\mathrm{gp}_e(\Lambda_5) = 7$.
- `not_forall_edgeGeneralPositionNum_lucasCube_eq`: refutes the direct analogue of Conjecture 4.5
  for Lucas cubes, since $\mathrm{gp}_e(\Lambda_5) = 7 > 6 = 2 F_4$.
-/

namespace Papers.arxiv_2304_10114

open SimpleGraph

public section

section LucasFive

private abbrev LucasVert (n : ℕ) := {x : Fin n → Bool // IsLucasString x}

/-- Local decidability of adjacency in `lucasCube n`. -/
local instance instDecidableRelLucasCube (n : ℕ) :
    DecidableRel (lucasCube n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ lucasCube_adj

private def mkL5 (b0 b1 b2 b3 b4 : Bool)
    (h : IsLucasString ![b0, b1, b2, b3, b4] := by decide) :
    LucasVert 5 :=
  ⟨![b0, b1, b2, b3, b4], h⟩

private abbrev lu0 : LucasVert 5 := mkL5 false false false false false
private abbrev lx1 : LucasVert 5 := mkL5 true false false false false
private abbrev lx2 : LucasVert 5 := mkL5 false false true false false
private abbrev lx3 : LucasVert 5 := mkL5 false false false false true
private abbrev lx4 : LucasVert 5 := mkL5 false true false false false
private abbrev lx5 : LucasVert 5 := mkL5 false false false true false
private abbrev ly1 : LucasVert 5 := mkL5 true false true false false
private abbrev ly2 : LucasVert 5 := mkL5 false false true false true
private abbrev ly3 : LucasVert 5 := mkL5 false true false false true
private abbrev ly4 : LucasVert 5 := mkL5 false true false true false
private abbrev ly5 : LucasVert 5 := mkL5 true false false true false

private def lucasX5At : Fin 5 → LucasVert 5 := ![lx1, lx2, lx3, lx4, lx5]
private def lucasY5At : Fin 5 → LucasVert 5 := ![ly1, ly2, ly3, ly4, ly5]

private def LF5 : Finset (Sym2 (LucasVert 5)) :=
  {s(lu0, lx1), s(lu0, lx4), s(lu0, lx2), s(lu0, lx5), s(lu0, lx3)}

private def lucasX5 : Finset (LucasVert 5) := {lx1, lx2, lx3, lx4, lx5}
private def lucasY5 : Finset (LucasVert 5) := {ly1, ly2, ly3, ly4, ly5}

private def lucas5OuterPairs : List (LucasVert 5 × LucasVert 5) :=
  [(lx1, ly1), (ly1, lx2), (lx2, ly2), (ly2, lx3), (lx3, ly3),
   (ly3, lx4), (lx4, ly4), (ly4, lx5), (lx5, ly5), (ly5, lx1)]

private def lucas5Outer : Finset (Sym2 (LucasVert 5)) :=
  (lucas5OuterPairs.map fun p ↦ s(p.1, p.2)).toFinset

private def x7VertPairs : Fin 7 → LucasVert 5 × LucasVert 5 :=
  ![(lu0, lx1), (lu0, lx2), (lu0, lx4), (ly5, lx5), (lx5, ly4), (lx3, ly3), (lx3, ly2)]

private def lucas5X7 : Finset (Sym2 (LucasVert 5)) :=
  Finset.univ.image fun i : Fin 7 ↦ s((x7VertPairs i).1, (x7VertPairs i).2)

private theorem lucas5_adj_class (x y : LucasVert 5) (h : (lucasCube 5).Adj x y) :
    s(x, y) ∈ LF5 ∨ s(x, y) ∈ lucas5Outer := by
  have hall : ∀ a b : LucasVert 5, (lucasCube 5).Adj a b →
      s(a, b) ∈ LF5 ∨ s(a, b) ∈ lucas5Outer := by decide
  exact hall x y h

private theorem lucas5_LF5_card : LF5.card = 5 := by decide

private theorem lucas5_star_mem : ∀ v ∈ lucasX5, s(lu0, v) ∈ LF5 := by decide

private theorem lucas5_star_inj :
    ∀ u ∈ lucasX5, ∀ v ∈ lucasX5, s(lu0, u) = s(lu0, v) → u = v := by decide

private theorem lucas5_star_surj :
    ∀ f ∈ LF5, ∃ a ∈ lucasX5, s(lu0, a) = f := by decide

private theorem lucas5_x_inj : Function.Injective lucasX5At := by decide

private theorem lucas5_x_image : Finset.univ.image lucasX5At = lucasX5 := by decide

private theorem lucas5_outerPairs_prop :
    lucas5OuterPairs.all (fun p ↦
      decide ((p.1 ∈ lucasX5 ∧ p.2 ∈ lucasY5 ∧ hammingDist p.1.1 p.2.1 = 1) ∨
        (p.2 ∈ lucasX5 ∧ p.1 ∈ lucasY5 ∧ hammingDist p.2.1 p.1.1 = 1))) = true := by
  decide

private theorem lucas5_outer_split (u v : LucasVert 5) (h : s(u, v) ∈ lucas5Outer) :
    (u ∈ lucasX5 ∧ v ∈ lucasY5 ∧ hammingDist u.1 v.1 = 1) ∨
    (v ∈ lucasX5 ∧ u ∈ lucasY5 ∧ hammingDist v.1 u.1 = 1) := by
  simp only [lucas5Outer, List.mem_toFinset, List.mem_map] at h
  obtain ⟨p, hp, heq⟩ := h
  have hok := of_decide_eq_true (List.all_eq_true.mp lucas5_outerPairs_prop p hp)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hok
  · exact hok.symm

private theorem lucas5_outer_mem_exists_idx (e : Sym2 (LucasVert 5)) (he : e ∈ lucas5Outer) :
    ∃ i y : Fin 5, (y = i ∨ y = i + 4) ∧
      e = s(lucasX5At i, lucasY5At y) ∧
      hammingDist (lucasX5At i).1 (lucasY5At y).1 = 1 := by
  simp only [lucas5Outer, List.mem_toFinset, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  simp only [lucas5OuterPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, Or.inl rfl, rfl, by decide⟩
  · exact ⟨1, 0, Or.inr rfl, Sym2.eq_swap, by decide⟩
  · exact ⟨1, 1, Or.inl rfl, rfl, by decide⟩
  · exact ⟨2, 1, Or.inr rfl, Sym2.eq_swap, by decide⟩
  · exact ⟨2, 2, Or.inl rfl, rfl, by decide⟩
  · exact ⟨3, 2, Or.inr rfl, Sym2.eq_swap, by decide⟩
  · exact ⟨3, 3, Or.inl rfl, rfl, by decide⟩
  · exact ⟨4, 3, Or.inr rfl, Sym2.eq_swap, by decide⟩
  · exact ⟨4, 4, Or.inl rfl, rfl, by decide⟩
  · exact ⟨0, 4, Or.inr rfl, Sym2.eq_swap, by decide⟩

private theorem lucas5_case1_star :
    ∀ u ∈ lucasX5, ∀ y ∈ lucasY5, hammingDist u.1 y.1 = 1 →
      ∃ c ∈ lucasX5, c ≠ u ∧ hammingDist c.1 y.1 = 3 := by decide

private theorem lucas5_x_mem_idx (a : LucasVert 5) (ha : a ∈ lucasX5) :
    ∃ i : Fin 5, lucasX5At i = a := by
  rw [← lucas5_x_image, Finset.mem_image] at ha
  obtain ⟨i, _, hi⟩ := ha
  exact ⟨i, hi⟩

private theorem lucas5_case2_elim_idx :
    ∀ c i y : Fin 5, i ≠ c → hammingDist (lucasX5At i).1 (lucasY5At y).1 = 1 →
      ∃ j : Fin 5, j ≠ c ∧ j ≠ i ∧ hammingDist (lucasX5At j).1 (lucasY5At y).1 = 3 := by
  decide

private theorem lucas5_case3_elim_idx (c₁ : Fin 5) :
    ∀ c₂ i y : Fin 5, c₁ < c₂ → i ≠ c₁ → i ≠ c₂ →
      hammingDist (lucasX5At i).1 (lucasY5At y).1 = 1 →
      ∃ j : Fin 5, j ≠ c₁ ∧ j ≠ c₂ ∧ j ≠ i ∧
        hammingDist (lucasX5At j).1 (lucasY5At y).1 = 3 := by
  fin_cases c₁ <;> decide

private theorem lucas5_case6_cov :
    lucas5Outer ⊆
      ({s(ly1, lx2), s(lx2, ly2), s(ly2, lx3), s(lx3, ly3)} : Finset _) ∪
      ({s(ly3, lx4), s(lx4, ly4), s(ly4, lx5), s(lx5, ly5)} : Finset _) ∪
      ({s(ly5, lx1), s(lx1, ly1), s(ly1, lx2), s(lx2, ly2)} : Finset _) := by decide

private theorem lucas5_case6_geod1 :
    (lucasCube 5).Adj ly1 lx2 ∧ (lucasCube 5).Adj lx2 ly2 ∧
    (lucasCube 5).Adj ly2 lx3 ∧ (lucasCube 5).Adj lx3 ly3 ∧
    hammingDist ly1.1 ly3.1 = 4 := by decide

private theorem lucas5_case6_geod2 :
    (lucasCube 5).Adj ly3 lx4 ∧ (lucasCube 5).Adj lx4 ly4 ∧
    (lucasCube 5).Adj ly4 lx5 ∧ (lucasCube 5).Adj lx5 ly5 ∧
    hammingDist ly3.1 ly5.1 = 4 := by decide

private theorem lucas5_case6_geod3 :
    (lucasCube 5).Adj ly5 lx1 ∧ (lucasCube 5).Adj lx1 ly1 ∧
    (lucasCube 5).Adj ly1 lx2 ∧ (lucasCube 5).Adj lx2 ly2 ∧
    hammingDist ly5.1 ly2.1 = 4 := by decide

private theorem lucas5_case5_spec :
    ∀ k : Fin 5,
      s(lu0, lucasX5At k) = s(lu0, lucasX5At k) ∧
      (lucasCube 5).Adj (lucasY5At k) (lucasX5At (k + 1)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 1)) (lucasY5At (k + 1)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 1)) (lucasX5At (k + 2)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 2)) (lucasY5At (k + 2)) ∧
      hammingDist (lucasY5At k).1 (lucasY5At (k + 2)).1 = 4 ∧
      (lucasCube 5).Adj (lucasY5At (k + 2)) (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 3)) (lucasY5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 3)) (lucasX5At (k + 4)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 4)) (lucasY5At (k + 4)) ∧
      hammingDist (lucasY5At (k + 2)).1 (lucasY5At (k + 4)).1 = 4 ∧
      lucas5Outer ⊆
        {s(lucasX5At k, lucasY5At k), s(lucasX5At k, lucasY5At (k + 4))} ∪
        {s(lucasY5At k, lucasX5At (k + 1)), s(lucasX5At (k + 1), lucasY5At (k + 1)),
         s(lucasY5At (k + 1), lucasX5At (k + 2)), s(lucasX5At (k + 2), lucasY5At (k + 2))} ∪
        {s(lucasY5At (k + 2), lucasX5At (k + 3)), s(lucasX5At (k + 3), lucasY5At (k + 3)),
         s(lucasY5At (k + 3), lucasX5At (k + 4)), s(lucasX5At (k + 4), lucasY5At (k + 4))} := by
  decide

private theorem lucas5_case4_consec_spec :
    ∀ k : Fin 5,
      lucasX5At k ≠ lucasX5At (k + 1) ∧
      (lucasCube 5).Adj lu0 (lucasX5At k) ∧ (lucasCube 5).Adj lu0 (lucasX5At (k + 1)) ∧
      (lucasCube 5).Adj (lucasX5At k) (lucasY5At (k + 4)) ∧
      hammingDist (lucasX5At (k + 1)).1 (lucasY5At (k + 4)).1 = 3 ∧
      (lucasCube 5).Adj (lucasX5At (k + 1)) (lucasY5At (k + 1)) ∧
      hammingDist (lucasX5At k).1 (lucasY5At (k + 1)).1 = 3 ∧
      (lucasCube 5).Adj (lucasY5At k) (lucasX5At k) ∧
      (lucasCube 5).Adj (lucasY5At k) (lucasX5At (k + 1)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 1)) (lucasX5At (k + 2)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 2)) (lucasY5At (k + 2)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 2)) (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 3)) (lucasY5At (k + 3)) ∧
      hammingDist (lucasY5At (k + 1)).1 (lucasY5At (k + 3)).1 = 4 ∧
      (lucasCube 5).Adj (lucasY5At (k + 2)) (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 3)) (lucasY5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 3)) (lucasX5At (k + 4)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 4)) (lucasY5At (k + 4)) ∧
      hammingDist (lucasY5At (k + 2)).1 (lucasY5At (k + 4)).1 = 4 ∧
      (lucasCube 5).Adj lu0 (lucasX5At (k + 2)) ∧
      (lucasCube 5).Adj lu0 (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj lu0 (lucasX5At (k + 4)) ∧
      hammingDist (lucasY5At k).1 (lucasY5At (k + 2)).1 = 4 ∧
      hammingDist (lucasY5At k).1 (lucasY5At (k + 3)).1 = 4 ∧
      s(lucasY5At k, lucasX5At k) ≠ s(lu0, lucasX5At k) ∧
      s(lucasY5At k, lucasX5At (k + 1)) ≠ s(lu0, lucasX5At (k + 1)) ∧
      (let m1 := s(lucasX5At (k + 2), lucasY5At (k + 2))
       let m2 := s(lucasY5At (k + 2), lucasX5At (k + 3))
       let m3 := s(lucasX5At (k + 3), lucasY5At (k + 3))
       let m4 := s(lucasY5At (k + 3), lucasX5At (k + 4))
       let f1 := s(lucasY5At k, lucasX5At k)
       let f2 := s(lu0, lucasX5At k)
       let f3 := s(lucasY5At k, lucasX5At (k + 1))
       let f4 := s(lu0, lucasX5At (k + 1))
       (m1 ≠ f1 ∧ m1 ≠ f2 ∧ m1 ≠ f3 ∧ m1 ≠ f4) ∧
       (m2 ≠ f1 ∧ m2 ≠ f2 ∧ m2 ≠ f3 ∧ m2 ≠ f4) ∧
       (m3 ≠ f1 ∧ m3 ≠ f2 ∧ m3 ≠ f3 ∧ m3 ≠ f4) ∧
       (m4 ≠ f1 ∧ m4 ≠ f2 ∧ m4 ≠ f3 ∧ m4 ≠ f4)) ∧
      lucas5Outer ⊆
        {s(lucasX5At k, lucasY5At (k + 4)), s(lucasX5At (k + 1), lucasY5At (k + 1))} ∪
        {s(lucasY5At k, lucasX5At k), s(lucasY5At k, lucasX5At (k + 1))} ∪
        {s(lucasY5At (k + 1), lucasX5At (k + 2)), s(lucasX5At (k + 4), lucasY5At (k + 4))} ∪
        {s(lucasX5At (k + 2), lucasY5At (k + 2)),
         s(lucasY5At (k + 2), lucasX5At (k + 3)),
         s(lucasX5At (k + 3), lucasY5At (k + 3)),
         s(lucasY5At (k + 3), lucasX5At (k + 4))} := by
  have h1 : ∀ k : Fin 5,
      lucasX5At k ≠ lucasX5At (k + 1) ∧
      (lucasCube 5).Adj lu0 (lucasX5At k) ∧ (lucasCube 5).Adj lu0 (lucasX5At (k + 1)) ∧
      (lucasCube 5).Adj (lucasX5At k) (lucasY5At (k + 4)) ∧
      hammingDist (lucasX5At (k + 1)).1 (lucasY5At (k + 4)).1 = 3 ∧
      (lucasCube 5).Adj (lucasX5At (k + 1)) (lucasY5At (k + 1)) ∧
      hammingDist (lucasX5At k).1 (lucasY5At (k + 1)).1 = 3 ∧
      (lucasCube 5).Adj (lucasY5At k) (lucasX5At k) ∧
      (lucasCube 5).Adj (lucasY5At k) (lucasX5At (k + 1)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 1)) (lucasX5At (k + 2)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 2)) (lucasY5At (k + 2)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 2)) (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 3)) (lucasY5At (k + 3)) ∧
      hammingDist (lucasY5At (k + 1)).1 (lucasY5At (k + 3)).1 = 4 ∧
      (lucasCube 5).Adj (lucasY5At (k + 2)) (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 3)) (lucasY5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 3)) (lucasX5At (k + 4)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 4)) (lucasY5At (k + 4)) ∧
      hammingDist (lucasY5At (k + 2)).1 (lucasY5At (k + 4)).1 = 4 ∧
      (lucasCube 5).Adj lu0 (lucasX5At (k + 2)) ∧
      (lucasCube 5).Adj lu0 (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj lu0 (lucasX5At (k + 4)) ∧
      hammingDist (lucasY5At k).1 (lucasY5At (k + 2)).1 = 4 ∧
      hammingDist (lucasY5At k).1 (lucasY5At (k + 3)).1 = 4 := by
    decide
  have h2 : ∀ k : Fin 5,
      s(lucasY5At k, lucasX5At k) ≠ s(lu0, lucasX5At k) ∧
      s(lucasY5At k, lucasX5At (k + 1)) ≠ s(lu0, lucasX5At (k + 1)) := by
    decide
  have h3a : ∀ k : Fin 5,
      s(lucasX5At (k + 2), lucasY5At (k + 2)) ≠ s(lucasY5At k, lucasX5At k) ∧
      s(lucasX5At (k + 2), lucasY5At (k + 2)) ≠ s(lu0, lucasX5At k) ∧
      s(lucasX5At (k + 2), lucasY5At (k + 2)) ≠ s(lucasY5At k, lucasX5At (k + 1)) ∧
      s(lucasX5At (k + 2), lucasY5At (k + 2)) ≠ s(lu0, lucasX5At (k + 1)) ∧
      s(lucasY5At (k + 2), lucasX5At (k + 3)) ≠ s(lucasY5At k, lucasX5At k) ∧
      s(lucasY5At (k + 2), lucasX5At (k + 3)) ≠ s(lu0, lucasX5At k) ∧
      s(lucasY5At (k + 2), lucasX5At (k + 3)) ≠ s(lucasY5At k, lucasX5At (k + 1)) ∧
      s(lucasY5At (k + 2), lucasX5At (k + 3)) ≠ s(lu0, lucasX5At (k + 1)) := by
    decide
  have h3b : ∀ k : Fin 5,
      s(lucasX5At (k + 3), lucasY5At (k + 3)) ≠ s(lucasY5At k, lucasX5At k) ∧
      s(lucasX5At (k + 3), lucasY5At (k + 3)) ≠ s(lu0, lucasX5At k) ∧
      s(lucasX5At (k + 3), lucasY5At (k + 3)) ≠ s(lucasY5At k, lucasX5At (k + 1)) ∧
      s(lucasX5At (k + 3), lucasY5At (k + 3)) ≠ s(lu0, lucasX5At (k + 1)) ∧
      s(lucasY5At (k + 3), lucasX5At (k + 4)) ≠ s(lucasY5At k, lucasX5At k) ∧
      s(lucasY5At (k + 3), lucasX5At (k + 4)) ≠ s(lu0, lucasX5At k) ∧
      s(lucasY5At (k + 3), lucasX5At (k + 4)) ≠ s(lucasY5At k, lucasX5At (k + 1)) ∧
      s(lucasY5At (k + 3), lucasX5At (k + 4)) ≠ s(lu0, lucasX5At (k + 1)) := by
    decide
  have h4 : ∀ k : Fin 5,
      lucas5Outer ⊆
        {s(lucasX5At k, lucasY5At (k + 4)), s(lucasX5At (k + 1), lucasY5At (k + 1))} ∪
        {s(lucasY5At k, lucasX5At k), s(lucasY5At k, lucasX5At (k + 1))} ∪
        {s(lucasY5At (k + 1), lucasX5At (k + 2)), s(lucasX5At (k + 4), lucasY5At (k + 4))} ∪
        {s(lucasX5At (k + 2), lucasY5At (k + 2)),
         s(lucasY5At (k + 2), lucasX5At (k + 3)),
         s(lucasX5At (k + 3), lucasY5At (k + 3)),
         s(lucasY5At (k + 3), lucasX5At (k + 4))} := by
    decide
  intro k
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16,
    p17, p18, p19, p20, p21, p22, p23, p24⟩ := h1 k
  obtain ⟨q1, q2⟩ := h2 k
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h3a k
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h3b k
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16,
    p17, p18, p19, p20, p21, p22, p23, p24, q1, q2, ?_, h4 k⟩
  dsimp only
  exact ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩⟩

private theorem lucas5_case4_nonconsec_spec :
    ∀ k : Fin 5,
      lucasX5At k ≠ lucasX5At (k + 2) ∧
      (lucasCube 5).Adj (lucasX5At k) (lucasY5At (k + 4)) ∧
      hammingDist (lucasX5At (k + 2)).1 (lucasY5At (k + 4)).1 = 3 ∧
      (lucasCube 5).Adj (lucasX5At k) (lucasY5At k) ∧
      hammingDist (lucasX5At (k + 2)).1 (lucasY5At k).1 = 3 ∧
      (lucasCube 5).Adj (lucasX5At (k + 2)) (lucasY5At (k + 1)) ∧
      hammingDist (lucasX5At k).1 (lucasY5At (k + 1)).1 = 3 ∧
      (lucasCube 5).Adj (lucasX5At (k + 2)) (lucasY5At (k + 2)) ∧
      hammingDist (lucasX5At k).1 (lucasY5At (k + 2)).1 = 3 ∧
      (lucasCube 5).Adj (lucasY5At (k + 2)) (lucasX5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 3)) (lucasY5At (k + 3)) ∧
      (lucasCube 5).Adj (lucasY5At (k + 3)) (lucasX5At (k + 4)) ∧
      (lucasCube 5).Adj (lucasX5At (k + 4)) (lucasY5At (k + 4)) ∧
      hammingDist (lucasY5At (k + 2)).1 (lucasY5At (k + 4)).1 = 4 ∧
      lucas5Outer ⊆
        {s(lucasX5At k, lucasY5At (k + 4)), s(lucasX5At k, lucasY5At k),
         s(lucasX5At (k + 2), lucasY5At (k + 1)), s(lucasX5At (k + 2), lucasY5At (k + 2))} ∪
        {s(lucasY5At k, lucasX5At (k + 1)), s(lucasX5At (k + 1), lucasY5At (k + 1))} ∪
        {s(lucasY5At (k + 2), lucasX5At (k + 3)), s(lucasX5At (k + 3), lucasY5At (k + 3)),
         s(lucasY5At (k + 3), lucasX5At (k + 4)), s(lucasX5At (k + 4), lucasY5At (k + 4))} := by
  decide

private theorem lucas5_case4_pair_dichotomy (i j : Fin 5) (hij : i ≠ j) :
    (∃ k : Fin 5, (i = k ∧ j = k + 1) ∨ (j = k ∧ i = k + 1)) ∨
    (∃ k : Fin 5, (i = k ∧ j = k + 2) ∨ (j = k ∧ i = k + 2)) := by
  revert hij
  fin_cases i <;> fin_cases j <;> decide

private theorem lucas5_x7_mem_edgeSet :
    ∀ i : Fin 7, s((x7VertPairs i).1, (x7VertPairs i).2) ∈ (lucasCube 5).edgeSet := by decide

private theorem lucas5_x7_card : lucas5X7.card = 7 := by decide

private def x7GeodBad (b1 b2 b3 : Bool) (i j k : Fin 7) : Bool :=
  let p1 := if b1 then x7VertPairs i else (x7VertPairs i).swap
  let p2 := if b2 then x7VertPairs j else (x7VertPairs j).swap
  let p3 := if b3 then x7VertPairs k else (x7VertPairs k).swap
  decide (i = j ∨ i = k ∨ j = k ∨
    1 + hammingDist p1.2.1 p2.1.1 + 1 + hammingDist p2.2.1 p3.1.1 + 1 ≠
      hammingDist p1.1.1 p3.2.1)

private theorem lucas5_x7_triple_bad (b1 b2 b3 : Bool) (i : Fin 7) :
    ∀ j k : Fin 7, x7GeodBad b1 b2 b3 i j k = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> fin_cases i <;> decide

private theorem lucas5_x7_not_geod3 {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b1 b2 b3 : Bool) :
    let p1 := if b1 then x7VertPairs i else (x7VertPairs i).swap
    let p2 := if b2 then x7VertPairs j else (x7VertPairs j).swap
    let p3 := if b3 then x7VertPairs k else (x7VertPairs k).swap
    1 + hammingDist p1.2.1 p2.1.1 + 1 + hammingDist p2.2.1 p3.1.1 + 1 ≠
      hammingDist p1.1.1 p3.2.1 := by
  have h := of_decide_eq_true (lucas5_x7_triple_bad b1 b2 b3 i j k)
  rcases h with hEq | hEq | hEq | hne
  · exact False.elim (hij hEq)
  · exact False.elim (hik hEq)
  · exact False.elim (hjk hEq)
  · exact hne

private theorem walk_one_edge_split {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v)
    {e : Sym2 V} (hq : e ∈ q.edges) :
    ∃ x y : V, G.Adj x y ∧ s(x, y) = e ∧
      G.Reachable u x ∧ G.Reachable y v ∧ G.dist u x + 1 + G.dist y v ≤ q.length := by
  induction q with
  | nil => simp at hq
  | @cons a w b hadj q' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hq
    rcases hq with hEq | hmem
    · refine ⟨a, w, hadj, hEq.symm, Reachable.refl a, q'.reachable, ?_⟩
      simp only [Walk.length_cons, SimpleGraph.dist_self, zero_add]
      have hdist := dist_le q'
      omega
    · obtain ⟨x, y, hxy, hse, hrx, hry, hle⟩ := ih hmem
      refine ⟨x, y, hxy, hse, hadj.reachable.trans hrx, hry, ?_⟩
      have htri : G.dist a x ≤ 1 + G.dist w x := by
        calc G.dist a x ≤ G.dist a w + G.dist w x := hadj.reachable.dist_triangle_left x
          _ = 1 + G.dist w x := by rw [G.dist_eq_one_iff_adj.mpr hadj]
      simp only [Walk.length_cons]
      omega

private theorem walk_two_edges_split {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v)
    {e₁ e₂ : Sym2 V} (h12 : e₁ ≠ e₂) (hq₁ : e₁ ∈ q.edges) (hq₂ : e₂ ∈ q.edges) :
    ∃ x₁ y₁ x₂ y₂ : V,
      G.Adj x₁ y₁ ∧ G.Adj x₂ y₂ ∧
      ((s(x₁, y₁) = e₁ ∧ s(x₂, y₂) = e₂) ∨ (s(x₁, y₁) = e₂ ∧ s(x₂, y₂) = e₁)) ∧
      G.Reachable u x₁ ∧ G.Reachable y₁ x₂ ∧ G.Reachable y₂ v ∧
      G.dist u x₁ + 1 + G.dist y₁ x₂ + 1 + G.dist y₂ v ≤ q.length := by
  induction q with
  | nil => simp at hq₁
  | @cons a w b hadj q' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hq₁ hq₂
    rcases hq₁ with h1 | h1 <;> rcases hq₂ with h2 | h2
    · exact False.elim (h12 (h1.trans h2.symm))
    · obtain ⟨x₂, y₂, hxy₂, hse₂, hrx₂, hry₂, hle₂⟩ := walk_one_edge_split q' h2
      refine ⟨a, w, x₂, y₂, hadj, hxy₂, Or.inl ⟨h1.symm, hse₂⟩,
        Reachable.refl a, hrx₂, hry₂, ?_⟩
      simp only [Walk.length_cons, SimpleGraph.dist_self, zero_add]
      omega
    · obtain ⟨x₂, y₂, hxy₂, hse₂, hrx₂, hry₂, hle₂⟩ := walk_one_edge_split q' h1
      refine ⟨a, w, x₂, y₂, hadj, hxy₂, Or.inr ⟨h2.symm, hse₂⟩,
        Reachable.refl a, hrx₂, hry₂, ?_⟩
      simp only [Walk.length_cons, SimpleGraph.dist_self, zero_add]
      omega
    · obtain ⟨x₁, y₁, x₂, y₂, ha1, ha2, hpair, hr1, hr12, hr2, hle⟩ := ih h1 h2
      refine ⟨x₁, y₁, x₂, y₂, ha1, ha2, hpair, hadj.reachable.trans hr1, hr12, hr2, ?_⟩
      have htri : G.dist a x₁ ≤ 1 + G.dist w x₁ := by
        calc G.dist a x₁ ≤ G.dist a w + G.dist w x₁ := hadj.reachable.dist_triangle_left x₁
          _ = 1 + G.dist w x₁ := by rw [G.dist_eq_one_iff_adj.mpr hadj]
      simp only [Walk.length_cons]
      omega

private theorem walk_three_edges_split {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {e₁ e₂ e₃ : Sym2 V} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hp₁ : e₁ ∈ p.edges) (hp₂ : e₂ ∈ p.edges) (hp₃ : e₃ ∈ p.edges) :
    ∃ x₁ y₁ x₂ y₂ x₃ y₃ : V,
      G.Adj x₁ y₁ ∧ G.Adj x₂ y₂ ∧ G.Adj x₃ y₃ ∧
      s(x₁, y₁) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
      s(x₂, y₂) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
      s(x₃, y₃) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
      s(x₁, y₁) ≠ s(x₂, y₂) ∧ s(x₁, y₁) ≠ s(x₃, y₃) ∧ s(x₂, y₂) ≠ s(x₃, y₃) ∧
      G.Reachable u x₁ ∧ G.Reachable y₁ x₂ ∧ G.Reachable y₂ x₃ ∧ G.Reachable y₃ v ∧
      G.dist u x₁ + 1 + G.dist y₁ x₂ + 1 + G.dist y₂ x₃ + 1 + G.dist y₃ v ≤ p.length := by
  induction p with
  | nil => simp at hp₁
  | @cons a w b hadj p' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hp₁ hp₂ hp₃
    have tail_step : ∀ {f₁ f₂ f₃ : Sym2 V},
        f₁ ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) →
        f₂ ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) →
        f₃ ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) →
        f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
        f₁ = s(a, w) → f₂ ∈ p'.edges → f₃ ∈ p'.edges →
        ∃ x₁ y₁ x₂ y₂ x₃ y₃ : V,
          G.Adj x₁ y₁ ∧ G.Adj x₂ y₂ ∧ G.Adj x₃ y₃ ∧
          s(x₁, y₁) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
          s(x₂, y₂) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
          s(x₃, y₃) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
          s(x₁, y₁) ≠ s(x₂, y₂) ∧ s(x₁, y₁) ≠ s(x₃, y₃) ∧ s(x₂, y₂) ≠ s(x₃, y₃) ∧
          G.Reachable a x₁ ∧ G.Reachable y₁ x₂ ∧ G.Reachable y₂ x₃ ∧ G.Reachable y₃ b ∧
          G.dist a x₁ + 1 + G.dist y₁ x₂ + 1 + G.dist y₂ x₃ + 1 + G.dist y₃ b ≤
            (Walk.cons hadj p').length := by
      intro f₁ f₂ f₃ hf₁ hf₂ hf₃ h12' h13' h23' hs1 h2p h3p
      obtain ⟨x₂, y₂, x₃, y₃, ha2, ha3, hpair, hr2, hr23, hr3, hle⟩ :=
        walk_two_edges_split p' h23' h2p h3p
      refine ⟨a, w, x₂, y₂, x₃, y₃, hadj, ha2, ha3, hs1 ▸ hf₁, ?_, ?_, ?_, ?_, ?_,
        Reachable.refl a, hr2, hr23, hr3, ?_⟩
      · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hf₂
        · exact hf₃
      · rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hf₃
        · exact hf₂
      · rcases hpair with ⟨h2, _⟩ | ⟨h3, _⟩
        · exact hs1 ▸ h2.symm ▸ h12'
        · exact hs1 ▸ h3.symm ▸ h13'
      · rcases hpair with ⟨_, h3⟩ | ⟨_, h2⟩
        · exact hs1 ▸ h3.symm ▸ h13'
        · exact hs1 ▸ h2.symm ▸ h12'
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h23'
        · exact h23'.symm
      · simp only [Walk.length_cons, SimpleGraph.dist_self]
        omega
    by_cases hE1 : e₁ = s(a, w)
    · have h2' : e₂ ∈ p'.edges := hp₂.resolve_left fun h ↦ h12 (hE1.trans h.symm)
      have h3' : e₃ ∈ p'.edges := hp₃.resolve_left fun h ↦ h13 (hE1.trans h.symm)
      exact tail_step (by simp) (by simp) (by simp) h12 h13 h23 hE1 h2' h3'
    · by_cases hE2 : e₂ = s(a, w)
      · have h1' : e₁ ∈ p'.edges := hp₁.resolve_left fun h ↦ hE1 h
        have h3' : e₃ ∈ p'.edges := hp₃.resolve_left fun h ↦ h23 (hE2.trans h.symm)
        exact tail_step (by simp) (by simp) (by simp) h12.symm h23 h13 hE2 h1' h3'
      · by_cases hE3 : e₃ = s(a, w)
        · have h1' : e₁ ∈ p'.edges := hp₁.resolve_left fun h ↦ hE1 h
          have h2' : e₂ ∈ p'.edges := hp₂.resolve_left fun h ↦ hE2 h
          exact tail_step (by simp) (by simp) (by simp) h13.symm h23.symm h12 hE3 h1' h2'
        · have h1' : e₁ ∈ p'.edges := hp₁.resolve_left fun h ↦ hE1 h
          have h2' : e₂ ∈ p'.edges := hp₂.resolve_left fun h ↦ hE2 h
          have h3' : e₃ ∈ p'.edges := hp₃.resolve_left fun h ↦ hE3 h
          obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ha1, ha2, ha3, hm1, hm2, hm3, hn12, hn13, hn23,
            hr1, hr12, hr23, hr3, hle⟩ := ih h1' h2' h3'
          refine ⟨x₁, y₁, x₂, y₂, x₃, y₃, ha1, ha2, ha3, hm1, hm2, hm3, hn12, hn13, hn23,
            hadj.reachable.trans hr1, hr12, hr23, hr3, ?_⟩
          have htri : G.dist a x₁ ≤ 1 + G.dist w x₁ := by
            calc G.dist a x₁ ≤ G.dist a w + G.dist w x₁ := hadj.reachable.dist_triangle_left x₁
              _ = 1 + G.dist w x₁ := by rw [G.dist_eq_one_iff_adj.mpr hadj]
          simp only [Walk.length_cons]
          omega

private theorem exists_ordered_three_edges_on_geod {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsGeodesic) {e₁ e₂ e₃ : Sym2 V}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hp₁ : e₁ ∈ p.edgeSet) (hp₂ : e₂ ∈ p.edgeSet) (hp₃ : e₃ ∈ p.edgeSet) :
    ∃ x₁ y₁ x₂ y₂ x₃ y₃ : V,
      s(x₁, y₁) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
      s(x₂, y₂) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
      s(x₃, y₃) ∈ ({e₁, e₂, e₃} : Set (Sym2 V)) ∧
      s(x₁, y₁) ≠ s(x₂, y₂) ∧ s(x₁, y₁) ≠ s(x₃, y₃) ∧ s(x₂, y₂) ≠ s(x₃, y₃) ∧
      1 + G.dist y₁ x₂ + 1 + G.dist y₂ x₃ + 1 = G.dist x₁ y₃ := by
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ha1, ha2, ha3, hm1, hm2, hm3, hn12, hn13, hn23,
    hr1, hr12, hr23, hr3, hle⟩ := walk_three_edges_split p h12 h13 h23
      (Walk.mem_edgeSet.mp hp₁) (Walk.mem_edgeSet.mp hp₂) (Walk.mem_edgeSet.mp hp₃)
  have hrx1y3 : G.Reachable x₁ y₃ :=
    ha1.reachable.trans (hr12.trans (ha2.reachable.trans (hr23.trans ha3.reachable)))
  have htri_mid : G.dist x₁ y₃ ≤ 1 + G.dist y₁ x₂ + 1 + G.dist y₂ x₃ + 1 := by
    calc G.dist x₁ y₃
        ≤ G.dist x₁ y₁ + G.dist y₁ y₃ := ha1.reachable.dist_triangle_left y₃
      _ ≤ 1 + (G.dist y₁ x₂ + G.dist x₂ y₃) := by
          rw [G.dist_eq_one_iff_adj.mpr ha1]
          exact Nat.add_le_add_left (hr12.dist_triangle_left y₃) 1
      _ ≤ 1 + (G.dist y₁ x₂ + (G.dist x₂ y₂ + G.dist y₂ y₃)) := by
          refine Nat.add_le_add_left (Nat.add_le_add_left (ha2.reachable.dist_triangle_left y₃) _) 1
      _ ≤ 1 + (G.dist y₁ x₂ + (1 + (G.dist y₂ x₃ + G.dist x₃ y₃))) := by
          rw [G.dist_eq_one_iff_adj.mpr ha2]
          exact Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (hr23.dist_triangle_left y₃) 1) _) 1
      _ = 1 + G.dist y₁ x₂ + 1 + G.dist y₂ x₃ + 1 := by
          rw [G.dist_eq_one_iff_adj.mpr ha3]; omega
  have htri_full : G.dist u v ≤ G.dist u x₁ + G.dist x₁ y₃ + G.dist y₃ v := by
    calc G.dist u v ≤ G.dist u x₁ + G.dist x₁ v := hr1.dist_triangle_left v
      _ ≤ G.dist u x₁ + (G.dist x₁ y₃ + G.dist y₃ v) :=
          Nat.add_le_add_left (hrx1y3.dist_triangle_left v) _
      _ = G.dist u x₁ + G.dist x₁ y₃ + G.dist y₃ v := by omega
  rw [Walk.isGeodesic_iff] at hp
  exact ⟨x₁, y₁, x₂, y₂, x₃, y₃, hm1, hm2, hm3, hn12, hn13, hn23, by omega⟩

private theorem lucas5_no_spike_with_two {X : Set (Sym2 (LucasVert 5))}
    (hX : IsEdgeGeneralPositionSet (lucasCube 5) X)
    {a b y : LucasVert 5}
    (haX : s(lu0, a) ∈ X) (hbX : s(lu0, b) ∈ X) (hab : a ≠ b)
    (hadj_by : (lucasCube 5).Adj b y)
    (hdist : hammingDist a.1 y.1 = 3) :
    s(b, y) ∉ X := by
  intro hbyX
  have hua : (lucasCube 5).Adj lu0 a := hX.subset_edgeSet haX
  have hub : (lucasCube 5).Adj lu0 b := hX.subset_edgeSet hbX
  have huy_ne : lu0 ≠ y := by
    intro h; subst h
    have hd1 : hammingDist a.1 lu0 = 1 := by
      rw [← dist_hypercubeGraph, ← dist_lucasCube,
        (lucasCube 5).dist_eq_one_iff_adj.mpr hua.symm]
    omega
  let q : (lucasCube 5).Walk a y :=
    Walk.cons hua.symm (Walk.cons hub (Walk.cons hadj_by Walk.nil))
  have hq : q.IsGeodesic := by
    rw [Walk.isGeodesic_iff]; dsimp [q]; rw [dist_lucasCube, dist_hypercubeGraph, hdist]
  rcases hX.eq_or_eq_of_mem_geodesic hq haX hbX hbyX
      (by simp [q]) (by simp [q]) (by simp [q]) with h | h | h
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hab rfl
    · exact hub.ne h1
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hub.ne h1
    · exact huy_ne h1
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hub.ne h1
    · exact huy_ne h1

private theorem lucas5_no_three_on_geod4 {X : Set (Sym2 (LucasVert 5))}
    (hX : IsEdgeGeneralPositionSet (lucasCube 5) X)
    {w₁ w₂ w₃ w₄ w₅ : LucasVert 5}
    (h12 : (lucasCube 5).Adj w₁ w₂) (h23 : (lucasCube 5).Adj w₂ w₃)
    (h34 : (lucasCube 5).Adj w₃ w₄) (h45 : (lucasCube 5).Adj w₄ w₅)
    (hd4 : hammingDist w₁.1 w₅.1 = 4)
    {e₁ e₂ e₃ : Sym2 (LucasVert 5)}
    (he₁ : e₁ ∈ ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)} : Finset _))
    (he₂ : e₂ ∈ ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)} : Finset _))
    (he₃ : e₃ ∈ ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)} : Finset _))
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (h1X : e₁ ∈ X) (h2X : e₂ ∈ X) : e₃ ∉ X := by
  intro h3X
  let q : (lucasCube 5).Walk w₁ w₅ :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 Walk.nil)))
  have hq : q.IsGeodesic := by
    rw [Walk.isGeodesic_iff]; dsimp [q]; rw [dist_lucasCube, dist_hypercubeGraph, hd4]
  have hm : ∀ e ∈ ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)} : Finset _), e ∈ q.edgeSet := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [q]
  rcases hX.eq_or_eq_of_mem_geodesic hq h1X h2X h3X (hm _ he₁) (hm _ he₂) (hm _ he₃) with
    h | h | h
  · exact hne12 h
  · exact hne13 h
  · exact hne23 h

private theorem lucas5_case4_nonconsec {X : Set (Sym2 (LucasVert 5))}
    (hX : IsEdgeGeneralPositionSet (lucasCube 5) X)
    {S : Finset (Sym2 (LucasVert 5))} (hS_mem : ∀ e, e ∈ S ↔ e ∈ X)
    (hSdiff_outer : S \ LF5 ⊆ lucas5Outer)
    (hgeod4_bound : ∀ {w₁ w₂ w₃ w₄ w₅ : LucasVert 5},
      (lucasCube 5).Adj w₁ w₂ → (lucasCube 5).Adj w₂ w₃ →
      (lucasCube 5).Adj w₃ w₄ → (lucasCube 5).Adj w₄ w₅ → hammingDist w₁.1 w₅.1 = 4 →
      (S ∩ {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)}).card ≤ 2)
    (k : Fin 5) (huX : s(lu0, lucasX5At k) ∈ X) (hvX : s(lu0, lucasX5At (k + 2)) ∈ X) :
    (S \ LF5).card ≤ 4 := by
  obtain ⟨huv, hu1, hd1, hu2, hd2, hv3, hd3, hv4, hd4, h12, h23, h34, h45, hdq, hcov⟩ :=
    lucas5_case4_nonconsec_spec k
  let u := lucasX5At k
  let v := lucasX5At (k + 2)
  let y1 := lucasY5At (k + 4)
  let y2 := lucasY5At k
  let y3 := lucasY5At (k + 1)
  let y4 := lucasY5At (k + 2)
  let e1 := s(lucasY5At k, lucasX5At (k + 1))
  let e2 := s(lucasX5At (k + 1), lucasY5At (k + 1))
  let q1 := lucasY5At (k + 2)
  let q2 := lucasX5At (k + 3)
  let q3 := lucasY5At (k + 3)
  let q4 := lucasX5At (k + 4)
  let q5 := lucasY5At (k + 4)
  have hk1 : s(u, y1) ∉ S :=
    fun hm ↦ lucas5_no_spike_with_two hX hvX huX huv.symm hu1 hd1 ((hS_mem _).mp hm)
  have hk2 : s(u, y2) ∉ S :=
    fun hm ↦ lucas5_no_spike_with_two hX hvX huX huv.symm hu2 hd2 ((hS_mem _).mp hm)
  have hk3 : s(v, y3) ∉ S :=
    fun hm ↦ lucas5_no_spike_with_two hX huX hvX huv hv3 hd3 ((hS_mem _).mp hm)
  have hk4 : s(v, y4) ∉ S :=
    fun hm ↦ lucas5_no_spike_with_two hX huX hvX huv hv4 hd4 ((hS_mem _).mp hm)
  have hsub : S \ LF5 ⊆ {e1, e2} ∪ {s(q1, q2), s(q2, q3), s(q3, q4), s(q4, q5)} := by
    intro e he
    have hmem := hcov (hSdiff_outer he)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    have heS := (Finset.mem_sdiff.mp he).1
    rcases hmem with ((rfl | rfl | rfl | rfl) | (rfl | rfl)) | hq
    · exact False.elim (hk1 heS)
    · exact False.elim (hk2 heS)
    · exact False.elim (hk3 heS)
    · exact False.elim (hk4 heS)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hq
  have hbP : (S ∩ ({e1, e2} : Finset _)).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have hbQ := hgeod4_bound h12 h23 h34 h45 hdq
  have hinter_sub : S \ LF5 =
      (S \ LF5) ∩ ({e1, e2} ∪ {s(q1, q2), s(q2, q3), s(q3, q4), s(q4, q5)}) :=
    (Finset.inter_eq_left.mpr hsub).symm
  calc (S \ LF5).card
      = ((S \ LF5) ∩ ({e1, e2} ∪ {s(q1, q2), s(q2, q3), s(q3, q4), s(q4, q5)})).card := by
        rw [← hinter_sub]
    _ ≤ ((S \ LF5) ∩ {e1, e2}).card +
        ((S \ LF5) ∩ {s(q1, q2), s(q2, q3), s(q3, q4), s(q4, q5)}).card := by
        rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
    _ ≤ (S ∩ {e1, e2}).card + (S ∩ {s(q1, q2), s(q2, q3), s(q3, q4), s(q4, q5)}).card := by
        refine Nat.add_le_add ?_ ?_ <;>
          exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
    _ ≤ 2 + 2 := Nat.add_le_add hbP hbQ
    _ = 4 := rfl

private theorem lucas5_case4_consec {X : Set (Sym2 (LucasVert 5))}
    (hX : IsEdgeGeneralPositionSet (lucasCube 5) X)
    {S : Finset (Sym2 (LucasVert 5))} (hS_mem : ∀ e, e ∈ S ↔ e ∈ X)
    (hSdiff_outer : S \ LF5 ⊆ lucas5Outer)
    (hgeod4_bound : ∀ {w₁ w₂ w₃ w₄ w₅ : LucasVert 5},
      (lucasCube 5).Adj w₁ w₂ → (lucasCube 5).Adj w₂ w₃ →
      (lucasCube 5).Adj w₃ w₄ → (lucasCube 5).Adj w₄ w₅ → hammingDist w₁.1 w₅.1 = 4 →
      (S ∩ {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)}).card ≤ 2)
    (k : Fin 5) (huX : s(lu0, lucasX5At k) ∈ X) (hvX : s(lu0, lucasX5At (k + 1)) ∈ X) :
    (S \ LF5).card ≤ 4 := by
  obtain ⟨huv, hlu, hlv, huya, hdya, hvyb, hdyb, hyu, hyv,
    hu12, hu23, hu34, hu45, hdu, hv12, hv23, hv34, hv45, hdv,
    hlu2, hlu4, hlv4, hdyu3, hdyu5, hneu, hnev, hm_ne, hcov⟩ :=
    lucas5_case4_consec_spec k
  let u := lucasX5At k
  let v := lucasX5At (k + 1)
  let ya := lucasY5At (k + 4)
  let yb := lucasY5At (k + 1)
  let y0 := lucasY5At k
  let u1 := lucasY5At (k + 1)
  let u2 := lucasX5At (k + 2)
  let u3 := lucasY5At (k + 2)
  let u4 := lucasX5At (k + 3)
  let u5 := lucasY5At (k + 3)
  let v1 := lucasY5At (k + 2)
  let v2 := lucasX5At (k + 3)
  let v3 := lucasY5At (k + 3)
  let v4 := lucasX5At (k + 4)
  let v5 := lucasY5At (k + 4)
  let M : Finset (Sym2 (LucasVert 5)) := {s(u2, u3), s(u3, u4), s(u4, u5), s(v3, v4)}
  let G1 : Finset (Sym2 (LucasVert 5)) := {s(u1, u2), s(u2, u3), s(u3, u4), s(u4, u5)}
  let G2 : Finset (Sym2 (LucasVert 5)) := {s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5)}
  have hya_not : s(u, ya) ∉ S :=
    fun hm ↦ lucas5_no_spike_with_two hX hvX huX huv.symm huya hdya ((hS_mem _).mp hm)
  have hyb_not : s(v, yb) ∉ S :=
    fun hm ↦ lucas5_no_spike_with_two hX huX hvX huv hvyb hdyb ((hS_mem _).mp hm)
  by_cases hM : (S ∩ M).Nonempty
  · obtain ⟨m, hm⟩ := hM
    obtain ⟨hmS, hmM⟩ := Finset.mem_inter.mp hm
    have hmX : m ∈ X := (hS_mem m).mp hmS
    dsimp only at hm_ne
    obtain ⟨⟨hm11, hm12, hm13, hm14⟩, ⟨hm21, hm22, hm23, hm24⟩,
      ⟨hm31, hm32, hm33, hm34⟩, ⟨hm41, hm42, hm43, hm44⟩⟩ := hm_ne
    have hny_of : ∀ (w : LucasVert 5),
        s(lu0, w) ∈ X → (lucasCube 5).Adj y0 w → (lucasCube 5).Adj lu0 w →
        s(y0, w) ≠ s(lu0, w) →
        m ≠ s(y0, w) → m ≠ s(lu0, w) →
        (m = s(u2, u3) ∨ m = s(u3, u4) ∨ m = s(u4, u5) ∨ m = s(v3, v4)) →
        s(y0, w) ∉ S := by
      intro w hwX hyw hlw hne hmy hml hm_cases hywS
      have hywX : s(y0, w) ∈ X := (hS_mem _).mp hywS
      rcases hm_cases with rfl | rfl | rfl | rfl
      · exact lucas5_no_three_on_geod4 hX hyw hlw.symm hlu2 hu23 hdyu3
          (by simp) (by simp)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))))
          hne hmy.symm hml.symm hywX hwX hmX
      · exact lucas5_no_three_on_geod4 hX hyw hlw.symm hlu4 hu34.symm hdyu3
          (by simp) (by simp)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap))))
          hne hmy.symm hml.symm hywX hwX hmX
      · exact lucas5_no_three_on_geod4 hX hyw hlw.symm hlu4 hu45 hdyu5
          (by simp) (by simp)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))))
          hne hmy.symm hml.symm hywX hwX hmX
      · exact lucas5_no_three_on_geod4 hX hyw hlw.symm hlv4 hv34.symm hdyu5
          (by simp) (by simp)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap))))
          hne hmy.symm hml.symm hywX hwX hmX
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hmM
    have hnyu : s(y0, u) ∉ S := by
      rcases hmM with rfl | rfl | rfl | rfl
      · exact hny_of u huX hyu hlu hneu hm11 hm12 (Or.inl rfl)
      · exact hny_of u huX hyu hlu hneu hm21 hm22 (Or.inr (Or.inl rfl))
      · exact hny_of u huX hyu hlu hneu hm31 hm32 (Or.inr (Or.inr (Or.inl rfl)))
      · exact hny_of u huX hyu hlu hneu hm41 hm42 (Or.inr (Or.inr (Or.inr rfl)))
    have hnyv : s(y0, v) ∉ S := by
      rcases hmM with rfl | rfl | rfl | rfl
      · exact hny_of v hvX hyv hlv hnev hm13 hm14 (Or.inl rfl)
      · exact hny_of v hvX hyv hlv hnev hm23 hm24 (Or.inr (Or.inl rfl))
      · exact hny_of v hvX hyv hlv hnev hm33 hm34 (Or.inr (Or.inr (Or.inl rfl)))
      · exact hny_of v hvX hyv hlv hnev hm43 hm44 (Or.inr (Or.inr (Or.inr rfl)))
    have hsub : S \ LF5 ⊆ G1 ∪ G2 := by
      intro e he
      have heS := (Finset.mem_sdiff.mp he).1
      have hmem := hcov (hSdiff_outer he)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) |
        (rfl | rfl | rfl | rfl)
      · exact False.elim (hya_not heS)
      · exact False.elim (hyb_not heS)
      · exact False.elim (hnyu heS)
      · exact False.elim (hnyv heS)
      · exact Finset.mem_union_left _ (by simp [G1, u1, u2])
      · exact Finset.mem_union_right _ (by simp [G2, v4, v5])
      · exact Finset.mem_union_left _ (by simp [G1, u2, u3])
      · exact Finset.mem_union_left _ (by simp [G1, u3, u4])
      · exact Finset.mem_union_left _ (by simp [G1, u4, u5])
      · exact Finset.mem_union_right _ (by simp [G2, v3, v4])
    have hb1 := hgeod4_bound hu12 hu23 hu34 hu45 hdu
    have hb2 := hgeod4_bound hv12 hv23 hv34 hv45 hdv
    have hinter_sub : S \ LF5 = (S \ LF5) ∩ (G1 ∪ G2) :=
      (Finset.inter_eq_left.mpr hsub).symm
    calc (S \ LF5).card
        = ((S \ LF5) ∩ (G1 ∪ G2)).card := by rw [← hinter_sub]
      _ ≤ ((S \ LF5) ∩ G1).card + ((S \ LF5) ∩ G2).card := by
          rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
      _ ≤ (S ∩ G1).card + (S ∩ G2).card := by
          refine Nat.add_le_add ?_ ?_ <;>
            exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
      _ ≤ 2 + 2 := Nat.add_le_add hb1 hb2
      _ = 4 := rfl
  · have hsub : S \ LF5 ⊆ {s(y0, u), s(y0, v)} ∪ {s(u1, u2), s(v4, v5)} := by
      intro e he
      have heS := (Finset.mem_sdiff.mp he).1
      have hmem := hcov (hSdiff_outer he)
      rcases Finset.mem_union.mp hmem with hleft | hm
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hleft ⊢
        rcases hleft with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
        · exact False.elim (hya_not heS)
        · exact False.elim (hyb_not heS)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact False.elim (hM ⟨e, Finset.mem_inter.mpr ⟨heS, hm⟩⟩)
    have hbA : ({s(y0, u), s(y0, v)} ∪ {s(u1, u2), s(v4, v5)} : Finset _).card ≤ 4 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two Finset.card_le_two)
    exact (Finset.card_le_card hsub).trans hbA

/-- The edge general position number of the $5$-dimensional Lucas cube is
$\mathrm{gp}_e(\Lambda_5) = 7$. -/
theorem edgeGeneralPositionNum_lucasCube_five :
    edgeGeneralPositionNum (lucasCube 5) = 7 := by
  refine le_antisymm ?_ ?_
  · refine edgeGeneralPositionNum_le fun X hXfin hX ↦ ?_
    classical
    let S : Finset (Sym2 (LucasVert 5)) := hXfin.toFinset
    have hS_mem : ∀ e, e ∈ S ↔ e ∈ X := fun e ↦ hXfin.mem_toFinset
    have hS_card : X.ncard = S.card := Set.ncard_eq_toFinset_card X hXfin
    have hgeod4_bound : ∀ {w₁ w₂ w₃ w₄ w₅ : LucasVert 5},
        (lucasCube 5).Adj w₁ w₂ → (lucasCube 5).Adj w₂ w₃ →
        (lucasCube 5).Adj w₃ w₄ → (lucasCube 5).Adj w₄ w₅ →
        hammingDist w₁.1 w₅.1 = 4 →
        (S ∩ {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)}).card ≤ 2 := by
      intro w₁ w₂ w₃ w₄ w₅ h12 h23 h34 h45 hdist4
      let q : (lucasCube 5).Walk w₁ w₅ :=
        Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 Walk.nil)))
      have hq : q.IsGeodesic := by
        rw [Walk.isGeodesic_iff]; dsimp [q]; rw [dist_lucasCube, dist_hypercubeGraph, hdist4]
      have hle := hX.ncard_inter_walk_le_two hq
      have hfin : (X ∩ q.edgeSet).Finite :=
        (List.finite_toSet q.edges).subset Set.inter_subset_right
      rw [Set.ncard_eq_toFinset_card (X ∩ q.edgeSet) hfin] at hle
      have hsub : S ∩ {s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₅)} ⊆ hfin.toFinset := by
        intro e he
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at he
        rw [Set.Finite.mem_toFinset]
        refine ⟨(hS_mem e).mp he.1, ?_⟩
        rcases he.2 with rfl | rfl | rfl | rfl <;> simp [q]
      exact (Finset.card_le_card hsub).trans hle
    rw [hS_card]
    have hsub_all : ∀ e ∈ S, e ∈ (lucasCube 5).edgeSet :=
      fun e he ↦ hX.subset_edgeSet ((hS_mem e).mp he)
    have hSdiff_outer : S \ LF5 ⊆ lucas5Outer := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have hedge := hsub_all e he.1
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at hedge
        exact (lucas5_adj_class x y hedge).resolve_left he.2
    have hSF_le : (S ∩ LF5).card ≤ 5 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [lucas5_LF5_card])
    let Xstar : Finset (LucasVert 5) := lucasX5.filter fun a ↦ s(lu0, a) ∈ S
    have hXstar_card : Xstar.card = (S ∩ LF5).card := by
      refine Finset.card_bij (fun a _ ↦ s(lu0, a)) ?_ ?_ ?_
      · intro a ha
        simp only [Xstar, Finset.mem_filter] at ha
        exact Finset.mem_inter.mpr ⟨ha.2, lucas5_star_mem a ha.1⟩
      · intro a ha b hb hEq
        exact lucas5_star_inj a (Finset.mem_filter.mp ha).1
          b (Finset.mem_filter.mp hb).1 hEq
      · intro e he
        rw [Finset.mem_inter] at he
        obtain ⟨a, ha5, rfl⟩ := lucas5_star_surj e he.2
        exact ⟨a, Finset.mem_filter.mpr ⟨ha5, he.1⟩, rfl⟩
    let hitIdx : Finset (Fin 5) := Finset.univ.filter fun i ↦ lucasX5At i ∈ Xstar
    have hhit_card : hitIdx.card = Xstar.card := by
      have him : hitIdx.image lucasX5At = Xstar := by
        ext a
        simp only [Finset.mem_image, hitIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro ha
          obtain ⟨i, rfl⟩ := lucas5_x_mem_idx a (Finset.filter_subset _ _ ha)
          exact ⟨i, ha, rfl⟩
      rw [← him, Finset.card_image_of_injective hitIdx lucas5_x_inj]
    have hsplit := Finset.card_sdiff_add_card_inter S LF5
    have hcard_SF : (S ∩ LF5).card = 0 ∨ (S ∩ LF5).card = 1 ∨ (S ∩ LF5).card = 2 ∨
        (S ∩ LF5).card = 3 ∨ (S ∩ LF5).card = 4 ∨ (S ∩ LF5).card = 5 := by omega
    rcases hcard_SF with h0 | h1 | h2 | h3 | h4 | h5
    · -- Case 6: |X ∩ LF5| = 0
      have hdiff_sub := hSdiff_outer.trans lucas5_case6_cov
      obtain ⟨a1, a2, a3, a4, d1⟩ := lucas5_case6_geod1
      obtain ⟨b1, b2, b3, b4, d2⟩ := lucas5_case6_geod2
      obtain ⟨c1, c2, c3, c4, d3⟩ := lucas5_case6_geod3
      have hb1 := hgeod4_bound a1 a2 a3 a4 d1
      have hb2 := hgeod4_bound b1 b2 b3 b4 d2
      have hb3 := hgeod4_bound c1 c2 c3 c4 d3
      have hinter_sub : S \ LF5 =
          (S \ LF5) ∩ (({s(ly1, lx2), s(lx2, ly2), s(ly2, lx3), s(lx3, ly3)} : Finset _) ∪
            ({s(ly3, lx4), s(lx4, ly4), s(ly4, lx5), s(lx5, ly5)} : Finset _) ∪
            ({s(ly5, lx1), s(lx1, ly1), s(ly1, lx2), s(lx2, ly2)} : Finset _)) :=
        (Finset.inter_eq_left.mpr hdiff_sub).symm
      have hdiff_le : (S \ LF5).card ≤ 6 := by
        calc (S \ LF5).card
            = ((S \ LF5) ∩ (({s(ly1, lx2), s(lx2, ly2), s(ly2, lx3), s(lx3, ly3)} : Finset _) ∪
                ({s(ly3, lx4), s(lx4, ly4), s(ly4, lx5), s(lx5, ly5)} : Finset _) ∪
                ({s(ly5, lx1), s(lx1, ly1), s(ly1, lx2), s(lx2, ly2)} : Finset _))).card := by
              rw [← hinter_sub]
          _ ≤ ((S \ LF5) ∩ {s(ly1, lx2), s(lx2, ly2), s(ly2, lx3), s(lx3, ly3)}).card +
              ((S \ LF5) ∩ {s(ly3, lx4), s(lx4, ly4), s(ly4, lx5), s(lx5, ly5)}).card +
              ((S \ LF5) ∩ {s(ly5, lx1), s(lx1, ly1), s(ly1, lx2), s(lx2, ly2)}).card := by
              simp only [Finset.inter_union_distrib_left]
              exact (Finset.card_union_le _ _).trans
                (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          _ ≤ (S ∩ {s(ly1, lx2), s(lx2, ly2), s(ly2, lx3), s(lx3, ly3)}).card +
              (S ∩ {s(ly3, lx4), s(lx4, ly4), s(ly4, lx5), s(lx5, ly5)}).card +
              (S ∩ {s(ly5, lx1), s(lx1, ly1), s(ly1, lx2), s(lx2, ly2)}).card := by
              refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
                exact Finset.card_le_card
                  (Finset.inter_subset_inter_right Finset.sdiff_subset)
          _ ≤ 2 + 2 + 2 := Nat.add_le_add (Nat.add_le_add hb1 hb2) hb3
          _ = 6 := rfl
      omega
    · -- Case 5: |X ∩ LF5| = 1
      have hhit1 : hitIdx.card = 1 := by omega
      obtain ⟨k, _hk⟩ := Finset.card_eq_one.mp hhit1
      obtain ⟨_, hw12, hw23, hw34, hw45, hdw, hz12, hz23, hz34, hz45, hdz, hcov⟩ :=
        lucas5_case5_spec k
      have hsub := hSdiff_outer.trans hcov
      have hbw := hgeod4_bound hw12 hw23 hw34 hw45 hdw
      have hbz := hgeod4_bound hz12 hz23 hz34 hz45 hdz
      have hba : (S ∩ ({s(lucasX5At k, lucasY5At k),
          s(lucasX5At k, lucasY5At (k + 4))} : Finset _)).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have hinter_sub : S \ LF5 =
          (S \ LF5) ∩ (({s(lucasX5At k, lucasY5At k),
              s(lucasX5At k, lucasY5At (k + 4))} : Finset _) ∪
            {s(lucasY5At k, lucasX5At (k + 1)), s(lucasX5At (k + 1), lucasY5At (k + 1)),
             s(lucasY5At (k + 1), lucasX5At (k + 2)),
             s(lucasX5At (k + 2), lucasY5At (k + 2))} ∪
            {s(lucasY5At (k + 2), lucasX5At (k + 3)),
             s(lucasX5At (k + 3), lucasY5At (k + 3)),
             s(lucasY5At (k + 3), lucasX5At (k + 4)),
             s(lucasX5At (k + 4), lucasY5At (k + 4))}) :=
        (Finset.inter_eq_left.mpr hsub).symm
      have hdiff_le : (S \ LF5).card ≤ 6 := by
        calc (S \ LF5).card
            = ((S \ LF5) ∩ (({s(lucasX5At k, lucasY5At k),
                  s(lucasX5At k, lucasY5At (k + 4))} : Finset _) ∪
                {s(lucasY5At k, lucasX5At (k + 1)), s(lucasX5At (k + 1), lucasY5At (k + 1)),
                 s(lucasY5At (k + 1), lucasX5At (k + 2)),
                 s(lucasX5At (k + 2), lucasY5At (k + 2))} ∪
                {s(lucasY5At (k + 2), lucasX5At (k + 3)),
                 s(lucasX5At (k + 3), lucasY5At (k + 3)),
                 s(lucasY5At (k + 3), lucasX5At (k + 4)),
                 s(lucasX5At (k + 4), lucasY5At (k + 4))})).card := by
              rw [← hinter_sub]
          _ ≤ ((S \ LF5) ∩ {s(lucasX5At k, lucasY5At k),
                  s(lucasX5At k, lucasY5At (k + 4))}).card +
              ((S \ LF5) ∩ {s(lucasY5At k, lucasX5At (k + 1)),
                  s(lucasX5At (k + 1), lucasY5At (k + 1)),
                  s(lucasY5At (k + 1), lucasX5At (k + 2)),
                  s(lucasX5At (k + 2), lucasY5At (k + 2))}).card +
              ((S \ LF5) ∩ {s(lucasY5At (k + 2), lucasX5At (k + 3)),
                  s(lucasX5At (k + 3), lucasY5At (k + 3)),
                  s(lucasY5At (k + 3), lucasX5At (k + 4)),
                  s(lucasX5At (k + 4), lucasY5At (k + 4))}).card := by
              simp only [Finset.inter_union_distrib_left]
              exact (Finset.card_union_le _ _).trans
                (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          _ ≤ (S ∩ {s(lucasX5At k, lucasY5At k),
                  s(lucasX5At k, lucasY5At (k + 4))}).card +
              (S ∩ {s(lucasY5At k, lucasX5At (k + 1)),
                  s(lucasX5At (k + 1), lucasY5At (k + 1)),
                  s(lucasY5At (k + 1), lucasX5At (k + 2)),
                  s(lucasX5At (k + 2), lucasY5At (k + 2))}).card +
              (S ∩ {s(lucasY5At (k + 2), lucasX5At (k + 3)),
                  s(lucasX5At (k + 3), lucasY5At (k + 3)),
                  s(lucasY5At (k + 3), lucasX5At (k + 4)),
                  s(lucasX5At (k + 4), lucasY5At (k + 4))}).card := by
              refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
                exact Finset.card_le_card
                  (Finset.inter_subset_inter_right Finset.sdiff_subset)
          _ ≤ 2 + 2 + 2 := Nat.add_le_add (Nat.add_le_add hba hbw) hbz
          _ = 6 := rfl
      omega
    · -- Case 4: |X ∩ LF5| = 2
      have hhit2 : hitIdx.card = 2 := by omega
      obtain ⟨i, j, hij, hhit_eq⟩ := Finset.card_eq_two.mp hhit2
      have hiX : s(lu0, lucasX5At i) ∈ X := by
        have hiM : i ∈ hitIdx := hhit_eq.symm ▸ Finset.mem_insert_self i {j}
        exact (hS_mem _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiM).2).2
      have hjX : s(lu0, lucasX5At j) ∈ X := by
        have hjM : j ∈ hitIdx :=
          hhit_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        exact (hS_mem _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjM).2).2
      have hdiff_le : (S \ LF5).card ≤ 4 := by
        rcases lucas5_case4_pair_dichotomy i j hij with
          ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact lucas5_case4_consec hX hS_mem hSdiff_outer hgeod4_bound i hiX hjX
        · exact lucas5_case4_consec hX hS_mem hSdiff_outer hgeod4_bound j hjX hiX
        · exact lucas5_case4_nonconsec hX hS_mem hSdiff_outer hgeod4_bound i hiX hjX
        · exact lucas5_case4_nonconsec hX hS_mem hSdiff_outer hgeod4_bound j hjX hiX
      omega
    · -- Case 3: |X ∩ LF5| = 3
      have hcomp_card : hitIdxᶜ.card = 2 := by
        have := Finset.card_compl hitIdx; simp only [Fintype.card_fin] at this; omega
      obtain ⟨c₁, c₂, hc_ne, hc_eq⟩ := Finset.card_eq_two.mp hcomp_card
      have hlt_or : c₁ < c₂ ∨ c₂ < c₁ := lt_or_gt_of_ne hc_ne
      suffices hbound : ∀ (a₁ a₂ : Fin 5), a₁ < a₂ →
          (∀ i : Fin 5, i ≠ a₁ → i ≠ a₂ → s(lu0, lucasX5At i) ∈ X) →
          (S \ LF5).card ≤ 4 by
        have hmiss : ∀ {a₁ a₂ : Fin 5}, hitIdxᶜ = {a₁, a₂} →
            ∀ i : Fin 5, i ≠ a₁ → i ≠ a₂ → s(lu0, lucasX5At i) ∈ X := by
          intro a₁ a₂ hEq i hi1 hi2
          have hi_hit : i ∈ hitIdx := by
            by_contra hnot
            have hmem : i ∈ hitIdxᶜ := Finset.mem_compl.mpr hnot
            rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.elim hi1 hi2
          exact (hS_mem _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi_hit).2).2
        rcases hlt_or with hlt | hlt
        · have := hbound c₁ c₂ hlt (hmiss hc_eq); omega
        · have hEq' : hitIdxᶜ = {c₂, c₁} := hc_eq.trans (Finset.pair_comm c₁ c₂)
          have := hbound c₂ c₁ hlt (hmiss hEq'); omega
      intro a₁ a₂ ha_lt hall_mem
      have hsub_rem : S \ LF5 ⊆
          ({s(lucasX5At a₁, lucasY5At a₁), s(lucasX5At a₁, lucasY5At (a₁ + 4)),
            s(lucasX5At a₂, lucasY5At a₂), s(lucasX5At a₂, lucasY5At (a₂ + 4))} :
            Finset _) := by
        intro e he
        have heS := (Finset.mem_sdiff.mp he).1
        obtain ⟨i, y, hy, rfl, hhd⟩ := lucas5_outer_mem_exists_idx e (hSdiff_outer he)
        by_cases hi1 : i = a₁
        · subst hi1
          rcases hy with rfl | rfl <;> simp
        · by_cases hi2 : i = a₂
          · subst hi2
            rcases hy with rfl | rfl <;> simp
          · exfalso
            obtain ⟨j, hj1, hj2, hji, hd3⟩ :=
              lucas5_case3_elim_idx a₁ a₂ i y ha_lt hi1 hi2 hhd
            have hadj : (lucasCube 5).Adj (lucasX5At i) (lucasY5At y) :=
              lucasCube_adj.mpr (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hhd)
            exact lucas5_no_spike_with_two hX (hall_mem j hj1 hj2) (hall_mem i hi1 hi2)
              (fun hEq ↦ hji (lucas5_x_inj hEq)) hadj hd3 ((hS_mem _).mp heS)
      have h4le : ({s(lucasX5At a₁, lucasY5At a₁), s(lucasX5At a₁, lucasY5At (a₁ + 4)),
          s(lucasX5At a₂, lucasY5At a₂), s(lucasX5At a₂, lucasY5At (a₂ + 4))} :
          Finset _).card ≤ 4 := by
        have h1 := Finset.card_insert_le s(lucasX5At a₁, lucasY5At a₁)
          {s(lucasX5At a₁, lucasY5At (a₁ + 4)), s(lucasX5At a₂, lucasY5At a₂),
           s(lucasX5At a₂, lucasY5At (a₂ + 4))}
        have h2 := Finset.card_insert_le s(lucasX5At a₁, lucasY5At (a₁ + 4))
          {s(lucasX5At a₂, lucasY5At a₂), s(lucasX5At a₂, lucasY5At (a₂ + 4))}
        have h3 : ({s(lucasX5At a₂, lucasY5At a₂), s(lucasX5At a₂, lucasY5At (a₂ + 4))} :
            Finset _).card ≤ 2 := Finset.card_le_two
        omega
      exact (Finset.card_le_card hsub_rem).trans h4le
    · -- Case 2: |X ∩ LF5| = 4
      have hcomp_card : hitIdxᶜ.card = 1 := by
        have := Finset.card_compl hitIdx; simp only [Fintype.card_fin] at this; omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcomp_card
      have hall_mem : ∀ i : Fin 5, i ≠ c → s(lu0, lucasX5At i) ∈ X := by
        intro i hic
        have hi_hit : i ∈ hitIdx := by
          by_contra hnot
          have hmem : i ∈ hitIdxᶜ := Finset.mem_compl.mpr hnot
          rw [hc_eq, Finset.mem_singleton] at hmem
          exact hic hmem
        exact (hS_mem _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi_hit).2).2
      have hsub_rem : S \ LF5 ⊆
          ({s(lucasX5At c, lucasY5At c), s(lucasX5At c, lucasY5At (c + 4))} : Finset _) := by
        intro e he
        have heS := (Finset.mem_sdiff.mp he).1
        obtain ⟨i, y, hy, rfl, hhd⟩ := lucas5_outer_mem_exists_idx e (hSdiff_outer he)
        by_cases hic : i = c
        · subst hic
          rcases hy with rfl | rfl <;> simp
        · exfalso
          obtain ⟨j, hj, hji, hd3⟩ := lucas5_case2_elim_idx c i y hic hhd
          have hadj : (lucasCube 5).Adj (lucasX5At i) (lucasY5At y) :=
            lucasCube_adj.mpr (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hhd)
          exact lucas5_no_spike_with_two hX (hall_mem j hj) (hall_mem i hic)
            (fun hEq ↦ hji (lucas5_x_inj hEq)) hadj hd3 ((hS_mem _).mp heS)
      have hdiff_le : (S \ LF5).card ≤ 2 :=
        (Finset.card_le_card hsub_rem).trans Finset.card_le_two
      omega
    · -- Case 1: |X ∩ LF5| = 5
      have hFS : LF5 ⊆ S := by
        have heq : S ∩ LF5 = LF5 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [lucas5_LF5_card, h5])
        exact heq ▸ Finset.inter_subset_left
      have hXstar_all : ∀ a ∈ lucasX5, s(lu0, a) ∈ X := fun a ha ↦
        (hS_mem _).mp (hFS (lucas5_star_mem a ha))
      have hdiff_empty : S \ LF5 = ∅ := by
        ext e
        simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro heS henotF
        have houter : e ∈ lucas5Outer := hSdiff_outer (Finset.mem_sdiff.mpr ⟨heS, henotF⟩)
        have heX : e ∈ X := (hS_mem _).mp heS
        induction e using Sym2.ind with
        | _ u v =>
          rcases lucas5_outer_split u v houter with ⟨hu5, hv5, hhd⟩ | ⟨hv5, hu5, hhd⟩
          · obtain ⟨c, hc5, hcu, hd3⟩ := lucas5_case1_star u hu5 v hv5 hhd
            have hadj : (lucasCube 5).Adj u v :=
              lucasCube_adj.mpr (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hhd)
            exact lucas5_no_spike_with_two hX (hXstar_all c hc5) (hXstar_all u hu5) hcu
              hadj hd3 heX
          · obtain ⟨c, hc5, hcv, hd3⟩ := lucas5_case1_star v hv5 u hu5 hhd
            have hadj : (lucasCube 5).Adj v u :=
              lucasCube_adj.mpr (hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hhd)
            exact lucas5_no_spike_with_two hX (hXstar_all c hc5) (hXstar_all v hv5) hcv
              hadj hd3 (Sym2.eq_swap ▸ heX)
      rw [hdiff_empty, Finset.card_empty] at hsplit
      omega
  · have hX7_egp : IsEdgeGeneralPositionSet (lucasCube 5)
        (lucas5X7 : Set (Sym2 (LucasVert 5))) := by
      refine isEdgeGeneralPositionSet_iff.mpr ⟨?_, ?_⟩
      · intro e he
        simp only [lucas5X7, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he
        exact lucas5_x7_mem_edgeSet i
      · intro a b p hp f₁ hf₁ f₂ hf₂ f₃ hf₃ hp₁ hp₂ hp₃
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h12, h13, h23⟩
        obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hm1, hm2, hm3, hn12, hn13, hn23, hdist_eq⟩ :=
          exists_ordered_three_edges_on_geod hp h12 h13 h23 hp₁ hp₂ hp₃
        have hmem_x7 : ∀ x y : LucasVert 5, s(x, y) ∈ ({f₁, f₂, f₃} : Set (Sym2 (LucasVert 5))) →
            ∃ i : Fin 7, ∃ flag : Bool,
              (if flag then x7VertPairs i else (x7VertPairs i).swap) = (x, y) := by
          intro x y hxy
          have hf_x7 : s(x, y) ∈ lucas5X7 := by
            rcases hxy with rfl | rfl | rfl <;> assumption
          simp only [lucas5X7, Finset.mem_image, Finset.mem_univ, true_and] at hf_x7
          obtain ⟨i, hi⟩ := hf_x7
          rw [Sym2.eq_iff] at hi
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨i, true, Prod.ext h1 h2⟩
          · exact ⟨i, false, Prod.ext h2 h1⟩
        obtain ⟨i, b1, hb1⟩ := hmem_x7 x₁ y₁ hm1
        obtain ⟨j, b2, hb2⟩ := hmem_x7 x₂ y₂ hm2
        obtain ⟨k, b3, hb3⟩ := hmem_x7 x₃ y₃ hm3
        have hij : i ≠ j := by
          rintro rfl
          apply hn12
          have h1 : s(x₁, y₁) = s((x7VertPairs i).1, (x7VertPairs i).2) := by
            cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] at hb1 <;>
              [exact congrArg (fun q ↦ s(q.1, q.2)) hb1.symm |>.trans Sym2.eq_swap;
               exact congrArg (fun q ↦ s(q.1, q.2)) hb1.symm]
          have h2 : s(x₂, y₂) = s((x7VertPairs i).1, (x7VertPairs i).2) := by
            cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hb2 <;>
              [exact congrArg (fun q ↦ s(q.1, q.2)) hb2.symm |>.trans Sym2.eq_swap;
               exact congrArg (fun q ↦ s(q.1, q.2)) hb2.symm]
          exact h1.trans h2.symm
        have hik : i ≠ k := by
          rintro rfl
          apply hn13
          have h1 : s(x₁, y₁) = s((x7VertPairs i).1, (x7VertPairs i).2) := by
            cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] at hb1 <;>
              [exact congrArg (fun q ↦ s(q.1, q.2)) hb1.symm |>.trans Sym2.eq_swap;
               exact congrArg (fun q ↦ s(q.1, q.2)) hb1.symm]
          have h3 : s(x₃, y₃) = s((x7VertPairs i).1, (x7VertPairs i).2) := by
            cases b3 <;> simp only [↓reduceIte, Bool.false_eq_true] at hb3 <;>
              [exact congrArg (fun q ↦ s(q.1, q.2)) hb3.symm |>.trans Sym2.eq_swap;
               exact congrArg (fun q ↦ s(q.1, q.2)) hb3.symm]
          exact h1.trans h3.symm
        have hjk : j ≠ k := by
          rintro rfl
          apply hn23
          have h2 : s(x₂, y₂) = s((x7VertPairs j).1, (x7VertPairs j).2) := by
            cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hb2 <;>
              [exact congrArg (fun q ↦ s(q.1, q.2)) hb2.symm |>.trans Sym2.eq_swap;
               exact congrArg (fun q ↦ s(q.1, q.2)) hb2.symm]
          have h3 : s(x₃, y₃) = s((x7VertPairs j).1, (x7VertPairs j).2) := by
            cases b3 <;> simp only [↓reduceIte, Bool.false_eq_true] at hb3 <;>
              [exact congrArg (fun q ↦ s(q.1, q.2)) hb3.symm |>.trans Sym2.eq_swap;
               exact congrArg (fun q ↦ s(q.1, q.2)) hb3.symm]
          exact h2.trans h3.symm
        have hbad := lucas5_x7_not_geod3 hij hik hjk b1 b2 b3
        rw [dist_lucasCube, dist_hypercubeGraph, dist_lucasCube, dist_hypercubeGraph,
          dist_lucasCube, dist_hypercubeGraph] at hdist_eq
        have hx1 : (if b1 then x7VertPairs i else (x7VertPairs i).swap).1 = x₁ := by
          rw [hb1]
        have hy1 : (if b1 then x7VertPairs i else (x7VertPairs i).swap).2 = y₁ := by
          rw [hb1]
        have hx2 : (if b2 then x7VertPairs j else (x7VertPairs j).swap).1 = x₂ := by
          rw [hb2]
        have hy2 : (if b2 then x7VertPairs j else (x7VertPairs j).swap).2 = y₂ := by
          rw [hb2]
        have hx3 : (if b3 then x7VertPairs k else (x7VertPairs k).swap).1 = x₃ := by
          rw [hb3]
        have hy3 : (if b3 then x7VertPairs k else (x7VertPairs k).swap).2 = y₃ := by
          rw [hb3]
        dsimp only at hbad
        rw [hx1, hy1, hx2, hy2, hx3, hy3] at hbad
        exact hbad hdist_eq
    have hX7_card : (lucas5X7 : Set (Sym2 (LucasVert 5))).ncard = 7 := by
      rw [Set.ncard_coe_finset, lucas5_x7_card]
    calc 7
        = (lucas5X7 : Set (Sym2 (LucasVert 5))).ncard := hX7_card.symm
      _ ≤ edgeGeneralPositionNum (lucasCube 5) := hX7_egp.ncard_le_edgeGeneralPositionNum

/-- For Lucas cubes, it is false that $\mathrm{gp}_e(\Lambda_n) = 2 F_{n-1}$ for all
$n \ge 4$, since $\mathrm{gp}_e(\Lambda_5) = 7 \ne 6 = 2 F_4$. -/
theorem not_forall_edgeGeneralPositionNum_lucasCube_eq :
    ¬(∀ n : ℕ, 4 ≤ n → edgeGeneralPositionNum (lucasCube n) = 2 * Nat.fib (n - 1)) := by
  intro hall
  have h5 := hall 5 (by omega)
  rw [edgeGeneralPositionNum_lucasCube_five] at h5
  have hfib4 : Nat.fib 4 = 3 := rfl
  omega

end LucasFive

end

end Papers.arxiv_2304_10114
