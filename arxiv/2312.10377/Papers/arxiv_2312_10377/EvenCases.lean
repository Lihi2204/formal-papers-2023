module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10377.SlopeSignature
public import Papers.arxiv_2312_10377.Bipartite

/-!
# Word-Representability of $S_m(n, k)$ for Even $n \ge 4$

This module formalizes Section 4.4 of Sumin Huang, Sergey Kitaev, and Artem Pyatkin, "An embedding
technique in the study of word-representabiliy of graphs" (`arXiv:2312.10377v1`), under standard
Lean axioms:

1. **Shared 10-vertex target graph $H$ (`H₁₀Graph`) and homomorphism classifier
   (`fEvenClassify`, `fEvenClassifyHom`)**:
   Indexes the ten word-form classes
   `0:R₁, 1:B₁, 2:B₃, 3:G₂, 4:G₄, 5:B₄, 6:B₂, 7:G₃, 8:G₁, 9:R₂` on `Fin 10`, defines the shared
   19-edge graph `H₁₀Graph`, and proves that for every even `n ≥ 4`, `m ≥ 1`, and proper
   2-colorings `cB` of $S^<_m(n, k)$ and `cG` of $S^>_m(n, k)$, `fEvenClassify` is a graph
   homomorphism `subSimplifiedDeBruijnGraph m n k →g H₁₀Graph`.
2. **Even `n ≥ 6` (`isWordRepresentable_subSimplifiedDeBruijnGraph_even`)**:
   Constructs the rank-3 acyclic orientation `H₄Digraph` of `H₁₀Graph`, pulls it back along
   `fEvenClassifyHom` using bipartiteness of $S^<_m(n, k)$ and $S^>_m(n, k)$, and rules out all
   four length-4 chorded paths via `SimpleGraph.Hom.isSemiTransitive_pullback_of_rank_three`.
3. **The `n = 4` case (`isWordRepresentable_subSimplifiedDeBruijnGraph_four`)**:
   For `k ≤ 5 * m`, reduces to `k = 5 * m`, constructs the explicit coordinate bipartition
   `A₄Set`, `B₄Set`, `C₄Set` of $S^<_m(4, 5m)$ and its reversal on $S^>_m(4, 5m)$, pulls back
   the rank-3 orientation `H₆Digraph`, and rules out both length-4 chorded paths.

## Main declarations

- `H₁₀Graph`, `H₁₀Graph_def`, `H₁₀Graph_adj`
- `fEvenClassify`, `fEvenClassify_def`, `fEvenClassifyHom`, `fEvenClassifyHom_apply`
- `H₄Digraph`, `H₄Digraph_def`, `H₄Digraph_adj`, `r₄`, `isOrientationOf_H₄Digraph`,
  `isWordRepresentable_subSimplifiedDeBruijnGraph_even`
- `A₄Set`, `B₄Set`, `C₄Set`, `H₆Digraph`, `H₆Digraph_def`, `H₆Digraph_adj`, `r₆`,
  `isOrientationOf_H₆Digraph`, `isWordRepresentable_subSimplifiedDeBruijnGraph_four`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 4.4 (`\label{even-Sec}`), Figure 4, and `\label{leme2n}`:
  `H₁₀Graph`, `fEvenClassify`, `fEvenClassifyHom`, `H₄Digraph`, `r₄`,
  `isWordRepresentable_subSimplifiedDeBruijnGraph_even`.
- Section 4.4, Figure 6, and `\label{lemma-final}`:
  `A₄Set`, `B₄Set`, `C₄Set`, `H₆Digraph`, `r₆`,
  `isWordRepresentable_subSimplifiedDeBruijnGraph_four`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Shared 10-Vertex Target Graph $H$ and Homomorphism Classifier -/

section SharedHomomorphism

/-- Ten-vertex rank-3 acyclic digraph on `Fin 10` (`0:R₁, 1:B₁, 2:B₃, 3:G₂, 4:G₄, 5:B₄, 6:B₂,
7:G₃, 8:G₁, 9:R₂`) orienting the 19-edge target graph for even word lengths `n ≥ 6`. -/
def H₄Digraph : Digraph (Fin 10) where
  Adj u v := (u, v) ∈ ([(0, 4), (3, 0), (0, 5), (0, 8), (0, 7), (5, 9), (9, 6), (1, 9),
    (4, 9), (2, 9), (1, 6), (3, 8), (4, 1), (4, 2), (4, 6), (3, 5), (7, 5), (8, 5),
    (7, 2)] : List (Fin 10 × Fin 10))

/-- Definitional unfolding of `H₄Digraph`. -/
lemma H₄Digraph_def :
    H₄Digraph = ⟨fun u v ↦ (u, v) ∈ ([(0, 4), (3, 0), (0, 5), (0, 8), (0, 7), (5, 9),
      (9, 6), (1, 9), (4, 9), (2, 9), (1, 6), (3, 8), (4, 1), (4, 2), (4, 6), (3, 5),
      (7, 5), (8, 5), (7, 2)] : List (Fin 10 × Fin 10))⟩ := rfl

/-- Adjacency characterization of `H₄Digraph`. -/
@[simp, grind =]
lemma H₄Digraph_adj {u v : Fin 10} :
    H₄Digraph.Adj u v ↔ (u, v) ∈ ([(0, 4), (3, 0), (0, 5), (0, 8), (0, 7), (5, 9), (9, 6),
      (1, 9), (4, 9), (2, 9), (1, 6), (3, 8), (4, 1), (4, 2), (4, 6), (3, 5), (7, 5),
      (8, 5), (7, 2)] : List (Fin 10 × Fin 10)) := Iff.rfl

/-- Decidability of adjacency in `H₄Digraph`. -/
instance instDecidableRelH₄DigraphAdj : DecidableRel H₄Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ ([(0, 4), (3, 0), (0, 5), (0, 8), (0, 7),
    (5, 9), (9, 6), (1, 9), (4, 9), (2, 9), (1, 6), (3, 8), (4, 1), (4, 2), (4, 6),
    (3, 5), (7, 5), (8, 5), (7, 2)] : List (Fin 10 × Fin 10))))

/-- The 10-vertex, 19-edge target simple graph $H$ on `Fin 10` (`0:R₁, 1:B₁, 2:B₃, 3:G₂, 4:G₄,
5:B₄, 6:B₂, 7:G₃, 8:G₁, 9:R₂`) underlying `H₄Digraph`. -/
def H₁₀Graph : SimpleGraph (Fin 10) :=
  H₄Digraph.toSimpleGraphInclusive

/-- Definitional unfolding of `H₁₀Graph`. -/
lemma H₁₀Graph_def : H₁₀Graph = H₄Digraph.toSimpleGraphInclusive := rfl

/-- Adjacency characterization of `H₁₀Graph`. -/
@[simp, grind =]
lemma H₁₀Graph_adj {u v : Fin 10} :
    H₁₀Graph.Adj u v ↔ u ≠ v ∧ (H₄Digraph.Adj u v ∨ H₄Digraph.Adj v u) :=
  SimpleGraph.fromRel_adj _ u v

/-- Decidability of adjacency in `H₁₀Graph`. -/
instance instDecidableRelH₁₀GraphAdj : DecidableRel H₁₀Graph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (H₄Digraph.Adj u v ∨ H₄Digraph.Adj v u))
    H₁₀Graph_adj.symm

private lemma not_hasOddRed_of_hasOddBlue {w : List (Fin 2)} (hr : HasOddRed w)
    (hb : HasOddBlue w) : False :=
  not_hasOddRed_and_hasOddBlue w ⟨hr, hb⟩

private lemma not_hasOddRed_of_hasOddGreen {w : List (Fin 2)} (hr : HasOddRed w)
    (hg : HasOddGreen w) : False :=
  not_hasOddRed_and_hasOddGreen w ⟨hr, hg⟩

private lemma not_hasOddBlue_of_hasOddGreen {w : List (Fin 2)} (hb : HasOddBlue w)
    (hg : HasOddGreen w) : False :=
  not_hasOddBlue_and_hasOddGreen w ⟨hb, hg⟩

private lemma wordSeq_eZero_aOne_ne_eOne_aZero {w : List (Fin 2)}
    (h1 : WordSeq IsEZero IsAOne w) (h2 : WordSeq IsEOne IsAZero w) : False := by
  obtain ⟨u1, v1, rfl, hu1, _⟩ := h1
  obtain ⟨u2, v2, heq, hu2, _⟩ := h2
  have ha0 := isAZero_append_left (v := v1) hu1.isAZero
  have ha1 := isAOne_append_left (v := v2) hu2.isAOne
  rw [heq] at ha0
  simp only [isAZero_iff, isAOne_iff] at ha0 ha1
  exact absurd (ha0.symm.trans ha1) (by decide)

private lemma isOOne_disjoint_oOne_oZero_aOne {w : List (Fin 2)}
    (h1 : IsOOne w) (h2 : WordSeq IsOOne (WordSeq IsOZero IsAOne) w) : False := by
  obtain ⟨u, vs, rfl, _, p, s, rfl, hp, _⟩ := h2
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp.ne_nil
  | cons a t =>
    have ha0 : a = 0 := hp.2 a (by simp [hp_eq])
    have ha1 : a = 1 := h1.2 a (by simp [hp_eq])
    exact absurd (ha0.symm.trans ha1) (by decide)

private lemma isOOne_disjoint_oOne_eZero_bOne {w : List (Fin 2)}
    (h1 : IsOOne w) (h2 : WordSeq IsOOne (WordSeq IsEZero IsBOne) w) : False := by
  obtain ⟨u, vs, rfl, _, p, s, rfl, hp, _⟩ := h2
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp.ne_nil
  | cons a t =>
    have ha0 : a = 0 := hp.2.2 a (by simp [hp_eq])
    have ha1 : a = 1 := h1.2 a (by simp [hp_eq])
    exact absurd (ha0.symm.trans ha1) (by decide)

private lemma oOne_oZero_aOne_disjoint_eZero_bOne {w : List (Fin 2)}
    (h1 : WordSeq IsOOne (WordSeq IsOZero IsAOne) w)
    (h2 : WordSeq IsOOne (WordSeq IsEZero IsBOne) w) : False := by
  obtain ⟨u₁, v₁, rfl, hu₁, p₁, q₁, rfl, hp₁, hq₁⟩ := h1
  obtain ⟨u₂, v₂, heq, hu₂, p₂, q₂, hv₂, hp₂, hq₂⟩ := h2
  have hv₁_ne1 : (p₁ ++ q₁).head? ≠ some 1 := by
    rw [isAZero_append_left hp₁.isAZero]; decide
  have hv₂_ne1 : v₂.head? ≠ some 1 := by
    rw [hv₂, isAZero_append_left hp₂.isAZero]; decide
  obtain ⟨-, hv_eq⟩ := split_leading_run_unique (a := 1) heq hu₁.2 (.inr hv₁_ne1)
    hu₂.2 (.inr hv₂_ne1)
  rw [hv₂] at hv_eq
  have hq₁_ne0 : q₁.head? ≠ some 0 := by rw [hq₁]; decide
  have hq₂_ne0 : q₂ = [] ∨ q₂.head? ≠ some 0 :=
    hq₂.imp id fun h ↦ by rw [h]; decide
  obtain ⟨hp_eq, -⟩ := split_leading_run_unique (a := 0) hv_eq hp₁.2 (.inr hq₁_ne0)
    hp₂.2.2 hq₂_ne0
  have hodd : Odd p₂.length := hp_eq ▸ hp₁.1
  rw [Nat.odd_iff] at hodd
  have hev := Nat.even_iff.mp hp₂.2.1
  omega

private lemma isOZero_disjoint_oZero_oOne_aZero {w : List (Fin 2)}
    (h1 : IsOZero w) (h2 : WordSeq IsOZero (WordSeq IsOOne IsAZero) w) : False := by
  obtain ⟨u, vs, rfl, _, p, s, rfl, hp, _⟩ := h2
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp.ne_nil
  | cons a t =>
    have ha1 : a = 1 := hp.2 a (by simp [hp_eq])
    have ha0 : a = 0 := h1.2 a (by simp [hp_eq])
    exact absurd (ha0.symm.trans ha1) (by decide)

private lemma isOZero_disjoint_oZero_eOne_bZero {w : List (Fin 2)}
    (h1 : IsOZero w) (h2 : WordSeq IsOZero (WordSeq IsEOne IsBZero) w) : False := by
  obtain ⟨u, vs, rfl, _, p, s, rfl, hp, _⟩ := h2
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp.ne_nil
  | cons a t =>
    have ha1 : a = 1 := hp.2.2 a (by simp [hp_eq])
    have ha0 : a = 0 := h1.2 a (by simp [hp_eq])
    exact absurd (ha0.symm.trans ha1) (by decide)

private lemma oZero_oOne_aZero_disjoint_eOne_bZero {w : List (Fin 2)}
    (h1 : WordSeq IsOZero (WordSeq IsOOne IsAZero) w)
    (h2 : WordSeq IsOZero (WordSeq IsEOne IsBZero) w) : False := by
  obtain ⟨u₁, v₁, rfl, hu₁, p₁, q₁, rfl, hp₁, hq₁⟩ := h1
  obtain ⟨u₂, v₂, heq, hu₂, p₂, q₂, hv₂, hp₂, hq₂⟩ := h2
  have hv₁_ne0 : (p₁ ++ q₁).head? ≠ some 0 := by
    rw [isAOne_append_left hp₁.isAOne]; decide
  have hv₂_ne0 : v₂.head? ≠ some 0 := by
    rw [hv₂, isAOne_append_left hp₂.isAOne]; decide
  obtain ⟨-, hv_eq⟩ := split_leading_run_unique (a := 0) heq hu₁.2 (.inr hv₁_ne0)
    hu₂.2 (.inr hv₂_ne0)
  rw [hv₂] at hv_eq
  have hq₁_ne1 : q₁.head? ≠ some 1 := by rw [hq₁]; decide
  have hq₂_ne1 : q₂ = [] ∨ q₂.head? ≠ some 1 :=
    hq₂.imp id fun h ↦ by rw [h]; decide
  obtain ⟨hp_eq, -⟩ := split_leading_run_unique (a := 1) hv_eq hp₁.2 (.inr hq₁_ne1)
    hp₂.2.2 hq₂_ne1
  have hodd : Odd p₂.length := hp_eq ▸ hp₁.1
  rw [Nat.odd_iff] at hodd
  have hev := Nat.even_iff.mp hp₂.2.1
  omega

/-- Shared classifier mapping `GapWordVertex m n k` (for `1 ≤ m`, `Even n`, `4 ≤ n`) into the
10 vertices `Fin 10` (`0:R₁, 1:B₁, 2:B₃, 3:G₂, 4:G₄, 5:B₄, 6:B₂, 7:G₃, 8:G₁, 9:R₂`) from given
proper 2-colorings `cB` of $S^<_m(n, k)$ and `cG` of $S^>_m(n, k)$. -/
noncomputable def fEvenClassify {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) : Fin 10 := by
  classical
  exact
    if WordSeq IsEZero IsAOne (gapWordSign u).val then 0
    else if WordSeq IsEOne IsAZero (gapWordSign u).val then 9
    else if h1 : IsOOne (gapWordSign u).val then
      if cB ⟨u, mem_incGapWordSet.mpr
        ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he u).mpr h1)⟩
      then 6 else 1
    else if WordSeq IsOOne (WordSeq IsOZero IsAOne) (gapWordSign u).val then 2
    else if WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign u).val then 5
    else if h0 : IsOZero (gapWordSign u).val then
      if cG ⟨u, mem_decGapWordSet.mpr
        ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he u).mpr h0)⟩
      then 3 else 8
    else if WordSeq IsOZero (WordSeq IsOOne IsAZero) (gapWordSign u).val then 7
    else 4

private lemma odd_gapWordSign_length {m n k : ℕ} (he : Even n) (hn : 4 ≤ n)
    (u : GapWordVertex m n k) : Odd (gapWordSign u).val.length := by
  rw [DeBruijnVertex.length_val, Nat.odd_iff]
  rw [Nat.even_iff] at he
  omega

private lemma fEvenClassify_cases {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    (fEvenClassify hm he hn cB cG u = 0 ∧ WordSeq IsEZero IsAOne (gapWordSign u).val) ∨
    (fEvenClassify hm he hn cB cG u = 9 ∧ WordSeq IsEOne IsAZero (gapWordSign u).val) ∨
    (fEvenClassify hm he hn cB cG u = 1 ∧
      ∃ h : u ∈ incGapWordSet m n k, cB ⟨u, h⟩ = false) ∨
    (fEvenClassify hm he hn cB cG u = 6 ∧
      ∃ h : u ∈ incGapWordSet m n k, cB ⟨u, h⟩ = true) ∨
    (fEvenClassify hm he hn cB cG u = 2 ∧
      WordSeq IsOOne (WordSeq IsOZero IsAOne) (gapWordSign u).val) ∨
    (fEvenClassify hm he hn cB cG u = 5 ∧
      WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign u).val) ∨
    (fEvenClassify hm he hn cB cG u = 8 ∧
      ∃ h : u ∈ decGapWordSet m n k, cG ⟨u, h⟩ = false) ∨
    (fEvenClassify hm he hn cB cG u = 3 ∧
      ∃ h : u ∈ decGapWordSet m n k, cG ⟨u, h⟩ = true) ∨
    (fEvenClassify hm he hn cB cG u = 7 ∧
      WordSeq IsOZero (WordSeq IsOOne IsAZero) (gapWordSign u).val) ∨
    (fEvenClassify hm he hn cB cG u = 4 ∧
      WordSeq IsOZero (WordSeq IsEOne IsBZero) (gapWordSign u).val) := by
  classical
  dsimp only [fEvenClassify]
  split_ifs with h0 h9 h1 hcb h2 h5 hg hcg h7
  · exact .inl ⟨rfl, h0⟩
  · exact .inr (.inl ⟨rfl, h9⟩)
  · exact .inr (.inr (.inr (.inl ⟨rfl, mem_incGapWordSet.mpr
      ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he u).mpr h1), hcb⟩)))
  · exact .inr (.inr (.inl ⟨rfl, mem_incGapWordSet.mpr
      ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he u).mpr h1),
      Bool.eq_false_iff.mpr hcb⟩))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h5⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, mem_decGapWordSet.mpr
      ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he u).mpr hg), hcg⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, mem_decGapWordSet.mpr
      ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he u).mpr hg),
      Bool.eq_false_iff.mpr hcg⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h7⟩))))))))
  · rcases hasOdd_partition (odd_gapWordSign_length he hn u) with
      (ha | ha) | (ha | ha | ha) | (ha | ha | ha)
    · exact absurd ha h0
    · exact absurd ha h9
    · exact absurd ha h1
    · exact absurd ha h2
    · exact absurd ha h5
    · exact absurd ha hg
    · exact absurd ha h7
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ha⟩))))))))

private lemma fEvenClassify_of_inc {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    {u : GapWordVertex m n k} (hinc : u ∈ incGapWordSet m n k) :
    fEvenClassify hm he hn cB cG u = if cB ⟨u, hinc⟩ then 6 else 1 := by
  classical
  have h1 : IsOOne (gapWordSign u).val :=
    (isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he u).mp (mem_incGapWordSet.mp hinc)
  dsimp only [fEvenClassify]
  rw [ite_eq_right (fun h0 ↦ not_hasOddRed_of_hasOddBlue (.inl h0) (.inl h1)),
    ite_eq_right (fun h9 ↦ not_hasOddRed_of_hasOddBlue (.inr h9) (.inl h1)), dite_eq_left h1]

private lemma fEvenClassify_of_dec {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    {u : GapWordVertex m n k} (hdec : u ∈ decGapWordSet m n k) :
    fEvenClassify hm he hn cB cG u = if cG ⟨u, hdec⟩ then 3 else 8 := by
  classical
  have hg : IsOZero (gapWordSign u).val :=
    (isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he u).mp (mem_decGapWordSet.mp hdec)
  dsimp only [fEvenClassify]
  rw [ite_eq_right (fun h0 ↦ not_hasOddRed_of_hasOddGreen (.inl h0) (.inl hg)),
    ite_eq_right (fun h9 ↦ not_hasOddRed_of_hasOddGreen (.inr h9) (.inl hg)),
    dite_eq_right (fun h1 ↦ not_hasOddBlue_of_hasOddGreen (.inl h1) (.inl hg)),
    ite_eq_right (fun h2 ↦ not_hasOddBlue_of_hasOddGreen (.inr (.inl h2)) (.inl hg)),
    ite_eq_right (fun h5 ↦ not_hasOddBlue_of_hasOddGreen (.inr (.inr h5)) (.inl hg)),
    dite_eq_left hg]

/-- `fEvenClassify` maps `u` to `0` (`R₁`) iff `(gapWordSign u).val` has form `e₀a₁`. -/
lemma fEvenClassify_eq_zero_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool) (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 0 ↔ WordSeq IsEZero IsAOne (gapWordSign u).val :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨_, p⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun h ↦ by classical dsimp only [fEvenClassify]; exact ite_eq_left h⟩

/-- `fEvenClassify` maps `u` to `9` (`R₂`) iff `(gapWordSign u).val` has form `e₁a₀`. -/
lemma fEvenClassify_eq_nine_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool) (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 9 ↔ WordSeq IsEOne IsAZero (gapWordSign u).val :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨_, p⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun h ↦ by
      classical dsimp only [fEvenClassify]
      rw [ite_eq_right (fun h0 ↦ wordSeq_eZero_aOne_ne_eOne_aZero h0 h), ite_eq_left h]⟩

/-- `fEvenClassify` maps `u` to `1` (`B₁`) iff `u ∈ incGapWordSet` and `cB u = false`. -/
lemma fEvenClassify_eq_one_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 1 ↔
      ∃ h : u ∈ incGapWordSet m n k, cB ⟨u, h⟩ = false :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun ⟨hinc, hc⟩ ↦ by rw [fEvenClassify_of_inc hm he hn cB cG hinc, hc]; rfl⟩

/-- `fEvenClassify` maps `u` to `6` (`B₂`) iff `u ∈ incGapWordSet` and `cB u = true`. -/
lemma fEvenClassify_eq_six_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 6 ↔
      ∃ h : u ∈ incGapWordSet m n k, cB ⟨u, h⟩ = true :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun ⟨hinc, hc⟩ ↦ by rw [fEvenClassify_of_inc hm he hn cB cG hinc, hc]; rfl⟩

/-- `fEvenClassify` maps `u` to `2` (`B₃`) iff `(gapWordSign u).val` has form `o₁o₀a₁`. -/
lemma fEvenClassify_eq_two_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 2 ↔
      WordSeq IsOOne (WordSeq IsOZero IsAOne) (gapWordSign u).val :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun h ↦ by
      classical dsimp only [fEvenClassify]
      rw [ite_eq_right (fun h0 ↦ not_hasOddRed_of_hasOddBlue (.inl h0) (.inr (.inl h))),
        ite_eq_right (fun h9 ↦ not_hasOddRed_of_hasOddBlue (.inr h9) (.inr (.inl h))),
        dite_eq_right (fun h1 ↦ isOOne_disjoint_oOne_oZero_aOne h1 h), ite_eq_left h]⟩

/-- `fEvenClassify` maps `u` to `5` (`B₄`) iff `(gapWordSign u).val` has form `o₁e₀b₁`. -/
lemma fEvenClassify_eq_five_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 5 ↔
      WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign u).val :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun h ↦ by
      classical dsimp only [fEvenClassify]
      rw [ite_eq_right (fun h0 ↦ not_hasOddRed_of_hasOddBlue (.inl h0) (.inr (.inr h))),
        ite_eq_right (fun h9 ↦ not_hasOddRed_of_hasOddBlue (.inr h9) (.inr (.inr h))),
        dite_eq_right (fun h1 ↦ isOOne_disjoint_oOne_eZero_bOne h1 h),
        ite_eq_right (fun h2 ↦ oOne_oZero_aOne_disjoint_eZero_bOne h2 h), ite_eq_left h]⟩

/-- `fEvenClassify` maps `u` to `8` (`G₁`) iff `u ∈ decGapWordSet` and `cG u = false`. -/
lemma fEvenClassify_eq_eight_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 8 ↔
      ∃ h : u ∈ decGapWordSet m n k, cG ⟨u, h⟩ = false :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun ⟨hdec, hc⟩ ↦ by rw [fEvenClassify_of_dec hm he hn cB cG hdec, hc]; rfl⟩

/-- `fEvenClassify` maps `u` to `3` (`G₂`) iff `u ∈ decGapWordSet` and `cG u = true`. -/
lemma fEvenClassify_eq_three_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 3 ↔
      ∃ h : u ∈ decGapWordSet m n k, cG ⟨u, h⟩ = true :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, p⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun ⟨hdec, hc⟩ ↦ by rw [fEvenClassify_of_dec hm he hn cB cG hdec, hc]; rfl⟩

/-- `fEvenClassify` maps `u` to `7` (`G₃`) iff `(gapWordSign u).val` has form `o₀o₁a₀`. -/
lemma fEvenClassify_eq_seven_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 7 ↔
      WordSeq IsOZero (WordSeq IsOOne IsAZero) (gapWordSign u).val :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨_, p⟩ | ⟨h', _⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun h ↦ by
      classical dsimp only [fEvenClassify]
      rw [ite_eq_right (fun h0 ↦ not_hasOddRed_of_hasOddGreen (.inl h0) (.inr (.inl h))),
        ite_eq_right (fun h9 ↦ not_hasOddRed_of_hasOddGreen (.inr h9) (.inr (.inl h))),
        dite_eq_right (fun h1 ↦ not_hasOddBlue_of_hasOddGreen (.inl h1) (.inr (.inl h))),
        ite_eq_right (fun h2 ↦ not_hasOddBlue_of_hasOddGreen (.inr (.inl h2)) (.inr (.inl h))),
        ite_eq_right (fun h5 ↦ not_hasOddBlue_of_hasOddGreen (.inr (.inr h5)) (.inr (.inl h))),
        dite_eq_right (fun hg ↦ isOZero_disjoint_oZero_oOne_aZero hg h), ite_eq_left h]⟩

/-- `fEvenClassify` maps `u` to `4` (`G₄`) iff `(gapWordSign u).val` has form `o₀e₁b₀`. -/
lemma fEvenClassify_eq_four_iff {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (u : GapWordVertex m n k) :
    fEvenClassify hm he hn cB cG u = 4 ↔
      WordSeq IsOZero (WordSeq IsEOne IsBZero) (gapWordSign u).val :=
  ⟨fun h ↦ by
    rcases fEvenClassify_cases hm he hn cB cG u with
      ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨_, p⟩ <;> first | exact p | exact absurd (h'.symm.trans h) (by decide),
    fun h ↦ by
      classical dsimp only [fEvenClassify]
      rw [ite_eq_right (fun h0 ↦ not_hasOddRed_of_hasOddGreen (.inl h0) (.inr (.inr h))),
        ite_eq_right (fun h9 ↦ not_hasOddRed_of_hasOddGreen (.inr h9) (.inr (.inr h))),
        dite_eq_right (fun h1 ↦ not_hasOddBlue_of_hasOddGreen (.inl h1) (.inr (.inr h))),
        ite_eq_right (fun h2 ↦ not_hasOddBlue_of_hasOddGreen (.inr (.inl h2)) (.inr (.inr h))),
        ite_eq_right (fun h5 ↦ not_hasOddBlue_of_hasOddGreen (.inr (.inr h5)) (.inr (.inr h))),
        dite_eq_right (fun hg ↦ isOZero_disjoint_oZero_eOne_bZero hg h),
        ite_eq_right (fun h7 ↦ oZero_oOne_aZero_disjoint_eOne_bZero h7 h)]⟩

private lemma wordSeq_isEOne_isOZero_imp_isAZero {w : List (Fin 2)}
    (h : WordSeq IsEOne IsOZero w) : WordSeq IsEOne IsAZero w := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨u, v, rfl, hu, hv.isAZero⟩

private lemma wordSeq_isEZero_isOOne_imp_isAOne {w : List (Fin 2)}
    (h : WordSeq IsEZero IsOOne w) : WordSeq IsEZero IsAOne w := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨u, v, rfl, hu, hv.isAOne⟩

private lemma wordSeq_isOZero_isEOne_imp_isBZero {w : List (Fin 2)}
    (h : WordSeq IsOZero IsEOne w) : WordSeq IsOZero (WordSeq IsEOne IsBZero) w := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨u, v, rfl, hu, v, [], (List.append_nil v).symm, hv, .inl rfl⟩

private lemma wordSeq_isOOne_isEZero_imp_isBOne {w : List (Fin 2)}
    (h : WordSeq IsOOne IsEZero w) : WordSeq IsOOne (WordSeq IsEZero IsBOne) w := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨u, v, rfl, hu, v, [], (List.append_nil v).symm, hv, .inl rfl⟩

private lemma not_hasOddRed_of_deBruijnAdj_self {n : ℕ} (hn : 1 ≤ n)
    {u : DeBruijnVertex (Fin 2) n} (h : DeBruijnAdj u u) (hr : HasOddRed u.val) : False := by
  rw [deBruijnAdj_iff_drop_eq_take hn] at h
  have hconst : ∀ i : ℕ, (hi : i < n) →
      u.val[i]'(by rw [u.length_val]; exact hi) =
        u.val[0]'(by rw [u.length_val]; omega) := fun i ↦ by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hget := congrArg (fun l : List (Fin 2) ↦ l[i]?) h
      have hi1 : i < (u.val.drop 1).length := by simp [u.length_val]; omega
      have hi2 : i < (u.val.take (n - 1)).length := by simp [u.length_val]; omega
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        List.getElem_drop, List.getElem_take, Option.some.injEq] at hget
      have hidx : u.val[i + 1]'(by rw [u.length_val]; exact hi) =
          u.val[1 + i]'(by rw [u.length_val]; omega) := by congr 1; omega
      exact (hidx.trans hget).trans (ih (by omega))
  have hmem : ∀ a b : Fin 2, a ∈ u.val → b ∈ u.val → a = b := by
    intro a b ha hb
    rw [List.mem_iff_getElem] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    rw [u.length_val] at hi hj
    exact (hconst i hi).trans (hconst j hj).symm
  rcases hr with ⟨p, q, hpq, hp, hq⟩ | ⟨p, q, hpq, hp, hq⟩
  · obtain ⟨q', hq'⟩ := isAOne_iff_exists_cons.mp hq
    have h0 : (0 : Fin 2) ∈ u.val := by
      rw [hpq]; exact List.mem_append_left _ (by cases hp_eq : p with
        | nil => exact absurd hp_eq hp.ne_nil
        | cons x _ => rw [← hp.2.2 x (by simp [hp_eq])]; simp)
    have h1 : (1 : Fin 2) ∈ u.val := by rw [hpq, hq']; simp
    exact absurd (hmem 0 1 h0 h1) (by decide)
  · obtain ⟨q', hq'⟩ := isAZero_iff_exists_cons.mp hq
    have h1 : (1 : Fin 2) ∈ u.val := by
      rw [hpq]; exact List.mem_append_left _ (by cases hp_eq : p with
        | nil => exact absurd hp_eq hp.ne_nil
        | cons x _ => rw [← hp.2.2 x (by simp [hp_eq])]; simp)
    have h0 : (0 : Fin 2) ∈ u.val := by rw [hpq, hq']; simp
    exact absurd (hmem 0 1 h0 h1) (by decide)

private lemma fEvenClassify_adj_of_deBruijnAdj {m n k : ℕ} (hm : 1 ≤ m) (he : Even n)
    (hn : 4 ≤ n) (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool)
    {u v : GapWordVertex m n k} (hne : u ≠ v) (huv : DeBruijnAdj u.1 v.1) :
    H₁₀Graph.Adj (fEvenClassify hm he hn cB cG u) (fEvenClassify hm he hn cB cG v) := by
  have hτ : DeBruijnAdj (gapWordSign u) (gapWordSign v) :=
    deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) huv
  have ho_u : Odd (gapWordSign u).val.length := odd_gapWordSign_length he hn u
  have ho_v : Odd (gapWordSign v).val.length := odd_gapWordSign_length he hn v
  have hlen3_u : 3 ≤ (gapWordSign u).val.length := by rw [DeBruijnVertex.length_val]; omega
  have hlen3_v : 3 ≤ (gapWordSign v).val.length := by rw [DeBruijnVertex.length_val]; omega
  let b : Fin 2 := (gapWordSign v).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
  let a : Fin 2 := (gapWordSign u).val[0]'(by rw [DeBruijnVertex.length_val]; omega)
  have hright : (gapWordSign v).val = (gapWordSign u).val.drop 1 ++ [b] :=
    gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) huv
  have hleft : (gapWordSign u).val = a :: (gapWordSign v).val.dropLast :=
    gapWordSign_eq_cons_dropLast_of_deBruijnAdj (by omega) huv
  have adj_inc : ∀ (hu : u ∈ incGapWordSet m n k) (hv : v ∈ incGapWordSet m n k),
      H₁₀Graph.Adj (fEvenClassify hm he hn cB cG u) (fEvenClassify hm he hn cB cG v) := by
    intro hu hv
    have hadj_inc : (incSimplifiedDeBruijnGraph m n k).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj]
      exact ⟨fun heq ↦ hne (Subtype.ext heq), .inl huv⟩
    have hc := cB.valid hadj_inc
    cases hcu : cB ⟨u, hu⟩ <;> cases hcv : cB ⟨v, hv⟩
    · exact absurd (hcu.trans hcv.symm) hc
    · rw [(fEvenClassify_eq_one_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩,
        (fEvenClassify_eq_six_iff hm he hn cB cG v).mpr ⟨hv, hcv⟩]; decide
    · rw [(fEvenClassify_eq_six_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩,
        (fEvenClassify_eq_one_iff hm he hn cB cG v).mpr ⟨hv, hcv⟩]; decide
    · exact absurd (hcu.trans hcv.symm) hc
  have adj_dec : ∀ (hu : u ∈ decGapWordSet m n k) (hv : v ∈ decGapWordSet m n k),
      H₁₀Graph.Adj (fEvenClassify hm he hn cB cG u) (fEvenClassify hm he hn cB cG v) := by
    intro hu hv
    have hadj_dec : (decSimplifiedDeBruijnGraph m n k).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [decSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj]
      exact ⟨fun heq ↦ hne (Subtype.ext heq), .inl huv⟩
    have hc := cG.valid hadj_dec
    cases hcu : cG ⟨u, hu⟩ <;> cases hcv : cG ⟨v, hv⟩
    · exact absurd (hcu.trans hcv.symm) hc
    · rw [(fEvenClassify_eq_eight_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩,
        (fEvenClassify_eq_three_iff hm he hn cB cG v).mpr ⟨hv, hcv⟩]; decide
    · rw [(fEvenClassify_eq_three_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩,
        (fEvenClassify_eq_eight_iff hm he hn cB cG v).mpr ⟨hv, hcv⟩]; decide
    · exact absurd (hcu.trans hcv.symm) hc
  have h1_9 : ∀ (hu : u ∈ incGapWordSet m n k),
      WordSeq IsEOne IsAZero (gapWordSign v).val →
      H₁₀Graph.Adj (fEvenClassify hm he hn cB cG u) (fEvenClassify hm he hn cB cG v) := by
    intro hu hv
    rw [(fEvenClassify_eq_nine_iff hm he hn cB cG v).mpr hv]
    cases hcu : cB ⟨u, hu⟩
    · rw [(fEvenClassify_eq_one_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩]; decide
    · rw [(fEvenClassify_eq_six_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩]; decide
  have h8_0 : ∀ (hu : u ∈ decGapWordSet m n k),
      WordSeq IsEZero IsAOne (gapWordSign v).val →
      H₁₀Graph.Adj (fEvenClassify hm he hn cB cG u) (fEvenClassify hm he hn cB cG v) := by
    intro hu hv
    rw [(fEvenClassify_eq_zero_iff hm he hn cB cG v).mpr hv]
    cases hcu : cG ⟨u, hu⟩
    · rw [(fEvenClassify_eq_eight_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩]; decide
    · rw [(fEvenClassify_eq_three_iff hm he hn cB cG u).mpr ⟨hu, hcu⟩]; decide
  by_cases hred_u : HasOddRed (gapWordSign u).val
  · have hnot_red_v : ¬ HasOddRed (gapWordSign v).val := by
      intro hred_v
      by_cases hsign : gapWordSign u = gapWordSign v
      · rw [← hsign] at hτ
        exact not_hasOddRed_of_deBruijnAdj_self (by omega) hτ hred_u
      · have hadj_s :
            (simplifiedDeBruijnGraph (Fin 2) (n - 1)).Adj (gapWordSign u) (gapWordSign v) :=
          simplifiedDeBruijnGraph_adj.mpr ⟨hsign, .inl hτ⟩
        have hcol := (simplifiedDeBruijnTwoColoring (n - 1)).valid hadj_s
        have ho_nm1 : Odd (n - 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
        have hc1 := (simplifiedDeBruijnTwoColoring_eq_red_iff_odd ho_nm1 (gapWordSign u)).mpr hred_u
        have hc2 := (simplifiedDeBruijnTwoColoring_eq_red_iff_odd ho_nm1 (gapWordSign v)).mpr hred_v
        exact hcol (hc1.trans hc2.symm)
    rcases hasOdd_partition ho_v with hred_v | hblue_v | hgreen_v
    · exact absurd hred_v hnot_red_v
    · rcases hblue_v with h1 | h2 | h5
      · rcases isOOne_shift_left h1 hlen3_v a with ⟨-, -, h1u⟩ | ⟨-, h4u⟩
        · rw [← hleft] at h1u
          exact absurd (.inl h1u) (fun hb ↦ not_hasOddRed_of_hasOddBlue hred_u hb)
        · rw [← hleft] at h4u
          exact absurd (.inr (.inr (wordSeq_isOZero_isEOne_imp_isBZero h4u)))
            (fun hg ↦ not_hasOddRed_of_hasOddGreen hred_u hg)
      · rcases odd_oOne_oZero_aOne_shift_left h2 a with h9u | h7u
        · rw [← hleft] at h9u
          rw [(fEvenClassify_eq_nine_iff hm he hn cB cG u).mpr h9u,
            (fEvenClassify_eq_two_iff hm he hn cB cG v).mpr h2]; decide
        · rw [← hleft] at h7u
          exact absurd (.inr (.inl h7u)) (fun hg ↦ not_hasOddRed_of_hasOddGreen hred_u hg)
      · rcases odd_oOne_eZero_bOne_shift_left h5 a with h9u | h7u
        · rw [← hleft] at h9u
          rw [(fEvenClassify_eq_nine_iff hm he hn cB cG u).mpr h9u,
            (fEvenClassify_eq_five_iff hm he hn cB cG v).mpr h5]; decide
        · rw [← hleft] at h7u
          exact absurd (.inr (.inl h7u)) (fun hg ↦ not_hasOddRed_of_hasOddGreen hred_u hg)
    · rcases hgreen_v with hg | h7 | h4
      · rcases isOZero_shift_left hg hlen3_v a with ⟨-, -, hgu⟩ | ⟨-, h5u⟩
        · rw [← hleft] at hgu
          exact absurd (.inl hgu) (fun hg' ↦ not_hasOddRed_of_hasOddGreen hred_u hg')
        · rw [← hleft] at h5u
          exact absurd (.inr (.inr (wordSeq_isOOne_isEZero_imp_isBOne h5u)))
            (fun hb ↦ not_hasOddRed_of_hasOddBlue hred_u hb)
      · rcases odd_oZero_oOne_aZero_shift_left h7 a with h0u | h2u
        · rw [← hleft] at h0u
          rw [(fEvenClassify_eq_zero_iff hm he hn cB cG u).mpr h0u,
            (fEvenClassify_eq_seven_iff hm he hn cB cG v).mpr h7]; decide
        · rw [← hleft] at h2u
          exact absurd (.inr (.inl h2u)) (fun hb ↦ not_hasOddRed_of_hasOddBlue hred_u hb)
      · rcases odd_oZero_eOne_bZero_shift_left h4 a with h0u | h2u
        · rw [← hleft] at h0u
          rw [(fEvenClassify_eq_zero_iff hm he hn cB cG u).mpr h0u,
            (fEvenClassify_eq_four_iff hm he hn cB cG v).mpr h4]; decide
        · rw [← hleft] at h2u
          exact absurd (.inr (.inl h2u)) (fun hb ↦ not_hasOddRed_of_hasOddBlue hred_u hb)
  · rcases hasOdd_partition ho_u with hred_u' | hblue_u | hgreen_u
    · exact absurd hred_u' hred_u
    · rcases hblue_u with h1 | h2 | h5
      · have hu_inc : u ∈ incGapWordSet m n k :=
          mem_incGapWordSet.mpr ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he u).mpr h1)
        rcases isOOne_shift_right h1 hlen3_u b with ⟨-, -, h1v⟩ | ⟨-, h9v⟩
        · rw [← hright] at h1v
          exact adj_inc hu_inc (mem_incGapWordSet.mpr
            ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he v).mpr h1v))
        · rw [← hright] at h9v
          exact h1_9 hu_inc (wordSeq_isEOne_isOZero_imp_isAZero h9v)
      · rw [(fEvenClassify_eq_two_iff hm he hn cB cG u).mpr h2]
        rcases odd_oOne_oZero_aOne_shift_right ho_u h2 b with h9v | h7v | h4v
        · rw [← hright] at h9v; rw [(fEvenClassify_eq_nine_iff hm he hn cB cG v).mpr h9v]; decide
        · rw [← hright] at h7v; rw [(fEvenClassify_eq_seven_iff hm he hn cB cG v).mpr h7v]; decide
        · rw [← hright] at h4v; rw [(fEvenClassify_eq_four_iff hm he hn cB cG v).mpr h4v]; decide
      · rw [(fEvenClassify_eq_five_iff hm he hn cB cG u).mpr h5]
        rcases odd_oOne_eZero_bOne_shift_right h5 b with h9v | h0v | hgv
        · rw [← hright] at h9v; rw [(fEvenClassify_eq_nine_iff hm he hn cB cG v).mpr h9v]; decide
        · rw [← hright] at h0v; rw [(fEvenClassify_eq_zero_iff hm he hn cB cG v).mpr h0v]; decide
        · rw [← hright] at hgv
          have hv_dec : v ∈ decGapWordSet m n k := mem_decGapWordSet.mpr
            ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he v).mpr hgv)
          cases hcv : cG ⟨v, hv_dec⟩
          · rw [(fEvenClassify_eq_eight_iff hm he hn cB cG v).mpr ⟨hv_dec, hcv⟩]; decide
          · rw [(fEvenClassify_eq_three_iff hm he hn cB cG v).mpr ⟨hv_dec, hcv⟩]; decide
    · rcases hgreen_u with hg | h7 | h4
      · have hu_dec : u ∈ decGapWordSet m n k :=
          mem_decGapWordSet.mpr ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he u).mpr hg)
        rcases isOZero_shift_right hg hlen3_u b with ⟨-, -, hgv⟩ | ⟨-, h0v⟩
        · rw [← hright] at hgv
          exact adj_dec hu_dec (mem_decGapWordSet.mpr
            ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he v).mpr hgv))
        · rw [← hright] at h0v
          exact h8_0 hu_dec (wordSeq_isEZero_isOOne_imp_isAOne h0v)
      · rw [(fEvenClassify_eq_seven_iff hm he hn cB cG u).mpr h7]
        rcases odd_oZero_oOne_aZero_shift_right ho_u h7 b with h0v | h2v | h5v
        · rw [← hright] at h0v; rw [(fEvenClassify_eq_zero_iff hm he hn cB cG v).mpr h0v]; decide
        · rw [← hright] at h2v; rw [(fEvenClassify_eq_two_iff hm he hn cB cG v).mpr h2v]; decide
        · rw [← hright] at h5v; rw [(fEvenClassify_eq_five_iff hm he hn cB cG v).mpr h5v]; decide
      · rw [(fEvenClassify_eq_four_iff hm he hn cB cG u).mpr h4]
        rcases odd_oZero_eOne_bZero_shift_right h4 b with h0v | h9v | h1v
        · rw [← hright] at h0v; rw [(fEvenClassify_eq_zero_iff hm he hn cB cG v).mpr h0v]; decide
        · rw [← hright] at h9v; rw [(fEvenClassify_eq_nine_iff hm he hn cB cG v).mpr h9v]; decide
        · rw [← hright] at h1v
          have hv_inc : v ∈ incGapWordSet m n k := mem_incGapWordSet.mpr
            ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he v).mpr h1v)
          cases hcv : cB ⟨v, hv_inc⟩
          · rw [(fEvenClassify_eq_one_iff hm he hn cB cG v).mpr ⟨hv_inc, hcv⟩]; decide
          · rw [(fEvenClassify_eq_six_iff hm he hn cB cG v).mpr ⟨hv_inc, hcv⟩]; decide

/-- The shared homomorphism `fEvenClassifyHom : subSimplifiedDeBruijnGraph m n k →g H₁₀Graph`
for any `1 ≤ m`, even `n ≥ 4`, and proper 2-colorings `cB` of $S^<_m(n, k)$ and `cG` of
$S^>_m(n, k)$. -/
noncomputable def fEvenClassifyHom {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool) :
    subSimplifiedDeBruijnGraph m n k →g H₁₀Graph where
  toFun := fEvenClassify hm he hn cB cG
  map_rel' {u v} hadj := by
    have hne : u ≠ v := (subSimplifiedDeBruijnGraph m n k).ne_of_adj hadj
    rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
    rcases hadj.2 with huv | hvu
    · exact fEvenClassify_adj_of_deBruijnAdj hm he hn cB cG hne huv
    · exact (fEvenClassify_adj_of_deBruijnAdj hm he hn cB cG hne.symm hvu).symm

/-- Application of `fEvenClassifyHom` evaluates to `fEvenClassify`. -/
@[simp, grind =]
lemma fEvenClassifyHom_apply {m n k : ℕ} (hm : 1 ≤ m) (he : Even n) (hn : 4 ≤ n)
    (cB : (incSimplifiedDeBruijnGraph m n k).Coloring Bool)
    (cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool) (u : GapWordVertex m n k) :
    fEvenClassifyHom hm he hn cB cG u = fEvenClassify hm he hn cB cG u := rfl

end SharedHomomorphism

/-! ### 2. Word-Representability of $S_m(n, k)$ for Even $n \ge 6$ -/

section EvenGeSix

private lemma isWordRepresentable_subSimplifiedDeBruijnGraph_zero_k {m n : ℕ} (hn : 1 ≤ n) :
    (subSimplifiedDeBruijnGraph m n 0).IsWordRepresentable := by
  have hempty : IsEmpty (GapWordVertex m n 0) :=
    ⟨fun u ↦ Fin.elim0 (u.1.val[0]'(by rw [u.1.length_val]; omega))⟩
  have hcol : (subSimplifiedDeBruijnGraph m n 0).Colorable 3 :=
    ⟨SimpleGraph.Coloring.mk (fun u ↦ IsEmpty.elim hempty u)
      (fun {u} _ ↦ IsEmpty.elim hempty u)⟩
  exact hcol.isWordRepresentable

private lemma coloring_bool_of_isBipartite {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) :
    Nonempty (G.Coloring Bool) := by
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ decide (c u = 1)) fun {u v} hadj heq ↦ ?_⟩
  have hvalid := c.valid hadj
  by_cases hu : c u = 1 <;> by_cases hv : c v = 1
  · exact hvalid (hu.trans hv.symm)
  · simp [hu, hv] at heq
  · simp [hu, hv] at heq
  · have hu0 : c u = 0 := Fin.ext (by have := (c u).isLt; have := Fin.val_ne_of_ne hu; omega)
    have hv0 : c v = 0 := Fin.ext (by have := (c v).isLt; have := Fin.val_ne_of_ne hv; omega)
    exact hvalid (hu0.trans hv0.symm)

private lemma drop_one_append_of_ne_nil {α : Type*} {a b : List α} (ha : a ≠ []) :
    (a ++ b).drop 1 = a.drop 1 ++ b := by
  cases a with
  | nil => exact absurd rfl ha
  | cons _ _ => rfl

private lemma exists_cons_of_isOOne {w : List (Fin 2)} (h : IsOOne w) : ∃ t, w = 1 :: t := by
  cases hw : w with
  | nil => exact absurd hw h.ne_nil
  | cons x t => exact ⟨t, congrArg (· :: t) (h.2 x (by simp [hw]))⟩

private lemma exists_cons_of_isOZero {w : List (Fin 2)} (h : IsOZero w) : ∃ t, w = 0 :: t := by
  cases hw : w with
  | nil => exact absurd hw h.ne_nil
  | cons x t => exact ⟨t, congrArg (· :: t) (h.2 x (by simp [hw]))⟩

/-- Rank function witnessing that `H₄Digraph` is a rank-3 acyclic orientation of `H₁₀Graph`. -/
def r₄ : Fin 10 → ℤ
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 0 | 4 => 2
  | 5 => 3 | 6 => 5 | 7 => 2 | 8 => 2 | 9 => 4

/-- `H₄Digraph` is a valid orientation of `H₁₀Graph`. -/
theorem isOrientationOf_H₄Digraph : H₄Digraph.IsOrientationOf H₁₀Graph :=
  ⟨fun x y hxy hyx ↦ by revert x y hxy hyx; decide, rfl⟩

private lemma H₄Digraph_rank_step ⦃x y : Fin 10⦄ (h : H₄Digraph.Adj x y) :
    1 ≤ r₄ y - r₄ x ∧ r₄ y - r₄ x ≤ 3 := by
  revert x y h; decide

private lemma H₄Digraph_chorded_four_paths {a b c d : Fin 10}
    (hab : H₄Digraph.Adj a b) (hbc : H₄Digraph.Adj b c) (hcd : H₄Digraph.Adj c d)
    (had : H₄Digraph.Adj a d) :
    (a = 3 ∧ b = 0 ∧ c = 8 ∧ d = 5) ∨ (a = 3 ∧ b = 0 ∧ c = 7 ∧ d = 5) ∨
    (a = 4 ∧ b = 1 ∧ c = 9 ∧ d = 6) ∨ (a = 4 ∧ b = 2 ∧ c = 9 ∧ d = 6) := by
  have h1 := H₄Digraph_rank_step hab; have h2 := H₄Digraph_rank_step hbc
  have h3 := H₄Digraph_rank_step hcd; have h4 := H₄Digraph_rank_step had
  fin_cases a <;> fin_cases d <;> (try exact absurd had (by decide)) <;>
    (try (dsimp [r₄] at h1 h2 h3 h4; omega)) <;>
  · fin_cases b <;> fin_cases c <;>
      first | exact absurd hab (by decide) | exact absurd hbc (by decide) |
        exact absurd hcd (by decide) | simp

private lemma eq_of_deBruijnAdj_common {m n k : ℕ} (hn : 2 ≤ n)
    {a b c d : GapWordVertex m n k} (hac : DeBruijnAdj a.1 c.1) (hbc : DeBruijnAdj b.1 c.1)
    (hda : DeBruijnAdj d.1 a.1) (hdb : DeBruijnAdj d.1 b.1) : a = b := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at hac hbc hda hdb
  have hdrop : a.1.val.drop 1 = b.1.val.drop 1 := hac.trans hbc.symm
  have htake : a.1.val.take (n - 1) = b.1.val.take (n - 1) := hda.symm.trans hdb
  have hget := congrArg (fun l : List (Fin k) ↦ l[0]?) htake
  have h0_lt : 0 < n - 1 := by omega
  have ha_len : 0 < a.1.val.length := by rw [a.1.length_val]; omega
  have hb_len : 0 < b.1.val.length := by rw [b.1.length_val]; omega
  have h0a : (a.1.val.take (n - 1))[0]? = some (a.1.val[0]'ha_len) := by
    rw [List.getElem?_take_of_lt h0_lt, List.getElem?_eq_getElem ha_len]
  have h0b : (b.1.val.take (n - 1))[0]? = some (b.1.val[0]'hb_len) := by
    rw [List.getElem?_take_of_lt h0_lt, List.getElem?_eq_getElem hb_len]
  rw [h0a, h0b, Option.some.injEq] at hget
  ext1; ext1
  have ha_cons := List.drop_eq_getElem_cons ha_len
  have hb_cons := List.drop_eq_getElem_cons hb_len
  simp only [List.drop_zero] at ha_cons hb_cons
  rw [ha_cons, hb_cons, hget, hdrop]

private lemma not_deBruijnAdj_const_right_of_mem_drop {m n k : ℕ} (hn : 4 ≤ n) {a b : Fin 2}
    (hab : b ≠ a) {u v : GapWordVertex m n k} (hmem : b ∈ (gapWordSign u).val.drop 1)
    (hconst : ∀ x ∈ (gapWordSign v).val, x = a) : ¬ DeBruijnAdj u.1 v.1 := by
  intro huv
  have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) huv
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hτ
  rw [show n - 1 - 1 = n - 2 by omega] at hτ
  exact hab (hconst b (List.mem_of_mem_take (hτ ▸ hmem)))

private lemma not_deBruijnAdj_const_left_of_head_zero {m n k : ℕ} (hn : 4 ≤ n) {a b : Fin 2}
    (hab : b ≠ a) {u v : GapWordVertex m n k} (hconst : ∀ x ∈ (gapWordSign u).val, x = a)
    (hv0 : (gapWordSign v).val[0]'(by rw [DeBruijnVertex.length_val]; omega) = b) :
    ¬ DeBruijnAdj u.1 v.1 := by
  intro huv
  have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) huv
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hτ
  have hlt : 0 < ((gapWordSign v).val.take (n - 2)).length := by
    simp [DeBruijnVertex.length_val]; omega
  have h0 : ((gapWordSign v).val.take (n - 2))[0]'hlt = b := by rw [List.getElem_take]; exact hv0
  have hmem : b ∈ (gapWordSign u).val.drop 1 := by
    rw [show n - 1 - 1 = n - 2 by omega] at hτ
    rw [hτ, ← h0]; exact List.getElem_mem hlt
  exact hab (hconst b (List.mem_of_mem_drop hmem))

private lemma mem_drop_one_of_eZero_aOne {w : List (Fin 2)} (h : WordSeq IsEZero IsAOne w) :
    (1 : Fin 2) ∈ w.drop 1 := by
  obtain ⟨p, q, rfl, hp, hq⟩ := h
  rw [drop_one_append_of_ne_nil hp.ne_nil]
  obtain ⟨q', rfl⟩ := isAOne_iff_exists_cons.mp hq; simp

private lemma mem_drop_one_of_eOne_aZero {w : List (Fin 2)} (h : WordSeq IsEOne IsAZero w) :
    (0 : Fin 2) ∈ w.drop 1 := by
  obtain ⟨p, q, rfl, hp, hq⟩ := h
  rw [drop_one_append_of_ne_nil hp.ne_nil]
  obtain ⟨q', rfl⟩ := isAZero_iff_exists_cons.mp hq; simp

private lemma head_eq_of_wordSeq_isOOne {n : ℕ} (hn : 4 ≤ n) {w : List (Fin 2)}
    (hlen : w.length = n - 1) {Q : List (Fin 2) → Prop} (h : WordSeq IsOOne Q w) :
    w[0]'(by omega) = 1 := by
  obtain ⟨p, _, hpq, hp, _⟩ := h
  obtain ⟨p', rfl⟩ := exists_cons_of_isOOne hp
  simp [hpq]

private lemma head_eq_of_wordSeq_isOZero {n : ℕ} (hn : 4 ≤ n) {w : List (Fin 2)}
    (hlen : w.length = n - 1) {Q : List (Fin 2) → Prop} (h : WordSeq IsOZero Q w) :
    w[0]'(by omega) = 0 := by
  obtain ⟨p, _, hpq, hp, _⟩ := h
  obtain ⟨p', rfl⟩ := exists_cons_of_isOZero hp
  simp [hpq]

private lemma singleton_replicate_not_odd_even {a b : Fin 2} (hab : a ≠ b) {n : ℕ} (he : Even n)
    (hn : 6 ≤ n) {u p q : List (Fin 2)} (hu : ∀ x ∈ u, x = a) (hp_ev : Even p.length)
    (hp_all : ∀ x ∈ p, x = b) (hq : q = [] ∨ q.head? = some a) (hp_ne : p ≠ [])
    (heq : u ++ (p ++ q) = [a] ++ (List.replicate (n - 3) b ++ [a])) : False := by
  have hpq_ne : (p ++ q).head? ≠ some a := by
    rw [List.head?_append_of_ne_nil _ hp_ne]
    cases hp_eq : p with
    | nil => exact absurd hp_eq hp_ne
    | cons z _ => simp [hp_all z (by simp [hp_eq]), hab.symm]
  have hrep_ne : (List.replicate (n - 3) b ++ [a]).head? ≠ some a := by
    have hne : List.replicate (n - 3) b ≠ [] := by simp; omega
    rw [List.head?_append_of_ne_nil _ hne]
    cases hrep : List.replicate (n - 3) b with
    | nil => exact absurd hrep hne
    | cons z _ =>
      have hzb : z = b := List.eq_of_mem_replicate (hrep ▸ List.mem_cons_self)
      simp [hzb, hab.symm]
  obtain ⟨-, hpq_eq⟩ := split_leading_run_unique (a := a) heq hu (.inr hpq_ne)
    (by simp) (.inr hrep_ne)
  have hq_ne : q = [] ∨ q.head? ≠ some b := hq.imp id fun h ↦ by rw [h]; simp [hab]
  obtain ⟨hp_eq, -⟩ := split_leading_run_unique (a := b) hpq_eq hp_all hq_ne
    (fun x hx ↦ List.eq_of_mem_replicate hx) (.inr (by simp [hab]))
  have hp_len : p.length = n - 3 := by rw [hp_eq, List.length_replicate]
  have hev : Even (n - 3) := hp_len ▸ hp_ev
  rw [Nat.even_iff] at he hev; omega

private lemma even_ge_six_path_3075_absurd {m n k : ℕ} (he : Even n) (hn : 6 ≤ n)
    {v0 v1 v2 v3 : GapWordVertex m n k}
    (hv0 : IsOZero (gapWordSign v0).val) (hv1 : WordSeq IsEZero IsAOne (gapWordSign v1).val)
    (hv2 : WordSeq IsOZero (WordSeq IsOOne IsAZero) (gapWordSign v2).val)
    (hv3 : WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign v3).val)
    (h01 : (subSimplifiedDeBruijnGraph m n k).Adj v0 v1)
    (h12 : (subSimplifiedDeBruijnGraph m n k).Adj v1 v2)
    (h23 : (subSimplifiedDeBruijnGraph m n k).Adj v2 v3) : False := by
  have hd01 : DeBruijnAdj v0.1 v1.1 := by
    rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h01
    exact h01.2.resolve_right (not_deBruijnAdj_const_right_of_mem_drop (by omega) (by decide)
      (mem_drop_one_of_eZero_aOne hv1) hv0.2)
  have hv0_rep : (gapWordSign v0).val = List.replicate (n - 1) 0 :=
    List.eq_replicate_iff.mpr ⟨(gapWordSign v0).length_val, hv0.2⟩
  let b1 : Fin 2 := (gapWordSign v1).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
  have hv1_eq : (gapWordSign v1).val = List.replicate (n - 2) 0 ++ [b1] := by
    have hdrop := gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) hd01
    rwa [hv0_rep, List.drop_replicate, show n - 1 - 1 = n - 2 by omega] at hdrop
  have hb1 : b1 = 1 := by
    obtain ⟨p, q, hpq, _, hq⟩ := hv1
    obtain ⟨q', rfl⟩ := isAOne_iff_exists_cons.mp hq
    have h1mem : (1 : Fin 2) ∈ (gapWordSign v1).val := by rw [hpq]; simp
    rw [hv1_eq, List.mem_append, List.mem_replicate, List.mem_singleton] at h1mem
    exact h1mem.elim (fun ⟨_, h⟩ ↦ absurd h (by decide)) Eq.symm
  rw [hb1] at hv1_eq
  have hd12 : DeBruijnAdj v1.1 v2.1 := by
    rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h12
    refine h12.2.resolve_right fun hd21 ↦ ?_
    have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) hd21
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hτ
    obtain ⟨p, q, hpq, hp, q1, r, hqr, hq1, _⟩ := hv2
    have h1mem : (1 : Fin 2) ∈ (gapWordSign v2).val.drop 1 := by
      rw [hpq, drop_one_append_of_ne_nil hp.ne_nil, hqr]
      obtain ⟨q1', rfl⟩ := exists_cons_of_isOOne hq1; simp
    rw [show n - 1 - 1 = n - 2 by omega] at hτ
    rw [hτ, hv1_eq,
      List.take_left' (by simp : (List.replicate (n - 2) (0 : Fin 2)).length = n - 2),
      List.mem_replicate] at h1mem
    exact absurd h1mem.2 (by decide)
  let b2 : Fin 2 := (gapWordSign v2).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
  have hv2_eq : (gapWordSign v2).val = List.replicate (n - 3) 0 ++ [1, b2] := by
    have hdrop := gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) hd12
    rw [hv1_eq, drop_one_append_of_ne_nil (by simp; omega), List.drop_replicate,
      List.append_assoc] at hdrop
    simpa only [show n - 2 - 1 = n - 3 by omega, List.singleton_append] using hdrop
  rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h23
  rcases h23.2 with hd23 | hd32
  · let b3 : Fin 2 := (gapWordSign v3).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
    have hv3_eq : (gapWordSign v3).val = List.replicate (n - 4) 0 ++ [1, b2, b3] := by
      have hdrop := gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) hd23
      rw [hv2_eq, drop_one_append_of_ne_nil (by simp; omega), List.drop_replicate,
        List.append_assoc] at hdrop
      simpa only [show n - 3 - 1 = n - 4 by omega, List.cons_append,
        List.singleton_append, List.nil_append] using hdrop
    have h0_eq := head_eq_of_wordSeq_isOOne (by omega) (gapWordSign v3).length_val hv3
    have h0_zero : (gapWordSign v3).val[0]'(by rw [DeBruijnVertex.length_val]; omega) = 0 := by
      simp [hv3_eq, List.getElem_append_left (by simp; omega : 0 < (List.replicate (n - 4)
        (0 : Fin 2)).length)]
    exact absurd (h0_zero.symm.trans h0_eq) (by decide)
  · have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) hd32
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hτ
    have hv2_take : (gapWordSign v2).val.take (n - 2) = List.replicate (n - 3) 0 ++ [1] := by
      rw [hv2_eq, show [1, b2] = [1] ++ [b2] by rfl, ← List.append_assoc,
        List.take_left' (by simp; omega)]
    rw [show n - 1 - 1 = n - 2 by omega, hv2_take] at hτ
    have hv3_0 := head_eq_of_wordSeq_isOOne (by omega) (gapWordSign v3).length_val hv3
    obtain ⟨u, vs, hu_eq, hu, p, q, hvs_eq, hp, hq⟩ := hv3
    have hd := List.drop_eq_getElem_cons (by rw [DeBruijnVertex.length_val]; omega :
      0 < (gapWordSign v3).val.length)
    simp only [List.drop_zero] at hd
    rw [hv3_0, hτ] at hd
    exact singleton_replicate_not_odd_even (by decide) he hn hu.2 hp.2.1 hp.2.2 hq hp.ne_nil
      (by simpa only [hu_eq, hvs_eq, List.singleton_append] using hd)

private lemma even_ge_six_path_4296_absurd {m n k : ℕ} (he : Even n) (hn : 6 ≤ n)
    {v0 v1 v2 v3 : GapWordVertex m n k}
    (hv0 : WordSeq IsOZero (WordSeq IsEOne IsBZero) (gapWordSign v0).val)
    (hv1 : WordSeq IsOOne (WordSeq IsOZero IsAOne) (gapWordSign v1).val)
    (hv2 : WordSeq IsEOne IsAZero (gapWordSign v2).val) (hv3 : IsOOne (gapWordSign v3).val)
    (h01 : (subSimplifiedDeBruijnGraph m n k).Adj v0 v1)
    (h12 : (subSimplifiedDeBruijnGraph m n k).Adj v1 v2)
    (h23 : (subSimplifiedDeBruijnGraph m n k).Adj v2 v3) : False := by
  have hd32 : DeBruijnAdj v3.1 v2.1 := by
    rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h23
    exact h23.2.resolve_left (not_deBruijnAdj_const_right_of_mem_drop (by omega) (by decide)
      (mem_drop_one_of_eOne_aZero hv2) hv3.2)
  have hv3_rep : (gapWordSign v3).val = List.replicate (n - 1) 1 :=
    List.eq_replicate_iff.mpr ⟨(gapWordSign v3).length_val, hv3.2⟩
  let b2 : Fin 2 := (gapWordSign v2).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
  have hv2_eq : (gapWordSign v2).val = List.replicate (n - 2) 1 ++ [b2] := by
    have hdrop := gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) hd32
    rwa [hv3_rep, List.drop_replicate, show n - 1 - 1 = n - 2 by omega] at hdrop
  have hb2 : b2 = 0 := by
    obtain ⟨p, q, hpq, _, hq⟩ := hv2
    obtain ⟨q', rfl⟩ := isAZero_iff_exists_cons.mp hq
    have h0mem : (0 : Fin 2) ∈ (gapWordSign v2).val := by rw [hpq]; simp
    rw [hv2_eq, List.mem_append, List.mem_replicate, List.mem_singleton] at h0mem
    exact h0mem.elim (fun ⟨_, h⟩ ↦ absurd h (by decide)) Eq.symm
  rw [hb2] at hv2_eq
  have hd21 : DeBruijnAdj v2.1 v1.1 := by
    rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h12
    refine h12.2.resolve_left fun hd12 ↦ ?_
    have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) hd12
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hτ
    obtain ⟨p, q, hpq, hp, q0, r, hqr, hq0, _⟩ := hv1
    have h0mem : (0 : Fin 2) ∈ (gapWordSign v1).val.drop 1 := by
      rw [hpq, drop_one_append_of_ne_nil hp.ne_nil, hqr]
      obtain ⟨q0', rfl⟩ := exists_cons_of_isOZero hq0; simp
    rw [show n - 1 - 1 = n - 2 by omega] at hτ
    rw [hτ, hv2_eq,
      List.take_left' (by simp : (List.replicate (n - 2) (1 : Fin 2)).length = n - 2),
      List.mem_replicate] at h0mem
    exact absurd h0mem.2 (by decide)
  let b1 : Fin 2 := (gapWordSign v1).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
  have hv1_eq : (gapWordSign v1).val = List.replicate (n - 3) 1 ++ [0, b1] := by
    have hdrop := gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) hd21
    rw [hv2_eq, drop_one_append_of_ne_nil (by simp; omega), List.drop_replicate,
      List.append_assoc] at hdrop
    simpa only [show n - 2 - 1 = n - 3 by omega, List.singleton_append] using hdrop
  rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h01
  rcases h01.2 with hd01 | hd10
  · have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) hd01
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)] at hτ
    have hv1_take : (gapWordSign v1).val.take (n - 2) = List.replicate (n - 3) 1 ++ [0] := by
      rw [hv1_eq, show [0, b1] = [0] ++ [b1] by rfl, ← List.append_assoc,
        List.take_left' (by simp; omega)]
    rw [show n - 1 - 1 = n - 2 by omega, hv1_take] at hτ
    have hv0_0 := head_eq_of_wordSeq_isOZero (by omega) (gapWordSign v0).length_val hv0
    obtain ⟨u, vs, hu_eq, hu, p, q, hvs_eq, hp, hq⟩ := hv0
    have hd := List.drop_eq_getElem_cons (by rw [DeBruijnVertex.length_val]; omega :
      0 < (gapWordSign v0).val.length)
    simp only [List.drop_zero] at hd
    rw [hv0_0, hτ] at hd
    exact singleton_replicate_not_odd_even (by decide) he hn hu.2 hp.2.1 hp.2.2 hq hp.ne_nil
      (by simpa only [hu_eq, hvs_eq, List.singleton_append] using hd)
  · let b0 : Fin 2 := (gapWordSign v0).val[n - 2]'(by rw [DeBruijnVertex.length_val]; omega)
    have hv0_eq : (gapWordSign v0).val = List.replicate (n - 4) 1 ++ [0, b1, b0] := by
      have hdrop := gapWordSign_eq_drop_snoc_of_deBruijnAdj (by omega) hd10
      rw [hv1_eq, drop_one_append_of_ne_nil (by simp; omega), List.drop_replicate,
        List.append_assoc] at hdrop
      simpa only [show n - 3 - 1 = n - 4 by omega, List.cons_append,
        List.singleton_append, List.nil_append] using hdrop
    have h0_eq := head_eq_of_wordSeq_isOZero (by omega) (gapWordSign v0).length_val hv0
    have h0_one : (gapWordSign v0).val[0]'(by rw [DeBruijnVertex.length_val]; omega) = 1 := by
      simp [hv0_eq, List.getElem_append_left (by simp; omega : 0 < (List.replicate (n - 4)
        (1 : Fin 2)).length)]
    exact absurd (h0_one.symm.trans h0_eq) (by decide)

/-- For every even `n ≥ 6` and `k ≤ 2 * m * n`, the gap-word simplified de Bruijn graph
$S_m(n, k)$ is word-representable. -/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_even {m n k : ℕ} (he : Even n)
    (hn : 6 ≤ n) (hk : k ≤ 2 * m * n) :
    (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable := by
  by_cases hk0 : k = 0
  · subst hk0
    exact isWordRepresentable_subSimplifiedDeBruijnGraph_zero_k (by omega)
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.le_zero] at hk
    exact hk0 hk
  obtain ⟨cB⟩ := coloring_bool_of_isBipartite
    (isBipartite_incSimplifiedDeBruijnGraph (m := m) (n := n) (k := k) (by omega) hk)
  let cG : (decSimplifiedDeBruijnGraph m n k).Coloring Bool :=
    cB.comp (incDecIso m n k).symm.toHom
  let f := fEvenClassifyHom hm he (by omega : 4 ≤ n) cB cG
  refine SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable.mpr ⟨f.pullbackDigraph
    H₄Digraph, f.isSemiTransitive_pullback_of_rank_three isOrientationOf_H₄Digraph r₄
    H₄Digraph_rank_step ?_⟩
  intro v0 v1 v2 v3 h01 h12 h23 h03
  exfalso
  rcases H₄Digraph_chorded_four_paths h01.2 h12.2 h23.2 h03.2 with
    ⟨hf0, hf1, hf2, hf3⟩ | ⟨hf0, hf1, hf2, hf3⟩ | ⟨hf0, hf1, hf2, hf3⟩ | ⟨hf0, hf1, hf2, hf3⟩
  · have hv0 : IsOZero (gapWordSign v0).val :=
      (isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he v0).mp
        ((fEvenClassify_eq_three_iff hm he (by omega) cB cG v0).mp hf0).1
    have hv1 : WordSeq IsEZero IsAOne (gapWordSign v1).val :=
      (fEvenClassify_eq_zero_iff hm he (by omega) cB cG v1).mp hf1
    have hv2 : IsOZero (gapWordSign v2).val :=
      (isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he v2).mp
        ((fEvenClassify_eq_eight_iff hm he (by omega) cB cG v2).mp hf2).1
    have hv3 : WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign v3).val :=
      (fEvenClassify_eq_five_iff hm he (by omega) cB cG v3).mp hf3
    have hd01 : DeBruijnAdj v0.1 v1.1 := by
      have ha := h01.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_right (not_deBruijnAdj_const_right_of_mem_drop (by omega) (by decide)
        (mem_drop_one_of_eZero_aOne hv1) hv0.2)
    have hd21 : DeBruijnAdj v2.1 v1.1 := by
      have ha := h12.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_const_right_of_mem_drop (by omega) (by decide)
        (mem_drop_one_of_eZero_aOne hv1) hv2.2)
    have hd32 : DeBruijnAdj v3.1 v2.1 := by
      have ha := h23.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_const_left_of_head_zero (by omega) (by decide)
        hv2.2 (head_eq_of_wordSeq_isOOne (by omega) (gapWordSign v3).length_val hv3))
    have hd30 : DeBruijnAdj v3.1 v0.1 := by
      have ha := h03.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_const_left_of_head_zero (by omega) (by decide)
        hv0.2 (head_eq_of_wordSeq_isOOne (by omega) (gapWordSign v3).length_val hv3))
    have heq : v0 = v2 := eq_of_deBruijnAdj_common (by omega) hd01 hd21 hd30 hd32
    rw [heq, hf2] at hf0
    exact absurd hf0 (by decide)
  · have hv0 : IsOZero (gapWordSign v0).val :=
      (isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he v0).mp
        ((fEvenClassify_eq_three_iff hm he (by omega) cB cG v0).mp hf0).1
    have hv1 : WordSeq IsEZero IsAOne (gapWordSign v1).val :=
      (fEvenClassify_eq_zero_iff hm he (by omega) cB cG v1).mp hf1
    have hv2 : WordSeq IsOZero (WordSeq IsOOne IsAZero) (gapWordSign v2).val :=
      (fEvenClassify_eq_seven_iff hm he (by omega) cB cG v2).mp hf2
    have hv3 : WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign v3).val :=
      (fEvenClassify_eq_five_iff hm he (by omega) cB cG v3).mp hf3
    exact even_ge_six_path_3075_absurd he hn hv0 hv1 hv2 hv3 h01.1 h12.1 h23.1
  · have hv0 : WordSeq IsOZero (WordSeq IsEOne IsBZero) (gapWordSign v0).val :=
      (fEvenClassify_eq_four_iff hm he (by omega) cB cG v0).mp hf0
    have hv1 : IsOOne (gapWordSign v1).val :=
      (isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he v1).mp
        ((fEvenClassify_eq_one_iff hm he (by omega) cB cG v1).mp hf1).1
    have hv2 : WordSeq IsEOne IsAZero (gapWordSign v2).val :=
      (fEvenClassify_eq_nine_iff hm he (by omega) cB cG v2).mp hf2
    have hv3 : IsOOne (gapWordSign v3).val :=
      (isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he v3).mp
        ((fEvenClassify_eq_six_iff hm he (by omega) cB cG v3).mp hf3).1
    have hd12 : DeBruijnAdj v1.1 v2.1 := by
      have ha := h12.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_right (not_deBruijnAdj_const_right_of_mem_drop (by omega) (by decide)
        (mem_drop_one_of_eOne_aZero hv2) hv1.2)
    have hd32 : DeBruijnAdj v3.1 v2.1 := by
      have ha := h23.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_const_right_of_mem_drop (by omega) (by decide)
        (mem_drop_one_of_eOne_aZero hv2) hv3.2)
    have hd01 : DeBruijnAdj v0.1 v1.1 := by
      have ha := h01.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_right (not_deBruijnAdj_const_left_of_head_zero (by omega) (by decide)
        hv1.2 (head_eq_of_wordSeq_isOZero (by omega) (gapWordSign v0).length_val hv0))
    have hd03 : DeBruijnAdj v0.1 v3.1 := by
      have ha := h03.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_right (not_deBruijnAdj_const_left_of_head_zero (by omega) (by decide)
        hv3.2 (head_eq_of_wordSeq_isOZero (by omega) (gapWordSign v0).length_val hv0))
    have heq : v1 = v3 := eq_of_deBruijnAdj_common (by omega) hd12 hd32 hd01 hd03
    rw [heq, hf3] at hf1
    exact absurd hf1 (by decide)
  · have hv0 : WordSeq IsOZero (WordSeq IsEOne IsBZero) (gapWordSign v0).val :=
      (fEvenClassify_eq_four_iff hm he (by omega) cB cG v0).mp hf0
    have hv1 : WordSeq IsOOne (WordSeq IsOZero IsAOne) (gapWordSign v1).val :=
      (fEvenClassify_eq_two_iff hm he (by omega) cB cG v1).mp hf1
    have hv2 : WordSeq IsEOne IsAZero (gapWordSign v2).val :=
      (fEvenClassify_eq_nine_iff hm he (by omega) cB cG v2).mp hf2
    have hv3 : IsOOne (gapWordSign v3).val :=
      (isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he v3).mp
        ((fEvenClassify_eq_six_iff hm he (by omega) cB cG v3).mp hf3).1
    exact even_ge_six_path_4296_absurd he hn hv0 hv1 hv2 hv3 h01.1 h12.1 h23.1

end EvenGeSix

/-! ### 3. Word-Representability of $S_m(4, k)$ for $k \le 5m$ -/

section EvenFour

/-- Ten-vertex rank-3 acyclic digraph on `Fin 10` (`0:R₁, 1:B₁, 2:B₃, 3:G₂, 4:G₄, 5:B₄, 6:B₂,
7:G₃, 8:G₁, 9:R₂`) orienting `H₁₀Graph` for word length `n = 4`. -/
def H₆Digraph : Digraph (Fin 10) where
  Adj u v := (u, v) ∈ ([(0, 4), (0, 3), (0, 5), (0, 8), (0, 7), (9, 5), (9, 6), (9, 1),
    (9, 4), (9, 2), (6, 1), (3, 8), (4, 1), (4, 2), (4, 6), (3, 5), (7, 5), (8, 5),
    (7, 2)] : List (Fin 10 × Fin 10))

/-- Definitional unfolding of `H₆Digraph`. -/
lemma H₆Digraph_def :
    H₆Digraph = ⟨fun u v ↦ (u, v) ∈ ([(0, 4), (0, 3), (0, 5), (0, 8), (0, 7), (9, 5),
      (9, 6), (9, 1), (9, 4), (9, 2), (6, 1), (3, 8), (4, 1), (4, 2), (4, 6), (3, 5),
      (7, 5), (8, 5), (7, 2)] : List (Fin 10 × Fin 10))⟩ := rfl

/-- Adjacency characterization of `H₆Digraph`. -/
@[simp, grind =]
lemma H₆Digraph_adj {u v : Fin 10} :
    H₆Digraph.Adj u v ↔ (u, v) ∈ ([(0, 4), (0, 3), (0, 5), (0, 8), (0, 7), (9, 5), (9, 6),
      (9, 1), (9, 4), (9, 2), (6, 1), (3, 8), (4, 1), (4, 2), (4, 6), (3, 5), (7, 5),
      (8, 5), (7, 2)] : List (Fin 10 × Fin 10)) := Iff.rfl

/-- Decidability of adjacency in `H₆Digraph`. -/
instance instDecidableRelH₆DigraphAdj : DecidableRel H₆Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ ([(0, 4), (0, 3), (0, 5), (0, 8), (0, 7),
    (9, 5), (9, 6), (9, 1), (9, 4), (9, 2), (6, 1), (3, 8), (4, 1), (4, 2), (4, 6),
    (3, 5), (7, 5), (8, 5), (7, 2)] : List (Fin 10 × Fin 10))))

/-- Rank function witnessing that `H₆Digraph` is a rank-3 acyclic orientation of `H₁₀Graph`. -/
def r₆ : Fin 10 → ℤ
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 1
  | 5 => 3 | 6 => 2 | 7 => 1 | 8 => 2 | 9 => 0

/-- `H₆Digraph` is a valid orientation of `H₁₀Graph`. -/
theorem isOrientationOf_H₆Digraph : H₆Digraph.IsOrientationOf H₁₀Graph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    fin_cases u <;> fin_cases v <;> decide

private lemma H₆Digraph_rank_step ⦃x y : Fin 10⦄ (h : H₆Digraph.Adj x y) :
    1 ≤ r₆ y - r₆ x ∧ r₆ y - r₆ x ≤ 3 := by
  revert x y h; decide

private lemma H₆Digraph_chorded_four_paths {a b c d : Fin 10}
    (hab : H₆Digraph.Adj a b) (hbc : H₆Digraph.Adj b c) (hcd : H₆Digraph.Adj c d)
    (had : H₆Digraph.Adj a d) :
    (a = 0 ∧ b = 3 ∧ c = 8 ∧ d = 5) ∨ (a = 9 ∧ b = 4 ∧ c = 6 ∧ d = 1) := by
  have h1 := H₆Digraph_rank_step hab; have h2 := H₆Digraph_rank_step hbc
  have h3 := H₆Digraph_rank_step hcd; have h4 := H₆Digraph_rank_step had
  fin_cases a <;> fin_cases d <;> (try exact absurd had (by decide)) <;>
    (try (dsimp [r₆] at h1 h2 h3 h4; omega)) <;>
  · fin_cases b <;> fin_cases c <;>
      first | exact absurd hab (by decide) | exact absurd hbc (by decide) |
        exact absurd hcd (by decide) | simp

/-- Partition cell $A_4 = \{x_0 x_1 x_2 x_3 \in A^4_m(5m,<) \mid x_0 < m \land 4m \le x_3\}$
(isolated vertices in $S^<_m(4, 5m)$). -/
def A₄Set (m : ℕ) : Set (incGapWordSet m 4 (5 * m)) :=
  {u | (u.1.1.val[0]'(by simp)).val < m ∧ 4 * m ≤ (u.1.1.val[3]'(by simp)).val}

/-- Partition cell $B_4 = \{x_0 x_1 x_2 x_3 \in A^4_m(5m,<) \mid m \le x_0 \land 4m \le x_3\}$. -/
def B₄Set (m : ℕ) : Set (incGapWordSet m 4 (5 * m)) :=
  {u | m ≤ (u.1.1.val[0]'(by simp)).val ∧ 4 * m ≤ (u.1.1.val[3]'(by simp)).val}

/-- Partition cell $C_4 = \{x_0 x_1 x_2 x_3 \in A^4_m(5m,<) \mid x_0 < m \land x_3 < 4m\}$. -/
def C₄Set (m : ℕ) : Set (incGapWordSet m 4 (5 * m)) :=
  {u | (u.1.1.val[0]'(by simp)).val < m ∧ (u.1.1.val[3]'(by simp)).val < 4 * m}

/-- Every vertex of $S^<_m(4, 5m)$ lies in `A₄Set m`, `B₄Set m`, or `C₄Set m`. -/
theorem A₄Set_B₄Set_C₄Set_partition (m : ℕ) (u : incGapWordSet m 4 (5 * m)) :
    u ∈ A₄Set m ∨ u ∈ B₄Set m ∨ u ∈ C₄Set m := by
  have hinc := u.2.getElem_add_mul_le (i := 0) (j := 3) (by omega) (by simp)
  simp only [Nat.sub_zero] at hinc
  by_cases h0 : (u.1.1.val[0]'(by simp)).val < m <;>
    by_cases h3 : (u.1.1.val[3]'(by simp)).val < 4 * m
  · exact .inr (.inr ⟨h0, h3⟩)
  · exact .inl ⟨h0, by omega⟩
  · omega
  · exact .inr (.inl ⟨by omega, by omega⟩)

private lemma inc_four_deBruijnAdj_mem {m : ℕ} {a b : incGapWordSet m 4 (5 * m)}
    (hab : DeBruijnAdj a.1.1 b.1.1) :
    (a.1.1.val[3]'(by simp)).val < 4 * m ∧ m ≤ (b.1.1.val[0]'(by simp)).val := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ 4)] at hab
  have ha3 : (a.1.1.val[3]'(by simp)).val = (b.1.1.val[2]'(by simp)).val := by
    have hget := congrArg (fun l : List (Fin (5 * m)) ↦ l[2]?) hab
    simp only [List.getElem?_drop, List.getElem?_take_of_lt (by omega : 2 < 4 - 1),
      List.getElem?_eq_getElem (by simp : 1 + 2 < a.1.1.val.length),
      List.getElem?_eq_getElem (by simp : 2 < b.1.1.val.length), Option.some.injEq] at hget
    exact congrArg Fin.val hget
  have hb0 : (b.1.1.val[0]'(by simp)).val = (a.1.1.val[1]'(by simp)).val := by
    have hget := congrArg (fun l : List (Fin (5 * m)) ↦ l[0]?) hab
    simp only [List.getElem?_drop, List.getElem?_take_of_lt (by omega : 0 < 4 - 1),
      List.getElem?_eq_getElem (by simp : 1 + 0 < a.1.1.val.length),
      List.getElem?_eq_getElem (by simp : 0 < b.1.1.val.length), Option.some.injEq] at hget
    exact (congrArg Fin.val hget).symm
  have ha_inc := a.2.getElem_add_mul_le (i := 0) (j := 1) (by omega) (by simp)
  have hb_inc := b.2.getElem_add_mul_le (i := 2) (j := 3) (by omega) (by simp)
  have hb_lt : (b.1.1.val[3]'(by simp)).val < 5 * m := (b.1.1.val[3]'(by simp)).isLt
  omega

/-- Every vertex in `A₄Set m` is isolated in $S^<_m(4, 5m)$. -/
theorem A₄Set_isolated (m : ℕ) {u : incGapWordSet m 4 (5 * m)} (hu : u ∈ A₄Set m)
    (v : incGapWordSet m 4 (5 * m)) : ¬ (incSimplifiedDeBruijnGraph m 4 (5 * m)).Adj u v := by
  intro hadj
  rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
  rcases hadj.2 with huv | hvu
  · have := (inc_four_deBruijnAdj_mem huv).1; have := hu.2; omega
  · have := (inc_four_deBruijnAdj_mem hvu).2; have := hu.1; omega

/-- Proper 2-coloring of $S^<_m(4, 5m)$ (`false` on `A₄Set m ∪ B₄Set m`, `true` on `C₄Set m`). -/
def fourIncColoring (m : ℕ) : (incSimplifiedDeBruijnGraph m 4 (5 * m)).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun u ↦ decide ((u.1.1.val[3]'(by simp)).val < 4 * m))
    fun {u v} hadj heq ↦ by
      rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
      have hmin_ge : ∀ x : incGapWordSet m 4 (5 * m),
          m ≤ (x.1.1.val[0]'(by simp)).val → 4 * m ≤ (x.1.1.val[3]'(by simp)).val := by
        intro x hx
        have hinc := x.2.getElem_add_mul_le (i := 0) (j := 3) (by omega) (by simp)
        omega
      change decide ((u.1.1.val[3]'(by simp)).val < 4 * m) =
        decide ((v.1.1.val[3]'(by simp)).val < 4 * m) at heq
      rcases hadj.2 with huv | hvu
      · have h1 := inc_four_deBruijnAdj_mem huv
        have h2 := hmin_ge v h1.2
        have h3 : decide ((u.1.1.val[3]'(by simp)).val < 4 * m) = true := decide_eq_true h1.1
        have h4 : decide ((v.1.1.val[3]'(by simp)).val < 4 * m) = false :=
          decide_eq_false (by omega)
        rw [h3, h4] at heq; exact Bool.noConfusion heq
      · have h1 := inc_four_deBruijnAdj_mem hvu
        have h2 := hmin_ge u h1.2
        have h3 : decide ((v.1.1.val[3]'(by simp)).val < 4 * m) = true := decide_eq_true h1.1
        have h4 : decide ((u.1.1.val[3]'(by simp)).val < 4 * m) = false :=
          decide_eq_false (by omega)
        rw [h3, h4] at heq; exact Bool.noConfusion heq

private lemma fourIncColoring_deBruijnAdj_dir {m : ℕ}
    {u v : incGapWordSet m 4 (5 * m)} (hadj : (incSimplifiedDeBruijnGraph m 4 (5 * m)).Adj u v)
    (_ : fourIncColoring m u = true) (hv : fourIncColoring m v = false) :
    DeBruijnAdj u.1.1 v.1.1 := by
  rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
  refine hadj.2.resolve_right fun hvu ↦ ?_
  have h1 := (inc_four_deBruijnAdj_mem hvu).1
  change decide ((v.1.1.val[3]'(by simp)).val < 4 * m) = false at hv
  rw [decide_eq_false_iff_not] at hv
  exact hv h1

private lemma fourDecColoring_deBruijnAdj_dir {m : ℕ}
    {u v : decGapWordSet m 4 (5 * m)} (hadj : (decSimplifiedDeBruijnGraph m 4 (5 * m)).Adj u v)
    (hu : (fourIncColoring m).comp (incDecIso m 4 (5 * m)).symm.toHom u = true)
    (hv : (fourIncColoring m).comp (incDecIso m 4 (5 * m)).symm.toHom v = false) :
    DeBruijnAdj v.1.1 u.1.1 := by
  have hadj' : (incSimplifiedDeBruijnGraph m 4 (5 * m)).Adj
      ((incDecIso m 4 (5 * m)).symm u) ((incDecIso m 4 (5 * m)).symm v) :=
    (incDecIso m 4 (5 * m)).symm.map_rel_iff.mpr hadj
  have hdir := fourIncColoring_deBruijnAdj_dir hadj' hu hv
  rw [incDecIso_symm_apply, incDecIso_symm_apply, deBruijnAdj_reverseVertex_iff] at hdir
  exact hdir

private lemma gapWordSign_four_eZero_aOne {m k : ℕ} {u : GapWordVertex m 4 k}
    (h : WordSeq IsEZero IsAOne (gapWordSign u).val) : (gapWordSign u).val = [0, 0, 1] := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  have hlen : p.length + q.length = 3 := by
    rw [← List.length_append, ← hpq, (gapWordSign u).length_val]
  have hp_pos := hp.1; have hq_pos := List.length_pos_of_ne_nil hq.ne_nil
  have hp_ev := Nat.even_iff.mp hp.2.1
  have hp_len : p.length = 2 := by omega
  have hp_eq : p = [0, 0] := by simpa [hp_len] using List.eq_replicate_iff.mpr ⟨rfl, hp.2.2⟩
  obtain ⟨q', rfl⟩ := isAOne_iff_exists_cons.mp hq
  cases q' with | nil => rw [hpq, hp_eq]; rfl | cons _ _ => simp at hlen; omega

private lemma gapWordSign_four_eOne_aZero {m k : ℕ} {u : GapWordVertex m 4 k}
    (h : WordSeq IsEOne IsAZero (gapWordSign u).val) : (gapWordSign u).val = [1, 1, 0] := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  have hlen : p.length + q.length = 3 := by
    rw [← List.length_append, ← hpq, (gapWordSign u).length_val]
  have hp_pos := hp.1; have hq_pos := List.length_pos_of_ne_nil hq.ne_nil
  have hp_ev := Nat.even_iff.mp hp.2.1
  have hp_len : p.length = 2 := by omega
  have hp_eq : p = [1, 1] := by simpa [hp_len] using List.eq_replicate_iff.mpr ⟨rfl, hp.2.2⟩
  obtain ⟨q', rfl⟩ := isAZero_iff_exists_cons.mp hq
  cases q' with | nil => rw [hpq, hp_eq]; rfl | cons _ _ => simp at hlen; omega

private lemma gapWordSign_four_oOne_eZero_bOne {m k : ℕ} {u : GapWordVertex m 4 k}
    (h : WordSeq IsOOne (WordSeq IsEZero IsBOne) (gapWordSign u).val) :
    (gapWordSign u).val = [1, 0, 0] := by
  obtain ⟨p, qr, hpqr, hp, q, r, hqr, hq, _⟩ := h
  have hlen : p.length + q.length + r.length = 3 := by
    have := (gapWordSign u).length_val
    rw [hpqr, hqr] at this; simpa [Nat.add_assoc] using this
  have hp_pos := hp.length_pos; have hq_pos := hq.1; have hq_ev := Nat.even_iff.mp hq.2.1
  have hp_len : p.length = 1 := by omega
  have hq_len : q.length = 2 := by omega
  have hp_eq : p = [1] := by simpa [hp_len] using List.eq_replicate_iff.mpr ⟨rfl, hp.2⟩
  have hq_eq : q = [0, 0] := by simpa [hq_len] using List.eq_replicate_iff.mpr ⟨rfl, hq.2.2⟩
  have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hpqr, hqr, hp_eq, hq_eq, hr_nil]; rfl

private lemma gapWordSign_four_oZero_eOne_bZero {m k : ℕ} {u : GapWordVertex m 4 k}
    (h : WordSeq IsOZero (WordSeq IsEOne IsBZero) (gapWordSign u).val) :
    (gapWordSign u).val = [0, 1, 1] := by
  obtain ⟨p, qr, hpqr, hp, q, r, hqr, hq, _⟩ := h
  have hlen : p.length + q.length + r.length = 3 := by
    have := (gapWordSign u).length_val
    rw [hpqr, hqr] at this; simpa [Nat.add_assoc] using this
  have hp_pos := hp.length_pos; have hq_pos := hq.1; have hq_ev := Nat.even_iff.mp hq.2.1
  have hp_len : p.length = 1 := by omega
  have hq_len : q.length = 2 := by omega
  have hp_eq : p = [0] := by simpa [hp_len] using List.eq_replicate_iff.mpr ⟨rfl, hp.2⟩
  have hq_eq : q = [1, 1] := by simpa [hq_len] using List.eq_replicate_iff.mpr ⟨rfl, hq.2.2⟩
  have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hpqr, hqr, hp_eq, hq_eq, hr_nil]; rfl

private lemma not_deBruijnAdj_four_of_sign_ne {m k : ℕ} {u v : GapWordVertex m 4 k}
    (hs : (gapWordSign u).val.drop 1 ≠ (gapWordSign v).val.take 2) : ¬ DeBruijnAdj u.1 v.1 := by
  intro huv
  have hτ := deBruijnAdj_gapWordSign_of_deBruijnAdj (by omega) huv
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ 3)] at hτ
  exact hs (by simpa using hτ)

private lemma deBruijn_four_getElem_eq_0_2 {m k : ℕ} {a b c : GapWordVertex m 4 k}
    (hab : DeBruijnAdj a.1 b.1) (hbc : DeBruijnAdj b.1 c.1) :
    a.1.val[2]'(by simp) = c.1.val[0]'(by simp) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ 4)] at hab hbc
  have h1 := congrArg (fun l : List (Fin k) ↦ l[1]?) hab
  have h2 := congrArg (fun l : List (Fin k) ↦ l[0]?) hbc
  simp only [List.getElem?_drop, List.getElem?_take_of_lt (by omega : 1 < 4 - 1),
    List.getElem?_take_of_lt (by omega : 0 < 4 - 1),
    List.getElem?_eq_getElem (by simp : 1 + 1 < a.1.val.length),
    List.getElem?_eq_getElem (by simp : 1 < b.1.val.length),
    List.getElem?_eq_getElem (by simp : 0 < c.1.val.length), Option.some.injEq] at h1 h2
  exact h1.trans h2

private lemma deBruijn_four_take_three_eq {m k : ℕ} {a b c : GapWordVertex m 4 k}
    (hab : DeBruijnAdj a.1 b.1) (hac : DeBruijnAdj a.1 c.1) :
    b.1.val[0]'(by simp) = c.1.val[0]'(by simp) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ 4)] at hab hac
  have h := congrArg (fun l : List (Fin k) ↦ l[0]?) (hab.symm.trans hac)
  simp only [List.getElem?_take_of_lt (by omega : 0 < 4 - 1),
    List.getElem?_eq_getElem (by simp : 0 < b.1.val.length),
    List.getElem?_eq_getElem (by simp : 0 < c.1.val.length), Option.some.injEq] at h
  exact h

private lemma gapWordSign_four_const {m k : ℕ} {a : Fin 2} {u : GapWordVertex m 4 k}
    (h : ∀ x ∈ (gapWordSign u).val, x = a) : (gapWordSign u).val = [a, a, a] := by
  have hlen : (gapWordSign u).val.length = 3 := (gapWordSign u).length_val
  simpa [hlen] using List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-- For every `m` and `k ≤ 5 * m`, the gap-word simplified de Bruijn graph $S_m(4, k)$ is
word-representable. -/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_four {m k : ℕ} (hk : k ≤ 5 * m) :
    (subSimplifiedDeBruijnGraph m 4 k).IsWordRepresentable := by
  by_cases hk0 : k = 0
  · subst hk0; exact isWordRepresentable_subSimplifiedDeBruijnGraph_zero_k (by omega)
  have hm : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    subst this; simp only [Nat.mul_zero, Nat.le_zero] at hk; exact hk0 hk
  refine SimpleGraph.IsWordRepresentable.of_embedding (subSimplifiedDeBruijnGraphEmbLe m 4 hk) ?_
  let cB := fourIncColoring m
  let cG := cB.comp (incDecIso m 4 (5 * m)).symm.toHom
  let he4 : Even 4 := by decide
  let f := fEvenClassifyHom hm he4 (le_refl 4) cB cG
  refine SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable.mpr ⟨f.pullbackDigraph
    H₆Digraph, f.isSemiTransitive_pullback_of_rank_three isOrientationOf_H₆Digraph r₆
    H₆Digraph_rank_step ?_⟩
  intro v0 v1 v2 v3 h01 h12 h23 h03; exfalso
  rcases H₆Digraph_chorded_four_paths h01.2 h12.2 h23.2 h03.2 with
    ⟨hf0, hf1, hf2, hf3⟩ | ⟨hf0, hf1, hf2, hf3⟩
  · have hs0 := gapWordSign_four_eZero_aOne
      ((fEvenClassify_eq_zero_iff hm he4 (le_refl 4) cB cG v0).mp hf0)
    obtain ⟨hdec1, hc1⟩ := (fEvenClassify_eq_three_iff hm he4 (le_refl 4) cB cG v1).mp hf1
    obtain ⟨hdec2, hc2⟩ := (fEvenClassify_eq_eight_iff hm he4 (le_refl 4) cB cG v2).mp hf2
    have hs1 := gapWordSign_four_const ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he4
      v1).mp (mem_decGapWordSet.mp hdec1)).2
    have hs2 := gapWordSign_four_const ((isDecGapWord_iff_isOZero_gapWordSign hm (by omega) he4
      v2).mp (mem_decGapWordSet.mp hdec2)).2
    have hs3 := gapWordSign_four_oOne_eZero_bOne
      ((fEvenClassify_eq_five_iff hm he4 (le_refl 4) cB cG v3).mp hf3)
    have hd10 : DeBruijnAdj v1.1 v0.1 := by
      have ha := h01.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_four_of_sign_ne (by rw [hs0, hs1]; decide))
    have hd21 : DeBruijnAdj v2.1 v1.1 :=
      fourDecColoring_deBruijnAdj_dir (by rw [decSimplifiedDeBruijnGraph_adj]; exact h12.1) hc1 hc2
    have hd32 : DeBruijnAdj v3.1 v2.1 := by
      have ha := h23.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_four_of_sign_ne (by rw [hs2, hs3]; decide))
    have hd30 : DeBruijnAdj v3.1 v0.1 := by
      have ha := h03.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_four_of_sign_ne (by rw [hs0, hs3]; decide))
    have hval1 := congrArg Fin.val (deBruijn_four_take_three_eq hd32 hd30)
    have hval2 := congrArg Fin.val (deBruijn_four_getElem_eq_0_2 hd21 hd10)
    have hdec_gap := (mem_decGapWordSet.mp hdec2).getElem_add_mul_le (i := 0) (j := 2) (by omega)
      (by simp)
    omega
  · have hs0 := gapWordSign_four_eOne_aZero
      ((fEvenClassify_eq_nine_iff hm he4 (le_refl 4) cB cG v0).mp hf0)
    have hs1 := gapWordSign_four_oZero_eOne_bZero
      ((fEvenClassify_eq_four_iff hm he4 (le_refl 4) cB cG v1).mp hf1)
    obtain ⟨hinc2, hc2⟩ := (fEvenClassify_eq_six_iff hm he4 (le_refl 4) cB cG v2).mp hf2
    obtain ⟨hinc3, hc3⟩ := (fEvenClassify_eq_one_iff hm he4 (le_refl 4) cB cG v3).mp hf3
    have hs2 := gapWordSign_four_const ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he4
      v2).mp (mem_incGapWordSet.mp hinc2)).2
    have hs3 := gapWordSign_four_const ((isIncGapWord_iff_isOOne_gapWordSign hm (by omega) he4
      v3).mp (mem_incGapWordSet.mp hinc3)).2
    have hd10 : DeBruijnAdj v1.1 v0.1 := by
      have ha := h01.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_four_of_sign_ne (by rw [hs0, hs1]; decide))
    have hd12 : DeBruijnAdj v1.1 v2.1 := by
      have ha := h12.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_right (not_deBruijnAdj_four_of_sign_ne (by rw [hs1, hs2]; decide))
    have hd23 : DeBruijnAdj v2.1 v3.1 :=
      fourIncColoring_deBruijnAdj_dir (by rw [incSimplifiedDeBruijnGraph_adj]; exact h23.1) hc2 hc3
    have hd30 : DeBruijnAdj v3.1 v0.1 := by
      have ha := h03.1; rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at ha
      exact ha.2.resolve_left (not_deBruijnAdj_four_of_sign_ne (by rw [hs0, hs3]; decide))
    have hval1 := congrArg Fin.val (deBruijn_four_take_three_eq hd12 hd10)
    have hval2 := congrArg Fin.val (deBruijn_four_getElem_eq_0_2 hd23 hd30)
    have hinc_gap := (mem_incGapWordSet.mp hinc2).getElem_add_mul_le (i := 0) (j := 2) (by omega)
      (by simp)
    omega

end EvenFour

end Papers.arxiv_2312_10377
