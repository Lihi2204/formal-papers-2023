module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "An
   alternate proof of Payan's theorem on cubelike graphs", arXiv:2303.06267,
   https://arxiv.org/abs/2303.06267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06267.CubeWithDiagonals

import Mathlib.Tactic.FinCases

/-!
# Sokolová's Chromatic Theorem for Even Cubes-with-Diagonals

This module completes Section 2's proof of Sokolová's theorem that
$\chi(Q_n^d) = 4$ for every positive even integer $n$ in Cervantes and Krebs (`arXiv:2303.06267`,
`2023-03-10`), proves hypothesis-sharpness evaluations at $n = 0$ and odd $n$, and formalizes the
counterexample and sharp repaired equivalences for the antipodal $3$-coloring restatement in
Section 2, Remark 2.3.

## Main declarations

* `Papers.arxiv_2303_06267.sokolovaPairColor`,
  `Papers.arxiv_2303_06267.eq_sokolovaPairColor_iff`,
  `Papers.arxiv_2303_06267.sokolovaPairColor_spec`,
  `Papers.arxiv_2303_06267.sokolovaPairColor_comm`,
  `Papers.arxiv_2303_06267.sokolovaReducedColoring`,
  `Papers.arxiv_2303_06267.colorable_three_cubeWithDiagonals_of_add_two`,
  `Papers.arxiv_2303_06267.not_colorable_three_cubeWithDiagonals_of_even`,
  `Papers.arxiv_2303_06267.chromaticNumber_cubeWithDiagonals_of_even`: Sokolová's inductive
  $3$-coloring reduction from $Q_{n+2}^d$ to $Q_n^d$ and $\chi(Q_n^d) = 4$ for positive even $n$.
* `Papers.arxiv_2303_06267.chromaticNumber_cubeWithDiagonals_zero`,
  `Papers.arxiv_2303_06267.isBipartite_cubeWithDiagonals_of_odd`,
  `Papers.arxiv_2303_06267.chromaticNumber_cubeWithDiagonals_of_odd`: sharpness of both
  hypotheses ($0 < n$ and `Even n`), giving $\chi(Q_0^d) = 1$ and $\chi(Q_n^d) = 2$ for odd $n$.
* `Papers.arxiv_2303_06267.exists_surjective_three_coloring_antipode_ne`,
  `Papers.arxiv_2303_06267.not_forall_unrestricted_three_coloring_exists_antipode_eq`,
  `Papers.arxiv_2303_06267.not_colorable_three_cubeWithDiagonals_iff_hypercubeCayley_antipode_eq`,
  `Papers.arxiv_2303_06267.exists_antipode_color_eq_of_hypercubeCayley_coloring`,
  `Papers.arxiv_2303_06267.exists_antipode_color_eq_of_hypercubeGraph_coloring`,
  `Papers.arxiv_2303_06267.exists_hypercube_adj_or_antipode_color_eq`: counterexample to the
  unrestricted-coloring phrasing in Remark 2.3 and two sharp repaired equivalences (including a
  statement on `SimpleGraph.hypercubeGraph n`).

## Source correspondence

* Section 2, `\label{theorem-Sokolova}` (`lines 292–296` of
  `chromatic-numbers-Cayley-graphs-Payan.tex`): `sokolovaPairColor`, `sokolovaReducedColoring`,
  `not_colorable_three_cubeWithDiagonals_of_even`, `chromaticNumber_cubeWithDiagonals_of_even`.
* Section 2, Remark 2.3 (`lines 298–299`): `exists_surjective_three_coloring_antipode_ne`,
  `not_forall_unrestricted_three_coloring_exists_antipode_eq`,
  `not_colorable_three_cubeWithDiagonals_iff_hypercubeCayley_antipode_eq`,
  `exists_antipode_color_eq_of_hypercubeCayley_coloring`,
  `exists_antipode_color_eq_of_hypercubeGraph_coloring`,
  `exists_hypercube_adj_or_antipode_color_eq`.

## Formalization Notes

* **Section 2, Remark 2.3 (`lines 298–299`)**: the remark states that Sokolová's theorem can be
  restated as asserting that in any "(not necessarily proper) $3$-coloring" of the vertices of an
  even-dimensional hypercube, two antipodal vertices must be assigned the same color. Because
  antipodal pairs $\{v, v + w_n\}$ partition $(\mathbb{Z}/2\mathbb{Z})^n$ into disjoint $2$-element
  subsets for $n > 0$, an unrestricted (and even surjective) $3$-coloring
  $(\mathbb{Z}/2\mathbb{Z})^n \to \mathbb{Z}/3\mathbb{Z}$ can assign distinct colors to every
  antipodal pair for every positive even $n$ (`exists_surjective_three_coloring_antipode_ne`,
  `not_forall_unrestricted_three_coloring_exists_antipode_eq`). Non-$3$-colorability of $Q_n^d$
  ($n > 0$) instead states equivalently that every *proper* $3$-coloring of the hypercube $Q_n$
  has a monochromatic antipodal pair
  (`not_colorable_three_cubeWithDiagonals_iff_hypercubeCayley_antipode_eq`,
  `exists_antipode_color_eq_of_hypercubeCayley_coloring`,
  `exists_antipode_color_eq_of_hypercubeGraph_coloring`), and equivalently that every unrestricted
  $3$-coloring of $(\mathbb{Z}/2\mathbb{Z})^n$ for positive even $n$ admits either a monochromatic
  hypercube edge or a monochromatic antipodal pair (`exists_hypercube_adj_or_antipode_color_eq`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_06267

open SimpleGraph

/-! ### 1. Sokolová's Inductive Lower Bound and Main Chromatic Theorem -/

private lemma zmod_two_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod_two_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod_two_pi_add_self' {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod_two_add_self' (x i)

private lemma zmod_two_pi_add_cancel_left' {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod_two_pi_add_self', zero_add]

private lemma zmod_two_pi_eq_add_iff' {n : ℕ} {u v g : Fin n → ZMod 2} :
    v = u + g ↔ u + v = g := by
  constructor
  · rintro rfl
    exact zmod_two_pi_add_cancel_left' u g
  · rintro rfl
    exact (zmod_two_pi_add_cancel_left' u v).symm

/-- Selects the unique residue `k : ZMod 3` for which `{a, b}` equals either `{k}` or
`{k, k + 1}`. -/
def sokolovaPairColor (a b : ZMod 3) : ZMod 3 :=
  if b = a + 2 then b else a

/-- Definitional unfolding of `sokolovaPairColor`. -/
theorem sokolovaPairColor_def (a b : ZMod 3) :
    sokolovaPairColor a b = if b = a + 2 then b else a := by
  rfl

/-- A residue `k : ZMod 3` equals `sokolovaPairColor a b` if and only if the pair set `{a, b}`
equals either `{k}` or `{k, k + 1}`. -/
theorem eq_sokolovaPairColor_iff (a b k : ZMod 3) :
    k = sokolovaPairColor a b ↔
      ({a, b} : Set (ZMod 3)) = {k} ∨ ({a, b} : Set (ZMod 3)) = {k, k + 1} := by
  simp only [sokolovaPairColor_def, Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a b k
  decide

/-- For any `a b : ZMod 3`, the set `{a, b}` equals either `{sokolovaPairColor a b}` or
`{sokolovaPairColor a b, sokolovaPairColor a b + 1}`. -/
theorem sokolovaPairColor_spec (a b : ZMod 3) :
    ({a, b} : Set (ZMod 3)) = {sokolovaPairColor a b} ∨
      ({a, b} : Set (ZMod 3)) = {sokolovaPairColor a b, sokolovaPairColor a b + 1} :=
  (eq_sokolovaPairColor_iff a b (sokolovaPairColor a b)).mp rfl

/-- `sokolovaPairColor` is symmetric in its two arguments. -/
theorem sokolovaPairColor_comm (a b : ZMod 3) :
    sokolovaPairColor a b = sokolovaPairColor b a := by
  rw [eq_sokolovaPairColor_iff, Set.pair_comm]
  exact sokolovaPairColor_spec a b

private lemma zmod_three_eq_add_two_of_ne {p k : ZMod 3} (h0 : p ≠ k) (h1 : p ≠ k + 1) :
    p = k + 2 := by
  revert p k h0 h1
  decide

private lemma sokolovaPairColor_ne_of_constraints {cA cB cA' cB' : ZMod 3} (cP cP' : ZMod 3)
    (hAA' : cA ≠ cA') (hBB' : cB ≠ cB')
    (hPA : cP ≠ cA) (hPB : cP ≠ cB)
    (hP'A' : cP' ≠ cA') (hP'B' : cP' ≠ cB')
    (hPP' : cP ≠ cP') :
    sokolovaPairColor cA cB ≠ sokolovaPairColor cA' cB' := by
  intro hk
  set k := sokolovaPairColor cA cB with hk_def
  have hspec := sokolovaPairColor_spec cA cB
  rw [← hk_def] at hspec
  have hspec' := sokolovaPairColor_spec cA' cB'
  rw [← hk] at hspec'
  rcases hspec with h1 | h2
  · have hcA : cA = k := by
      have hmem : cA ∈ ({cA, cB} : Set (ZMod 3)) := by simp
      rwa [h1, Set.mem_singleton_iff] at hmem
    have hcB : cB = k := by
      have hmem : cB ∈ ({cA, cB} : Set (ZMod 3)) := by simp
      rwa [h1, Set.mem_singleton_iff] at hmem
    have hk_mem : k ∈ ({cA', cB'} : Set (ZMod 3)) := by
      rcases hspec' with h1' | h2'
      · simp [h1']
      · simp [h2']
    rcases Set.mem_insert_iff.mp hk_mem with hkA' | hkB'
    · exact hAA' (hcA.trans hkA')
    · exact hBB' (hcB.trans (Set.mem_singleton_iff.mp hkB'))
  · rcases hspec' with h1' | h2'
    · have hcA' : cA' = k := by
        have hmem : cA' ∈ ({cA', cB'} : Set (ZMod 3)) := by simp
        rwa [h1', Set.mem_singleton_iff] at hmem
      have hcB' : cB' = k := by
        have hmem : cB' ∈ ({cA', cB'} : Set (ZMod 3)) := by simp
        rwa [h1', Set.mem_singleton_iff] at hmem
      have hk_mem : k ∈ ({cA, cB} : Set (ZMod 3)) := by simp [h2]
      rcases Set.mem_insert_iff.mp hk_mem with hkA | hkB
      · exact hAA' (hkA.symm.trans hcA'.symm)
      · exact hBB' ((Set.mem_singleton_iff.mp hkB).symm.trans hcB'.symm)
    · have hcP_not : cP ∉ ({k, k + 1} : Set (ZMod 3)) := by
        rw [← h2]
        simp [hPA, hPB]
      have hcP'_not : cP' ∉ ({k, k + 1} : Set (ZMod 3)) := by
        rw [← h2']
        simp [hP'A', hP'B']
      have hcP_eq : cP = k + 2 :=
        zmod_three_eq_add_two_of_ne (fun h ↦ hcP_not (by simp [h]))
          (fun h ↦ hcP_not (by simp [h]))
      have hcP'_eq : cP' = k + 2 :=
        zmod_three_eq_add_two_of_ne (fun h ↦ hcP'_not (by simp [h]))
          (fun h ↦ hcP'_not (by simp [h]))
      exact hPP' (hcP_eq.trans hcP'_eq.symm)

private lemma append_add_append {m k : ℕ} (u₁ u₂ : Fin m → ZMod 2) (w₁ w₂ : Fin k → ZMod 2) :
    Fin.append u₁ w₁ + Fin.append u₂ w₂ = Fin.append (u₁ + u₂) (w₁ + w₂) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

private lemma fin_castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

private lemma fin_natAdd_ne_castAdd {m k : ℕ} (j : Fin k) (i : Fin m) :
    Fin.natAdd m j ≠ Fin.castAdd k i :=
  (fin_castAdd_ne_natAdd i j).symm

private lemma adj_cubeWithDiagonals_add_two_of_append_eq {n : ℕ}
    {x y : Fin (n + 2) → ZMod 2}
    (h : x + y = Fin.append (cubeAntipode n) ![1, 1] ∨
      (∃ j : Fin n, x + y = Fin.append (cubeBasisVec n j) ![0, 0]) ∨
      x + y = Fin.append 0 ![1, 0] ∨
      x + y = Fin.append 0 ![0, 1]) :
    (cubeWithDiagonals (n + 2)).Adj x y := by
  rw [cubeWithDiagonals_adj_iff_of_pos (by omega)]
  rcases h with hant | ⟨j, hbas⟩ | he1 | he2
  · refine Or.inl (zmod_two_pi_eq_add_iff'.mpr (hant.trans ?_))
    ext i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i
    · simp
    · fin_cases l <;> simp
  · refine Or.inr ⟨Fin.castAdd 2 j, zmod_two_pi_eq_add_iff'.mpr (hbas.trans ?_)⟩
    ext i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i
    · simp [Fin.castAdd_inj]
    · fin_cases l <;> simp [fin_natAdd_ne_castAdd]
  · refine Or.inr ⟨Fin.natAdd n 0, zmod_two_pi_eq_add_iff'.mpr (he1.trans ?_)⟩
    ext i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i
    · simp [fin_castAdd_ne_natAdd]
    · fin_cases l <;> simp
  · refine Or.inr ⟨Fin.natAdd n 1, zmod_two_pi_eq_add_iff'.mpr (he2.trans ?_)⟩
    ext i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i
    · simp [fin_castAdd_ne_natAdd]
    · fin_cases l <;> simp

private lemma vec_pair_add_eq (a₁ b₁ a₂ b₂ : ZMod 2) :
    (![a₁, b₁] : Fin 2 → ZMod 2) + ![a₂, b₂] = ![a₁ + a₂, b₁ + b₂] := by
  ext i
  fin_cases i <;> rfl

/-- Sokolová's reduced proper $3$-coloring of `cubeWithDiagonals n` obtained from a proper
$3$-coloring `c` of `cubeWithDiagonals (n + 2)` by sending `v` to
`sokolovaPairColor (c (Fin.append v ![0, 0])) (c (Fin.append (v + cubeAntipode n) ![1, 0]))`. -/
def sokolovaReducedColoring {n : ℕ}
    (c : (cubeWithDiagonals (n + 2)).Coloring (ZMod 3)) :
    (cubeWithDiagonals n).Coloring (ZMod 3) :=
  Coloring.mk
    (fun v ↦ sokolovaPairColor
      (c (Fin.append v ![0, 0])) (c (Fin.append (v + cubeAntipode n) ![1, 0])))
    fun {v u} hvu ↦ by
      obtain ⟨_, hcase⟩ := (cubeWithDiagonals_adj v u).mp hvu
      have hPA : c (Fin.append v ![0, 1]) ≠ c (Fin.append v ![0, 0]) :=
        c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <| Or.inr <| Or.inr <| Or.inr <| by
          rw [append_add_append, zmod_two_pi_add_self', vec_pair_add_eq]
          simp
      have hPB : c (Fin.append v ![0, 1]) ≠ c (Fin.append (v + cubeAntipode n) ![1, 0]) :=
        c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <| Or.inl <| by
          rw [append_add_append, zmod_two_pi_add_cancel_left', vec_pair_add_eq]
          simp
      rcases hcase with rfl | ⟨j, rfl⟩
      · rw [add_cubeAntipode_cancel,
          sokolovaPairColor_comm
            (c (Fin.append (v + cubeAntipode n) ![0, 0])) (c (Fin.append v ![1, 0]))]
        refine sokolovaPairColor_ne_of_constraints
          (c (Fin.append v ![0, 1])) (c (Fin.append v ![1, 1])) ?_ ?_ hPA hPB ?_ ?_ ?_
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inr <| Or.inl <| by
              rw [append_add_append, zmod_two_pi_add_self', vec_pair_add_eq]
              simp
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inr <| Or.inl <| by
              rw [append_add_append, zmod_two_pi_add_self', vec_pair_add_eq]
              simp
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inr <| Or.inr <| by
              rw [append_add_append, zmod_two_pi_add_self', vec_pair_add_eq]
              simp [zmod_two_add_self']
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <| Or.inl <| by
            rw [append_add_append, zmod_two_pi_add_cancel_left', vec_pair_add_eq]
            simp
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inr <| Or.inl <| by
              rw [append_add_append, zmod_two_pi_add_self', vec_pair_add_eq]
              simp [zmod_two_add_self']
      · refine sokolovaPairColor_ne_of_constraints
          (c (Fin.append v ![0, 1])) (c (Fin.append (v + cubeBasisVec n j) ![0, 1]))
          ?_ ?_ hPA hPB ?_ ?_ ?_
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inl ⟨j, by
              rw [append_add_append, zmod_two_pi_add_cancel_left', vec_pair_add_eq]
              simp⟩
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inl ⟨j, by
              rw [append_add_append, vec_pair_add_eq]
              have hsum : (v + cubeAntipode n) + (v + cubeBasisVec n j + cubeAntipode n) =
                  cubeBasisVec n j := by
                rw [add_right_comm v (cubeBasisVec n j) (cubeAntipode n),
                  zmod_two_pi_add_cancel_left']
              simp [hsum, zmod_two_add_self']⟩
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inr <| Or.inr <| by
              rw [append_add_append, zmod_two_pi_add_self', vec_pair_add_eq]
              simp
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <| Or.inl <| by
            rw [append_add_append, zmod_two_pi_add_cancel_left', vec_pair_add_eq]
            simp
        · exact c.valid <| adj_cubeWithDiagonals_add_two_of_append_eq <|
            Or.inr <| Or.inl ⟨j, by
              rw [append_add_append, zmod_two_pi_add_cancel_left', vec_pair_add_eq]
              simp [zmod_two_add_self']⟩

/-- Definitional unfolding of the underlying map of `sokolovaReducedColoring`. -/
theorem sokolovaReducedColoring_def {n : ℕ}
    (c : (cubeWithDiagonals (n + 2)).Coloring (ZMod 3)) :
    ⇑(sokolovaReducedColoring c) =
      fun v ↦ sokolovaPairColor
        (c (Fin.append v ![0, 0])) (c (Fin.append (v + cubeAntipode n) ![1, 0])) := by
  rfl

@[simp, grind =]
theorem sokolovaReducedColoring_apply {n : ℕ}
    (c : (cubeWithDiagonals (n + 2)).Coloring (ZMod 3)) (v : Fin n → ZMod 2) :
    sokolovaReducedColoring c v =
      sokolovaPairColor
        (c (Fin.append v ![0, 0])) (c (Fin.append (v + cubeAntipode n) ![1, 0])) := by
  rfl

/-- If `cubeWithDiagonals (n + 2)` is properly $3$-colorable, then `cubeWithDiagonals n` is
properly $3$-colorable. -/
theorem colorable_three_cubeWithDiagonals_of_add_two {n : ℕ}
    (h : (cubeWithDiagonals (n + 2)).Colorable 3) :
    (cubeWithDiagonals n).Colorable 3 := by
  have c : (cubeWithDiagonals (n + 2)).Coloring (ZMod 3) := h.toColoring (by simp)
  simpa using (sokolovaReducedColoring c).colorable

private lemma not_colorable_three_cubeWithDiagonals_two_mul_add_two (m : ℕ) :
    ¬ (cubeWithDiagonals (2 * m + 2)).Colorable 3 := by
  induction m with
  | zero => exact not_colorable_three_cubeWithDiagonals_two
  | succ m ih =>
    intro h
    exact ih (colorable_three_cubeWithDiagonals_of_add_two h)

/-- For every positive even integer `n`, the graph `cubeWithDiagonals n` is not properly
$3$-colorable. -/
theorem not_colorable_three_cubeWithDiagonals_of_even {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) :
    ¬ (cubeWithDiagonals n).Colorable 3 := by
  obtain ⟨k, rfl⟩ := hn_even
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h_eq : m + 1 + (m + 1) = 2 * m + 2 := by omega
  rw [h_eq]
  exact not_colorable_three_cubeWithDiagonals_two_mul_add_two m

/-- Sokolová's theorem: for every positive even integer `n`, the $n$-dimensional
cube-with-diagonals graph `cubeWithDiagonals n` has chromatic number `4`. -/
theorem chromaticNumber_cubeWithDiagonals_of_even {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    (cubeWithDiagonals n).chromaticNumber = 4 := by
  have h : (cubeWithDiagonals n).chromaticNumber = (3 : ℕ) + 1 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨colorable_four_cubeWithDiagonals_of_even hn_pos hn_even,
       not_colorable_three_cubeWithDiagonals_of_even hn_pos hn_even⟩
  exact h

/-! ### 2. Hypothesis-Sharpness Benchmarks (`n = 0` and `Odd n`) -/

/-- At dimension `0`, `cubeWithDiagonals 0` has a single vertex and no edges, so its chromatic
number is `1` (demonstrating that `0 < n` is essential when `Even n` holds). -/
theorem chromaticNumber_cubeWithDiagonals_zero :
    (cubeWithDiagonals 0).chromaticNumber = 1 := by
  rw [chromaticNumber_eq_one_iff]
  refine ⟨eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ huv.ne (Subsingleton.elim u v), ⟨0⟩⟩

/-- For every odd integer `n`, the graph `cubeWithDiagonals n` is bipartite, witnessed by the
coordinate-sum parity map `x ↦ ∑ i, x i`. -/
theorem isBipartite_cubeWithDiagonals_of_odd {n : ℕ} (hn_odd : Odd n) :
    (cubeWithDiagonals n).IsBipartite := by
  have c : (cubeWithDiagonals n).Coloring (ZMod 2) :=
    Coloring.mk (fun x ↦ ∑ i : Fin n, x i) fun {u v} huv hcol ↦ by
      rw [cubeWithDiagonals_adj_iff_of_pos hn_odd.pos] at huv
      rcases huv with rfl | ⟨j, rfl⟩
      · obtain ⟨k, rfl⟩ := hn_odd
        have hsum : ∑ i : Fin (2 * k + 1), (u + cubeAntipode (2 * k + 1)) i =
            (∑ i : Fin (2 * k + 1), u i) + 1 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, cubeAntipode_apply, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          push_cast
          have htwo : (2 : ZMod 2) = 0 := by decide
          rw [htwo, zero_mul, zero_add]
        rw [hsum] at hcol
        simp at hcol
      · have hsum : ∑ i : Fin n, (u + cubeBasisVec n j) i = (∑ i : Fin n, u i) + 1 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            simp [hij]
          · intro hnot
            exact (hnot (Finset.mem_univ j)).elim
        rw [hsum] at hcol
        simp at hcol
  simpa using c.colorable

/-- For every odd integer `n`, the chromatic number of `cubeWithDiagonals n` equals `2`. -/
theorem chromaticNumber_cubeWithDiagonals_of_odd {n : ℕ} (hn_odd : Odd n) :
    (cubeWithDiagonals n).chromaticNumber = 2 := by
  apply le_antisymm
  · simpa using (isBipartite_cubeWithDiagonals_of_odd hn_odd).chromaticNumber_le
  · have hadj : (cubeWithDiagonals n).Adj 0 (cubeAntipode n) := by
      rw [cubeWithDiagonals_adj_iff_of_pos hn_odd.pos]
      exact Or.inl (zero_add _).symm
    exact two_le_chromaticNumber_of_adj hadj

/-! ### 3. Antipodal $3$-Coloring Counterexample and Repaired Equivalences -/

/-- For every positive even integer `n`, there exists a surjective (not necessarily proper)
$3$-coloring `c : (Fin n → ZMod 2) → ZMod 3` such that every vertex receives a color distinct
from its antipode `v + cubeAntipode n`. -/
theorem exists_surjective_three_coloring_antipode_ne {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) :
    ∃ c : (Fin n → ZMod 2) → ZMod 3,
      Function.Surjective c ∧ ∀ v : Fin n → ZMod 2, c v ≠ c (v + cubeAntipode n) := by
  obtain ⟨k, rfl⟩ := hn_even
  have hn1 : 1 < k + k := by omega
  let i₀ : Fin (k + k) := ⟨0, hn_pos⟩
  let i₁ : Fin (k + k) := ⟨1, hn1⟩
  let c : (Fin (k + k) → ZMod 2) → ZMod 3 :=
    fun v ↦ if v i₀ = 0 then 0 else if v i₁ = 1 then 1 else 2
  refine ⟨c, ?_, ?_⟩
  · intro y
    fin_cases y
    · refine ⟨0, ?_⟩
      simp only [c, Pi.zero_apply, ↓reduceIte]
      rfl
    · refine ⟨cubeAntipode (k + k), ?_⟩
      simp only [c, cubeAntipode_apply, one_ne_zero, ↓reduceIte]
      rfl
    · refine ⟨cubeBasisVec (k + k) i₀, ?_⟩
      have hi : i₁ ≠ i₀ := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [i₀, i₁] at hv
      simp only [c, cubeBasisVec_apply, ↓reduceIte, one_ne_zero, hi, zero_ne_one]
      rfl
  · intro v
    rcases zmod_two_eq_zero_or_one' (v i₀) with hv0 | hv0
    · have hw0 : (v + cubeAntipode (k + k)) i₀ = 1 := by simp [hv0]
      rcases zmod_two_eq_zero_or_one' ((v + cubeAntipode (k + k)) i₁) with hw1 | hw1
      · simp only [c, hv0, hw0, hw1, ↓reduceIte, one_ne_zero, zero_ne_one]
        decide
      · simp only [c, hv0, hw0, hw1, ↓reduceIte, one_ne_zero]
        decide
    · have hw0 : (v + cubeAntipode (k + k)) i₀ = 0 := by
        simp [hv0, zmod_two_add_self']
      rcases zmod_two_eq_zero_or_one' (v i₁) with hv1 | hv1
      · simp only [c, hv0, hv1, hw0, ↓reduceIte, one_ne_zero, zero_ne_one]
        decide
      · simp only [c, hv0, hv1, hw0, ↓reduceIte, one_ne_zero]
        decide

/-- For every positive even integer `n`, it is not the case that every unrestricted $3$-coloring
`c : (Fin n → ZMod 2) → ZMod 3` assigns the same color to some antipodal pair
`v` and `v + cubeAntipode n`. -/
theorem not_forall_unrestricted_three_coloring_exists_antipode_eq {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) :
    ¬ ∀ c : (Fin n → ZMod 2) → ZMod 3, ∃ v : Fin n → ZMod 2, c v = c (v + cubeAntipode n) := by
  intro hall
  obtain ⟨c, _, hc⟩ := exists_surjective_three_coloring_antipode_ne hn_pos hn_even
  obtain ⟨v, hv⟩ := hall c
  exact hc v hv

/-- For `0 < n`, `cubeWithDiagonals n` fails to be properly $3$-colorable if and only if every
proper $3$-coloring of the hypercube `hypercubeCayleyGraph n` assigns the same color to at least
one antipodal pair `v` and `v + cubeAntipode n`. -/
theorem not_colorable_three_cubeWithDiagonals_iff_hypercubeCayley_antipode_eq
    {n : ℕ} (hn_pos : 0 < n) :
    ¬ (cubeWithDiagonals n).Colorable 3 ↔
      ∀ c : (hypercubeCayleyGraph n).Coloring (ZMod 3),
        ∃ v : Fin n → ZMod 2, c v = c (v + cubeAntipode n) := by
  constructor
  · intro hnot c
    by_contra! hne
    apply hnot
    let c' : (cubeWithDiagonals n).Coloring (ZMod 3) :=
      Coloring.mk c fun {u v} huv ↦ by
        rw [cubeWithDiagonals_adj_iff_hypercubeCayley_adj_or hn_pos] at huv
        rcases huv with hhyp | rfl
        · exact c.valid hhyp
        · exact hne u
    simpa using c'.colorable
  · intro hall hcol
    have c' : (cubeWithDiagonals n).Coloring (ZMod 3) := hcol.toColoring (by simp)
    let c : (hypercubeCayleyGraph n).Coloring (ZMod 3) :=
      c'.comp (Hom.ofLE (hypercubeCayleyGraph_le_cubeWithDiagonals n))
    obtain ⟨v, hv⟩ := hall c
    have hadj : (cubeWithDiagonals n).Adj v (v + cubeAntipode n) := by
      rw [cubeWithDiagonals_adj_iff_of_pos hn_pos]
      exact Or.inl rfl
    exact c'.valid hadj hv

/-- For every positive even integer `n`, every proper $3$-coloring of `hypercubeCayleyGraph n`
assigns the same color to some antipodal pair `v` and `v + cubeAntipode n`. -/
theorem exists_antipode_color_eq_of_hypercubeCayley_coloring {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) (c : (hypercubeCayleyGraph n).Coloring (ZMod 3)) :
    ∃ v : Fin n → ZMod 2, c v = c (v + cubeAntipode n) :=
  (not_colorable_three_cubeWithDiagonals_iff_hypercubeCayley_antipode_eq hn_pos).mp
    (not_colorable_three_cubeWithDiagonals_of_even hn_pos hn_even) c

/-- For every positive even integer `n`, every proper $3$-coloring of the canonical Boolean
hypercube `SimpleGraph.hypercubeGraph n` assigns the same color to some antipodal pair `v` and
`fun i ↦ !(v i)`. -/
theorem exists_antipode_color_eq_of_hypercubeGraph_coloring {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) (c : (SimpleGraph.hypercubeGraph n).Coloring (ZMod 3)) :
    ∃ v : Fin n → Bool, c v = c (fun i ↦ !(v i)) := by
  let c' : (hypercubeCayleyGraph n).Coloring (ZMod 3) :=
    c.comp (hypercubeCayleyIsoHypercube n).toHom
  obtain ⟨x, hx⟩ := exists_antipode_color_eq_of_hypercubeCayley_coloring hn_pos hn_even c'
  refine ⟨zmodTwoPiEquivBoolPi n x, ?_⟩
  simpa [c', zmodTwoPiEquivBoolPi_add_cubeAntipode] using hx

/-- For every positive even integer `n` and every unrestricted $3$-coloring
`c : (Fin n → ZMod 2) → ZMod 3`, there exist vertices `u` and `v` receiving the same color that
either form a hypercube edge in `hypercubeCayleyGraph n` or form an antipodal pair
`v = u + cubeAntipode n`. -/
theorem exists_hypercube_adj_or_antipode_color_eq {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    (c : (Fin n → ZMod 2) → ZMod 3) :
    ∃ u v : Fin n → ZMod 2,
      ((hypercubeCayleyGraph n).Adj u v ∨ v = u + cubeAntipode n) ∧ c u = c v := by
  by_contra! hne
  apply not_colorable_three_cubeWithDiagonals_of_even hn_pos hn_even
  let c' : (cubeWithDiagonals n).Coloring (ZMod 3) :=
    Coloring.mk c fun {u v} huv ↦
      hne u v ((cubeWithDiagonals_adj_iff_hypercubeCayley_adj_or hn_pos u v).mp huv)
  simpa using c'.colorable

end Papers.arxiv_2303_06267
