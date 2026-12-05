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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Cube-with-Diagonals Graphs and Upper Chromatic Bound

This module formalizes the $n$-dimensional hypercube Cayley graph
$\mathrm{Cay}((\mathbb{Z}/2\mathbb{Z})^n, \{e_1, \dots, e_n\})$ (together with its graph
isomorphism to the canonical Boolean hypercube `SimpleGraph.hypercubeGraph n`), the
$n$-dimensional cube-with-diagonals graph
$Q_n^d = \mathrm{Cay}((\mathbb{Z}/2\mathbb{Z})^n, \{e_1, \dots, e_n, w_n\})$, the base-case
isomorphism $Q_2^d \cong K_4$, and the projection homomorphism $Q_n^d \to Q_2^d$ yielding the upper
bound $\chi(Q_n^d) \le 4$ for every positive even integer $n$ in Section 2 of Cervantes and Krebs
(`arXiv:2303.06267v1`, `2023-03-10`).

## Main declarations

* `Papers.arxiv_2303_06267.cubeBasisVec`, `Papers.arxiv_2303_06267.cubeAntipode`,
  `Papers.arxiv_2303_06267.hypercubeGenSet`, `Papers.arxiv_2303_06267.hypercubeCayleyGraph`,
  `Papers.arxiv_2303_06267.zmodTwoPiEquivBoolPi`,
  `Papers.arxiv_2303_06267.hypercubeCayleyIsoHypercube`,
  `Papers.arxiv_2303_06267.cubeWithDiagonalsGenSet`,
  `Papers.arxiv_2303_06267.cubeWithDiagonals`,
  `Papers.arxiv_2303_06267.hypercubeCayleyGraph_le_cubeWithDiagonals`: basis vectors $e_j$,
  antipodal vector $w_n$, the hypercube and cube-with-diagonals Cayley graphs on
  `Fin n → ZMod 2`, and the bridge isomorphism to `SimpleGraph.hypercubeGraph n`.
* `Papers.arxiv_2303_06267.cubeWithDiagonals_two_eq_top`,
  `Papers.arxiv_2303_06267.cubeWithDiagonalsTwoIsoComplete`,
  `Papers.arxiv_2303_06267.chromaticNumber_cubeWithDiagonals_two`,
  `Papers.arxiv_2303_06267.not_colorable_three_cubeWithDiagonals_two`: base case
  $Q_2^d \cong K_4$ and $\chi(Q_2^d) = 4$.
* `Papers.arxiv_2303_06267.sokolovaProjAddHom`,
  `Papers.arxiv_2303_06267.sokolovaProjAddHom_image_cubeWithDiagonalsGenSet`,
  `Papers.arxiv_2303_06267.sokolovaProjGraphHom`,
  `Papers.arxiv_2303_06267.colorable_four_cubeWithDiagonals_of_even`,
  `Papers.arxiv_2303_06267.chromaticNumber_cubeWithDiagonals_le_four_of_even`: the group
  homomorphism $(x_1, \dots, x_n) \mapsto (x_1, x_2 + \cdots + x_n)$, its induced graph
  homomorphism $Q_n^d \to Q_2^d$ for positive even $n$, and $\chi(Q_n^d) \le 4$.

## Source correspondence

* Section 2, definition of $Q_n^d$ (`line 290` of `chromatic-numbers-Cayley-graphs-Payan.tex`):
  `cubeBasisVec`, `cubeAntipode`, `cubeWithDiagonalsGenSet`, `cubeWithDiagonals`.
* Section 2, Theorem 2.2 (Sokolová's theorem) upper bound and base case (`lines 294–296`):
  `cubeWithDiagonalsTwoIsoComplete`, `not_colorable_three_cubeWithDiagonals_two`,
  `sokolovaProjAddHom`, `sokolovaProjAddHom_image_cubeWithDiagonalsGenSet`,
  `sokolovaProjGraphHom`, `colorable_four_cubeWithDiagonals_of_even`,
  `chromaticNumber_cubeWithDiagonals_le_four_of_even`.
-/

public section

namespace Papers.arxiv_2303_06267

open SimpleGraph

/-! ### 1. Hypercube $Q_n$ and Cube-with-Diagonals $Q_n^d$ -/

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod_two_pi_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod_two_add_self (x i)

private lemma zmod_two_pi_add_cancel_left {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod_two_pi_add_self, zero_add]

private lemma zmod_two_pi_add_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod_two_pi_add_self, add_zero]

private lemma zmod_two_pi_eq_add_iff {n : ℕ} {u v g : Fin n → ZMod 2} :
    v = u + g ↔ u + v = g := by
  constructor
  · rintro rfl
    exact zmod_two_pi_add_cancel_left u g
  · rintro rfl
    exact (zmod_two_pi_add_cancel_left u v).symm

private lemma neg_eq_self_zmod_two_pi {n : ℕ} (x : Fin n → ZMod 2) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod_two_pi_add_self x)

/-- The $j$-th standard basis vector $e_j$ in `Fin n → ZMod 2`, having `1` at coordinate `j` and
`0` elsewhere. -/
def cubeBasisVec (n : ℕ) (j : Fin n) : Fin n → ZMod 2 :=
  Pi.single j 1

/-- Definitional unfolding of `cubeBasisVec`. -/
theorem cubeBasisVec_def (n : ℕ) (j : Fin n) : cubeBasisVec n j = Pi.single j 1 := by
  rfl

@[simp, grind =]
theorem cubeBasisVec_apply (n : ℕ) (j i : Fin n) :
    cubeBasisVec n j i = if i = j then 1 else 0 :=
  Pi.single_apply j (1 : ZMod 2) i

@[simp]
theorem cubeBasisVec_ne_zero {n : ℕ} (j : Fin n) : cubeBasisVec n j ≠ 0 := by
  intro h
  have hj := congrFun h j
  simp at hj

/-- The all-ones antipodal vector $w_n$ in `Fin n → ZMod 2`. -/
def cubeAntipode (n : ℕ) : Fin n → ZMod 2 :=
  fun _ ↦ 1

/-- Definitional unfolding of `cubeAntipode`. -/
theorem cubeAntipode_def (n : ℕ) : cubeAntipode n = fun _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem cubeAntipode_apply (n : ℕ) (i : Fin n) : cubeAntipode n i = 1 := by
  rfl

@[simp]
theorem cubeAntipode_add_self (n : ℕ) : cubeAntipode n + cubeAntipode n = 0 :=
  zmod_two_pi_add_self (cubeAntipode n)

@[simp]
theorem add_cubeAntipode_cancel {n : ℕ} (x : Fin n → ZMod 2) :
    x + cubeAntipode n + cubeAntipode n = x :=
  zmod_two_pi_add_cancel_right x (cubeAntipode n)

@[simp]
theorem cubeAntipode_eq_zero_iff {n : ℕ} : cubeAntipode n = 0 ↔ n = 0 := by
  cases n with
  | zero =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  | succ m =>
    refine ⟨fun h ↦ ?_, fun h ↦ (Nat.succ_ne_zero m h).elim⟩
    have h0 := congrFun h 0
    simp at h0

/-- For positive dimension `n`, the antipodal vector `cubeAntipode n` is nonzero. -/
theorem cubeAntipode_ne_zero {n : ℕ} (hn : 0 < n) : cubeAntipode n ≠ 0 := by
  simp [hn.ne']

/-- The standard basis generating set $\{e_1, \dots, e_n\}$ of the hypercube in `Fin n → ZMod 2`. -/
def hypercubeGenSet (n : ℕ) : Set (Fin n → ZMod 2) :=
  Set.range (cubeBasisVec n)

/-- Definitional unfolding of `hypercubeGenSet`. -/
theorem hypercubeGenSet_def (n : ℕ) : hypercubeGenSet n = Set.range (cubeBasisVec n) := by
  rfl

@[simp, grind =]
theorem mem_hypercubeGenSet {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ hypercubeGenSet n ↔ ∃ j : Fin n, cubeBasisVec n j = x := by
  rfl

/-- The $n$-dimensional hypercube graph $Q_n$ realized as the additive Cayley graph on
`Fin n → ZMod 2` generated by the standard basis vectors `hypercubeGenSet n`. -/
def hypercubeCayleyGraph (n : ℕ) : SimpleGraph (Fin n → ZMod 2) :=
  SimpleGraph.addCayley (hypercubeGenSet n)

/-- Definitional unfolding of `hypercubeCayleyGraph`. -/
theorem hypercubeCayleyGraph_def (n : ℕ) :
    hypercubeCayleyGraph n = SimpleGraph.addCayley (hypercubeGenSet n) := by
  rfl

@[simp, grind =]
theorem hypercubeCayleyGraph_adj {n : ℕ} (u v : Fin n → ZMod 2) :
    (hypercubeCayleyGraph n).Adj u v ↔ ∃ j : Fin n, v = u + cubeBasisVec n j := by
  rw [hypercubeCayleyGraph_def, addCayley_adj]
  simp only [neg_eq_self_zmod_two_pi, add_comm v u, or_self, mem_hypercubeGenSet]
  constructor
  · rintro ⟨_, j, hj⟩
    exact ⟨j, zmod_two_pi_eq_add_iff.mpr hj.symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨fun h ↦ cubeBasisVec_ne_zero j ?_, j, (zmod_two_pi_add_cancel_left u _).symm⟩
    have h0 := congrArg (u + ·) h.symm
    simp [zmod_two_pi_add_cancel_left, zmod_two_pi_add_self] at h0

/-- Coordinatewise bijection between `Fin n → ZMod 2` and Boolean bitstrings `Fin n → Bool`,
sending `1` to `true` and `0` to `false`. -/
def zmodTwoPiEquivBoolPi (n : ℕ) : (Fin n → ZMod 2) ≃ (Fin n → Bool) where
  toFun x i := decide (x i = 1)
  invFun b i := if b i then 1 else 0
  left_inv x := by
    ext i
    rcases zmod_two_eq_zero_or_one (x i) with h | h <;> simp [h]
  right_inv b := by
    ext i
    cases h : b i <;> simp [h]

/-- Definitional unfolding of `zmodTwoPiEquivBoolPi`. -/
theorem zmodTwoPiEquivBoolPi_def (n : ℕ) :
    (zmodTwoPiEquivBoolPi n : (Fin n → ZMod 2) → (Fin n → Bool)) =
      fun x i ↦ decide (x i = 1) := by
  rfl

@[simp, grind =]
theorem zmodTwoPiEquivBoolPi_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    zmodTwoPiEquivBoolPi n x i = decide (x i = 1) := by
  rfl

@[simp, grind =]
theorem zmodTwoPiEquivBoolPi_symm_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    (zmodTwoPiEquivBoolPi n).symm b i = if b i then 1 else 0 := by
  rfl

/-- Adding `cubeAntipode n` corresponds under `zmodTwoPiEquivBoolPi n` to coordinatewise Boolean
negation. -/
theorem zmodTwoPiEquivBoolPi_add_cubeAntipode {n : ℕ} (x : Fin n → ZMod 2) :
    zmodTwoPiEquivBoolPi n (x + cubeAntipode n) = fun i ↦ !(zmodTwoPiEquivBoolPi n x i) := by
  ext i
  rcases zmod_two_eq_zero_or_one (x i) with h | h <;> simp [h, zmod_two_add_self]

/-- Graph isomorphism between the Cayley hypercube `hypercubeCayleyGraph n` on `Fin n → ZMod 2`
and the canonical Boolean hypercube `SimpleGraph.hypercubeGraph n` on `Fin n → Bool`. -/
def hypercubeCayleyIsoHypercube (n : ℕ) :
    hypercubeCayleyGraph n ≃g SimpleGraph.hypercubeGraph n where
  toEquiv := zmodTwoPiEquivBoolPi n
  map_rel_iff' {u v} := by
    rw [SimpleGraph.hypercubeGraph_adj, hypercubeCayleyGraph_adj]
    constructor
    · rintro ⟨j, hne, heq⟩
      refine ⟨j, ?_⟩
      ext i
      by_cases hij : i = j
      · subst hij
        simp only [zmodTwoPiEquivBoolPi_apply] at hne
        rcases zmod_two_eq_zero_or_one (u i) with hu | hu <;>
          rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;>
          simp [hu, hv, zmod_two_add_self] at hne ⊢
      · have hi := heq i hij
        simp only [zmodTwoPiEquivBoolPi_apply] at hi
        rcases zmod_two_eq_zero_or_one (u i) with hu | hu <;>
          rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;>
          simp [hu, hv, hij] at hi ⊢
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_, fun i hij ↦ ?_⟩
      · simp only [zmodTwoPiEquivBoolPi_apply, Pi.add_apply, cubeBasisVec_apply, ↓reduceIte]
        rcases zmod_two_eq_zero_or_one (u j) with hu | hu <;> simp [hu, zmod_two_add_self]
      · simp [hij]

/-- Definitional unfolding of `hypercubeCayleyIsoHypercube`. -/
theorem hypercubeCayleyIsoHypercube_def (n : ℕ) :
    (hypercubeCayleyIsoHypercube n).toEquiv = zmodTwoPiEquivBoolPi n := by
  rfl

@[simp, grind =]
theorem hypercubeCayleyIsoHypercube_apply {n : ℕ} (x : Fin n → ZMod 2) :
    hypercubeCayleyIsoHypercube n x = zmodTwoPiEquivBoolPi n x := by
  rfl

@[simp, grind =]
theorem hypercubeCayleyIsoHypercube_symm_apply {n : ℕ} (b : Fin n → Bool) :
    (hypercubeCayleyIsoHypercube n).symm b = (zmodTwoPiEquivBoolPi n).symm b := by
  rfl

/-- The generating set $\{e_1, \dots, e_n, w_n\}$ of the $n$-dimensional cube-with-diagonals graph
in `Fin n → ZMod 2`. -/
def cubeWithDiagonalsGenSet (n : ℕ) : Set (Fin n → ZMod 2) :=
  insert (cubeAntipode n) (hypercubeGenSet n)

/-- Definitional unfolding of `cubeWithDiagonalsGenSet`. -/
theorem cubeWithDiagonalsGenSet_def (n : ℕ) :
    cubeWithDiagonalsGenSet n = insert (cubeAntipode n) (hypercubeGenSet n) := by
  rfl

@[simp, grind =]
theorem mem_cubeWithDiagonalsGenSet {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ cubeWithDiagonalsGenSet n ↔
      x = cubeAntipode n ∨ ∃ j : Fin n, cubeBasisVec n j = x := by
  simp [cubeWithDiagonalsGenSet_def]

/-- The $n$-dimensional cube-with-diagonals graph $Q_n^d$, realized as the additive Cayley graph
on `Fin n → ZMod 2` generated by $\{e_1, \dots, e_n, w_n\}$. -/
def cubeWithDiagonals (n : ℕ) : SimpleGraph (Fin n → ZMod 2) :=
  SimpleGraph.addCayley (cubeWithDiagonalsGenSet n)

/-- Definitional unfolding of `cubeWithDiagonals`. -/
theorem cubeWithDiagonals_def (n : ℕ) :
    cubeWithDiagonals n = SimpleGraph.addCayley (cubeWithDiagonalsGenSet n) := by
  rfl

private lemma cubeWithDiagonals_adj_iff_ne_and_add_mem {n : ℕ} (u v : Fin n → ZMod 2) :
    (cubeWithDiagonals n).Adj u v ↔ u ≠ v ∧ u + v ∈ cubeWithDiagonalsGenSet n := by
  rw [cubeWithDiagonals_def, addCayley_adj]
  simp [neg_eq_self_zmod_two_pi, add_comm v u]

@[simp, grind =]
theorem cubeWithDiagonals_adj {n : ℕ} (u v : Fin n → ZMod 2) :
    (cubeWithDiagonals n).Adj u v ↔
      u ≠ v ∧ (v = u + cubeAntipode n ∨ ∃ j : Fin n, v = u + cubeBasisVec n j) := by
  rw [cubeWithDiagonals_adj_iff_ne_and_add_mem, mem_cubeWithDiagonalsGenSet]
  refine and_congr_right' (or_congr zmod_two_pi_eq_add_iff.symm ?_)
  exact exists_congr fun j ↦ (eq_comm.trans zmod_two_pi_eq_add_iff.symm)

/-- For positive dimension `n`, two vertices in `cubeWithDiagonals n` are adjacent if and only if
they differ by either `cubeAntipode n` or a standard basis vector `cubeBasisVec n j`. -/
theorem cubeWithDiagonals_adj_iff_of_pos {n : ℕ} (hn_pos : 0 < n) (u v : Fin n → ZMod 2) :
    (cubeWithDiagonals n).Adj u v ↔
      v = u + cubeAntipode n ∨ ∃ j : Fin n, v = u + cubeBasisVec n j := by
  rw [cubeWithDiagonals_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with rfl | ⟨j, rfl⟩
  · intro heq
    apply cubeAntipode_ne_zero hn_pos
    have h0 := congrArg (u + ·) heq.symm
    simpa [zmod_two_pi_add_cancel_left, zmod_two_pi_add_self] using h0
  · intro heq
    apply cubeBasisVec_ne_zero j
    have h0 := congrArg (u + ·) heq.symm
    simp [zmod_two_pi_add_cancel_left, zmod_two_pi_add_self] at h0

/-- For positive dimension `n`, adjacency in `cubeWithDiagonals n` holds if and only if the
vertices are adjacent in `hypercubeCayleyGraph n` or form an antipodal pair
`v = u + cubeAntipode n`. -/
theorem cubeWithDiagonals_adj_iff_hypercubeCayley_adj_or {n : ℕ} (hn_pos : 0 < n)
    (u v : Fin n → ZMod 2) :
    (cubeWithDiagonals n).Adj u v ↔
      (hypercubeCayleyGraph n).Adj u v ∨ v = u + cubeAntipode n := by
  rw [cubeWithDiagonals_adj_iff_of_pos hn_pos, hypercubeCayleyGraph_adj, or_comm]

/-- The hypercube graph `hypercubeCayleyGraph n` is a spanning subgraph of
`cubeWithDiagonals n`. -/
theorem hypercubeCayleyGraph_le_cubeWithDiagonals (n : ℕ) :
    hypercubeCayleyGraph n ≤ cubeWithDiagonals n := by
  rw [hypercubeCayleyGraph_def, cubeWithDiagonals_def, cubeWithDiagonalsGenSet_def]
  exact addCayley_mono (Set.subset_insert _ _)

/-! ### 2. Base Case $Q_2^d \cong K_4$ and Upper Bound $\chi(Q_n^d) \le 4$ -/

/-- In dimension `2`, the generating set `cubeWithDiagonalsGenSet 2` consists of all nonzero
vectors in `Fin 2 → ZMod 2`. -/
theorem mem_cubeWithDiagonalsGenSet_two_iff (x : Fin 2 → ZMod 2) :
    x ∈ cubeWithDiagonalsGenSet 2 ↔ x ≠ 0 := by
  rw [mem_cubeWithDiagonalsGenSet]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact cubeAntipode_ne_zero (by decide)
    · exact cubeBasisVec_ne_zero j
  · intro hx
    rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx0 <;>
      rcases zmod_two_eq_zero_or_one (x 1) with hx1 | hx1
    · exfalso
      apply hx
      ext i
      fin_cases i <;> assumption
    · refine Or.inr ⟨1, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · refine Or.inr ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · refine Or.inl ?_
      ext i
      fin_cases i <;> simp [hx0, hx1]

/-- The $2$-dimensional cube-with-diagonals graph `cubeWithDiagonals 2` is the complete graph `⊤`
on `Fin 2 → ZMod 2`. -/
theorem cubeWithDiagonals_two_eq_top : cubeWithDiagonals 2 = ⊤ := by
  have hgen : cubeWithDiagonalsGenSet 2 = ({0}ᶜ : Set (Fin 2 → ZMod 2)) :=
    Set.ext mem_cubeWithDiagonalsGenSet_two_iff
  rw [cubeWithDiagonals_def, hgen, addCayley_compl_singleton_zero]

/-- Graph isomorphism between `cubeWithDiagonals 2` and the complete graph $K_4$ on
`Fin 2 → ZMod 2`. -/
def cubeWithDiagonalsTwoIsoComplete :
    cubeWithDiagonals 2 ≃g completeGraph (Fin 2 → ZMod 2) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp [cubeWithDiagonals_two_eq_top]

/-- Definitional unfolding of `cubeWithDiagonalsTwoIsoComplete`. -/
theorem cubeWithDiagonalsTwoIsoComplete_def :
    cubeWithDiagonalsTwoIsoComplete.toEquiv = Equiv.refl (Fin 2 → ZMod 2) := by
  rfl

@[simp, grind =]
theorem cubeWithDiagonalsTwoIsoComplete_apply (x : Fin 2 → ZMod 2) :
    cubeWithDiagonalsTwoIsoComplete x = x := by
  rfl

@[simp, grind =]
theorem cubeWithDiagonalsTwoIsoComplete_symm_apply (x : Fin 2 → ZMod 2) :
    cubeWithDiagonalsTwoIsoComplete.symm x = x := by
  rfl

/-- The $2$-dimensional cube-with-diagonals graph `cubeWithDiagonals 2` has chromatic number `4`. -/
theorem chromaticNumber_cubeWithDiagonals_two :
    (cubeWithDiagonals 2).chromaticNumber = 4 := by
  rw [cubeWithDiagonals_two_eq_top, chromaticNumber_top]
  simp

/-- The $2$-dimensional cube-with-diagonals graph `cubeWithDiagonals 2` is not properly
$3$-colorable. -/
theorem not_colorable_three_cubeWithDiagonals_two :
    ¬ (cubeWithDiagonals 2).Colorable 3 := by
  intro h
  have hle := h.chromaticNumber_le
  rw [chromaticNumber_cubeWithDiagonals_two] at hle
  norm_cast at hle

/-- The additive group homomorphism $(x_1, \dots, x_n) \mapsto (x_1, x_2 + \cdots + x_n)$ from
`Fin n → ZMod 2` to `Fin 2 → ZMod 2` for `0 < n`. -/
def sokolovaProjAddHom (n : ℕ) (hn : 0 < n) : (Fin n → ZMod 2) →+ (Fin 2 → ZMod 2) where
  toFun x := ![x ⟨0, hn⟩, ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, x j]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [Finset.sum_add_distrib]

/-- Definitional unfolding of the underlying map of `sokolovaProjAddHom`. -/
theorem sokolovaProjAddHom_def (n : ℕ) (hn : 0 < n) :
    ⇑(sokolovaProjAddHom n hn) =
      fun x ↦ ![x ⟨0, hn⟩, ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, x j] := by
  rfl

@[simp, grind =]
theorem sokolovaProjAddHom_apply (n : ℕ) (hn : 0 < n) (x : Fin n → ZMod 2) :
    sokolovaProjAddHom n hn x = ![x ⟨0, hn⟩, ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, x j] := by
  rfl

private lemma sokolovaProjAddHom_cubeAntipode {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    sokolovaProjAddHom n hn_pos (cubeAntipode n) = cubeAntipode 2 := by
  obtain ⟨k, rfl⟩ := hn_even
  have hk : 1 ≤ k := by omega
  ext i
  fin_cases i
  · simp
  · simp only [sokolovaProjAddHom_apply, cubeAntipode_apply, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hcard : (Finset.univ.erase (⟨0, hn_pos⟩ : Fin (k + k))).card = 2 * (k - 1) + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    dsimp
    rw [hcard]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul, zero_add]

/-- When `0 < n` and `Even n`, `sokolovaProjAddHom n hn_pos` sends every generator in
`cubeWithDiagonalsGenSet n` into `cubeWithDiagonalsGenSet 2`. -/
theorem sokolovaProjAddHom_mem_cubeWithDiagonalsGenSet {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) {g : Fin n → ZMod 2} (hg : g ∈ cubeWithDiagonalsGenSet n) :
    sokolovaProjAddHom n hn_pos g ∈ cubeWithDiagonalsGenSet 2 := by
  rw [mem_cubeWithDiagonalsGenSet_two_iff]
  rw [mem_cubeWithDiagonalsGenSet] at hg
  rcases hg with rfl | ⟨j, rfl⟩
  · rw [sokolovaProjAddHom_cubeAntipode hn_pos hn_even]
    exact cubeAntipode_ne_zero (by decide)
  · by_cases hj : j = ⟨0, hn_pos⟩
    · subst hj
      intro hzero
      have h0 := congrFun hzero 0
      simp at h0
    · intro hzero
      have h1 := congrFun hzero 1
      simp [hj] at h1

/-- When `0 < n` and `Even n`, `sokolovaProjAddHom n hn_pos` maps `cubeWithDiagonalsGenSet n`
onto `cubeWithDiagonalsGenSet 2`. -/
theorem sokolovaProjAddHom_image_cubeWithDiagonalsGenSet {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) :
    sokolovaProjAddHom n hn_pos '' cubeWithDiagonalsGenSet n = cubeWithDiagonalsGenSet 2 := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact sokolovaProjAddHom_mem_cubeWithDiagonalsGenSet hn_pos hn_even hg
  · intro hy
    rw [mem_cubeWithDiagonalsGenSet] at hy
    have hn2 : 1 < n := by
      obtain ⟨k, rfl⟩ := hn_even
      omega
    rcases hy with rfl | ⟨j, rfl⟩
    · exact ⟨cubeAntipode n, mem_cubeWithDiagonalsGenSet.mpr (Or.inl rfl),
        sokolovaProjAddHom_cubeAntipode hn_pos hn_even⟩
    · fin_cases j
      · refine ⟨cubeBasisVec n ⟨0, hn_pos⟩,
          mem_cubeWithDiagonalsGenSet.mpr (Or.inr ⟨⟨0, hn_pos⟩, rfl⟩), ?_⟩
        ext i; fin_cases i <;> simp
      · refine ⟨cubeBasisVec n ⟨1, hn2⟩,
          mem_cubeWithDiagonalsGenSet.mpr (Or.inr ⟨⟨1, hn2⟩, rfl⟩), ?_⟩
        have hne : (⟨1, hn2⟩ : Fin n) ≠ ⟨0, hn_pos⟩ := by simp [Fin.ext_iff]
        ext i; fin_cases i <;> simp [hne]

/-- When `0 < n` and `Even n`, `sokolovaProjAddHom n hn_pos` maps `cubeWithDiagonalsGenSet n`
into `cubeWithDiagonalsGenSet 2`. -/
theorem sokolovaProjAddHom_mapsTo_cubeWithDiagonalsGenSet {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) :
    Set.MapsTo (sokolovaProjAddHom n hn_pos)
      (cubeWithDiagonalsGenSet n) (cubeWithDiagonalsGenSet 2) :=
  fun _ hg ↦ sokolovaProjAddHom_mem_cubeWithDiagonalsGenSet hn_pos hn_even hg

/-- When `0 < n` and `Even n`, `sokolovaProjAddHom n hn_pos` never sends a generator of
`cubeWithDiagonals n` to `0`. -/
theorem sokolovaProjAddHom_ne_zero_of_mem_cubeWithDiagonalsGenSet {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) {g : Fin n → ZMod 2} (hg : g ∈ cubeWithDiagonalsGenSet n) :
    sokolovaProjAddHom n hn_pos g ≠ 0 :=
  (mem_cubeWithDiagonalsGenSet_two_iff _).mp
    (sokolovaProjAddHom_mem_cubeWithDiagonalsGenSet hn_pos hn_even hg)

/-- Graph homomorphism from `cubeWithDiagonals n` to `cubeWithDiagonals 2` induced by
`sokolovaProjAddHom n hn_pos` when `0 < n` and `Even n`. -/
def sokolovaProjGraphHom {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    cubeWithDiagonals n →g cubeWithDiagonals 2 where
  toFun := sokolovaProjAddHom n hn_pos
  map_rel' {u v} huv := by
    obtain ⟨_, hmem⟩ := (cubeWithDiagonals_adj_iff_ne_and_add_mem u v).mp huv
    rw [cubeWithDiagonals_adj_iff_ne_and_add_mem]
    refine ⟨?_, ?_⟩
    · intro heq
      apply sokolovaProjAddHom_ne_zero_of_mem_cubeWithDiagonalsGenSet hn_pos hn_even hmem
      rw [map_add, heq, zmod_two_pi_add_self]
    · rw [← map_add]
      exact sokolovaProjAddHom_mem_cubeWithDiagonalsGenSet hn_pos hn_even hmem

/-- Definitional unfolding of the underlying map of `sokolovaProjGraphHom`. -/
theorem sokolovaProjGraphHom_def {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    ⇑(sokolovaProjGraphHom hn_pos hn_even) = sokolovaProjAddHom n hn_pos := by
  rfl

@[simp, grind =]
theorem sokolovaProjGraphHom_apply {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    (x : Fin n → ZMod 2) :
    sokolovaProjGraphHom hn_pos hn_even x = sokolovaProjAddHom n hn_pos x := by
  rfl

/-- For every positive even integer `n`, the graph `cubeWithDiagonals n` is properly
$4$-colorable. -/
theorem colorable_four_cubeWithDiagonals_of_even {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    (cubeWithDiagonals n).Colorable 4 := by
  have hc2 : (cubeWithDiagonals 2).Colorable 4 := by
    simpa using colorable_of_fintype (cubeWithDiagonals 2)
  exact hc2.of_hom (sokolovaProjGraphHom hn_pos hn_even)

/-- For every positive even integer `n`, the chromatic number of `cubeWithDiagonals n` is at most
`4`. -/
theorem chromaticNumber_cubeWithDiagonals_le_four_of_even {n : ℕ} (hn_pos : 0 < n)
    (hn_even : Even n) :
    (cubeWithDiagonals n).chromaticNumber ≤ 4 := by
  simpa using (colorable_four_cubeWithDiagonals_of_even hn_pos hn_even).chromaticNumber_le

end Papers.arxiv_2303_06267
