module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "Chromatic
   numbers of Cayley graphs of abelian groups: A matrix method", arXiv:2303.06262,
   https://arxiv.org/abs/2303.06262, DOI: https://doi.org/10.1016/j.laa.2023.07.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06262.ChromaticBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.SymmDiff

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Cube-Like Graphs, Sokolová's Theorem, and Payan's Theorem

This module formalizes Section 3 (`\label{section-payans-theorem}`) and the cube-like graph
definition (`main.tex:296`) of Cervantes and Krebs (*Chromatic numbers of Cayley graphs of abelian
groups: A matrix method*, `arXiv:2303.06262`) under standard Lean axioms:

1. **Cube-like graphs and folded cubes** (`main.tex:296, 671, 675`):
   `cubeLikeGraph`, `finsetCubeLikeGraph`, the binary coordinate isomorphism `finsetToBinary`
   inducing `finsetCubeLikeGraph_iso_cubeLikeGraph`, and the `n`-dimensional cube-with-diagonals
   graph `cubeWithDiagonals` ($Q_n^d$).
2. **Sokolová's theorem** (`\label{theorem-Sokolova}`, `main.tex:677-681`):
   exact evaluation `(cubeWithDiagonals 0).properChromaticNumber = ⊤` (`theorem_Sokolova_zero_dim`),
   base isomorphism `Q_2^d ≅ K_4` (`cubeWithDiagonals_two_iso_complete_four`), inductive lower
   bound `¬ (cubeWithDiagonals (2 * (k + 1))).ProperColorable 3`
   (`not_properColorable_three_cubeWithDiagonals_of_even`), homomorphism `Q_{n+2}^d → Q_2^d`
   (`cubeWithDiagonals_hom_two`), and `theorem_Sokolova` proving
   `(cubeWithDiagonals n).properChromaticNumber = 4` for every positive even `n`.
3. **Antipodal-coloring remark** (`main.tex:683`):
   counterexample (`remark_Sokolova_nonproper_counterexample`) showing that an arbitrary
   (non-proper) `3`-coloring of the vertices of a positive-dimensional hypercube need not assign
   equal colors to antipodal vertices, alongside the sharp repair
   (`remark_Sokolova_repaired_proper`) for proper `3`-colorings of even-dimensional hypercubes.
4. **Payan's theorem** (`\label{theorem-Payan}`, `main.tex:669, 688`):
   no cube-like graph has chromatic number `3`, formalized in both the binary-tuple form
   (`theorem_Payan`) and the finite-set symmetric-difference form (`theorem_Payan_finset`).

## Main declarations

- `Papers.arxiv_2303_06262.cubeLikeGraph`,
  `Papers.arxiv_2303_06262.finsetCubeLikeGraph`,
  `Papers.arxiv_2303_06262.finsetToBinary`,
  `Papers.arxiv_2303_06262.finsetCubeLikeGraph_iso_cubeLikeGraph`,
  `Papers.arxiv_2303_06262.cubeWithDiagonals`
- `Papers.arxiv_2303_06262.theorem_Sokolova_zero_dim`,
  `Papers.arxiv_2303_06262.cubeWithDiagonals_two_iso_complete_four`,
  `Papers.arxiv_2303_06262.cubeWithDiagonals_two_properChromaticNumber`,
  `Papers.arxiv_2303_06262.not_properColorable_three_cubeWithDiagonals_of_even`,
  `Papers.arxiv_2303_06262.cubeWithDiagonals_hom_two`,
  `Papers.arxiv_2303_06262.theorem_Sokolova`
- `Papers.arxiv_2303_06262.remark_Sokolova_nonproper_counterexample`,
  `Papers.arxiv_2303_06262.remark_Sokolova_repaired_proper`
- `Papers.arxiv_2303_06262.theorem_Payan`,
  `Papers.arxiv_2303_06262.theorem_Payan_finset`

## Source correspondence

- `main.tex` (arXiv:2303.06262):
  - Line 296: finite-set symmetric-difference definition of cube-like graphs.
  - Lines 665–690 (`\label{section-payans-theorem}`): `cubeLikeGraph`, `cubeWithDiagonals`,
    `\label{theorem-Sokolova}`, Remark at line 683, and `\label{theorem-Payan}`.
-/

public section

namespace Papers.arxiv_2303_06262

open Matrix

section CubeLikeGraphs

private lemma zmod_two_neg_eq : ∀ a : ZMod 2, -a = a := by decide

private lemma zmod_two_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma neg_eq_self_fin_zmod_two {n : ℕ} (x : Fin n → ZMod 2) : -x = x := by
  ext i
  exact zmod_two_neg_eq (x i)

private lemma add_self_eq_zero_fin_zmod_two {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod_two_add_self (x i)

/-- A cube-like graph on `ℤ₂^n`, defined as the additive Cayley digraph
`Digraph.addCayley (Fin n → ZMod 2) S` (`main.tex:671`). -/
def cubeLikeGraph (n : ℕ) (S : Set (Fin n → ZMod 2)) : Digraph (Fin n → ZMod 2) :=
  Digraph.addCayley (Fin n → ZMod 2) S

/-- Definitional unfolding of `cubeLikeGraph`. -/
theorem cubeLikeGraph_def (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    cubeLikeGraph n S = Digraph.addCayley (Fin n → ZMod 2) S := by rfl

/-- Adjacency characterization for `cubeLikeGraph` (using `-x = x` in `ZMod 2`). -/
@[simp] theorem cubeLikeGraph_adj (n : ℕ) (S : Set (Fin n → ZMod 2)) (x y : Fin n → ZMod 2) :
    (cubeLikeGraph n S).Adj x y ↔ x + y ∈ S := by
  rw [cubeLikeGraph_def, Digraph.addCayley_adj, neg_eq_self_fin_zmod_two]

/-- Every `cubeLikeGraph n S` is symmetric because `-s = s` in `Fin n → ZMod 2`. -/
theorem isSymmetric_cubeLikeGraph (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    (cubeLikeGraph n S).IsSymmetric := by
  rw [cubeLikeGraph_def, Digraph.isSymmetric_addCayley_iff_forall]
  intro s hs
  rwa [neg_eq_self_fin_zmod_two]

/-- A cube-like graph on the power set `Finset A` under symmetric difference (`main.tex:296`). -/
def finsetCubeLikeGraph (A : Type*) [DecidableEq A] (S : Set (Finset A)) :
    Digraph (Finset A) where
  Adj x y := symmDiff x y ∈ S

/-- Definitional unfolding of `finsetCubeLikeGraph`. -/
theorem finsetCubeLikeGraph_def (A : Type*) [DecidableEq A] (S : Set (Finset A)) :
    finsetCubeLikeGraph A S = ⟨fun x y ↦ symmDiff x y ∈ S⟩ := by rfl

/-- Adjacency characterization for `finsetCubeLikeGraph`. -/
@[simp] theorem finsetCubeLikeGraph_adj (A : Type*) [DecidableEq A] (S : Set (Finset A))
    (x y : Finset A) : (finsetCubeLikeGraph A S).Adj x y ↔ symmDiff x y ∈ S := by rfl

/-- Explicit equivalence `Finset A ≃ (Fin n → ZMod 2)` induced by `e : A ≃ Fin n`, mapping
symmetric difference to vector addition modulo `2`. -/
noncomputable def finsetToBinary {A : Type*} [DecidableEq A] {n : ℕ} (e : A ≃ Fin n) :
    Finset A ≃ (Fin n → ZMod 2) where
  toFun X j := if e.symm j ∈ X then 1 else 0
  invFun v := (Finset.univ.filter fun j : Fin n ↦ v j = 1).image e.symm
  left_inv X := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases ha : e.symm j ∈ X
      · exact ha
      · simp [ha] at hj
    · intro ha
      refine ⟨e a, ?_, e.symm_apply_apply a⟩
      simp [ha]
  right_inv v := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v j = 1
    · have hex : ∃ x : Fin n, v x = 1 ∧ e.symm x = e.symm j := ⟨j, hv, rfl⟩
      simp [hv]
    · have hnex : ¬ ∃ x : Fin n, v x = 1 ∧ e.symm x = e.symm j := by
        rintro ⟨x, hx, heq⟩
        exact hv (e.symm.injective heq ▸ hx)
      rcases zmod_two_eq_zero_or_one (v j) with h0 | h1
      · simp [h0]
      · exact absurd h1 hv

/-- Coordinate evaluation of `finsetToBinary`. -/
@[simp] theorem finsetToBinary_apply {A : Type*} [DecidableEq A] {n : ℕ} (e : A ≃ Fin n)
    (X : Finset A) (j : Fin n) :
    finsetToBinary e X j = if e.symm j ∈ X then 1 else 0 := by rfl

/-- `finsetToBinary e` transforms symmetric difference into addition in `Fin n → ZMod 2`. -/
theorem finsetToBinary_symmDiff {A : Type*} [DecidableEq A] {n : ℕ} (e : A ≃ Fin n)
    (X Y : Finset A) :
    finsetToBinary e (symmDiff X Y) = finsetToBinary e X + finsetToBinary e Y := by
  ext j
  simp only [finsetToBinary_apply, Pi.add_apply, Finset.mem_symmDiff]
  by_cases hX : e.symm j ∈ X <;> by_cases hY : e.symm j ∈ Y
  · simp [hX, hY, zmod_two_add_self]
  · simp [hX, hY]
  · simp [hX, hY]
  · simp [hX, hY]

/-- Canonical graph isomorphism between `finsetCubeLikeGraph A S` and the corresponding binary
`cubeLikeGraph n (finsetToBinary e '' S)`. -/
noncomputable def finsetCubeLikeGraph_iso_cubeLikeGraph {A : Type*} [DecidableEq A] {n : ℕ}
    (e : A ≃ Fin n) (S : Set (Finset A)) :
    (finsetCubeLikeGraph A S).Iso (cubeLikeGraph n (finsetToBinary e '' S)) where
  toEquiv := finsetToBinary e
  map_rel_iff' {x y} := by
    rw [cubeLikeGraph_adj, finsetCubeLikeGraph_adj, ← finsetToBinary_symmDiff,
      (finsetToBinary e).injective.mem_set_image]

/-- Evaluation of `finsetCubeLikeGraph_iso_cubeLikeGraph`. -/
@[simp] theorem finsetCubeLikeGraph_iso_cubeLikeGraph_apply {A : Type*} [DecidableEq A] {n : ℕ}
    (e : A ≃ Fin n) (S : Set (Finset A)) (X : Finset A) :
    finsetCubeLikeGraph_iso_cubeLikeGraph e S X = finsetToBinary e X := by rfl

/-- The `n`-dimensional cube-with-diagonals graph `Q_n^d` (`main.tex:675`), i.e., the hypercube
`Q_n` together with all antipodal diagonal edges `x ~ x + (1, ..., 1)`. -/
def cubeWithDiagonals (n : ℕ) : Digraph (Fin n → ZMod 2) :=
  cubeLikeGraph n
    (insert (fun _ : Fin n ↦ (1 : ZMod 2)) (Set.range fun j : Fin n ↦ Pi.single j (1 : ZMod 2)))

/-- Definitional unfolding of `cubeWithDiagonals`. -/
theorem cubeWithDiagonals_def (n : ℕ) :
    cubeWithDiagonals n =
      cubeLikeGraph n
        (insert (fun _ : Fin n ↦ (1 : ZMod 2))
          (Set.range fun j : Fin n ↦ Pi.single j (1 : ZMod 2))) := by rfl

/-- Adjacency characterization for `cubeWithDiagonals n`. -/
theorem cubeWithDiagonals_adj (n : ℕ) (x y : Fin n → ZMod 2) :
    (cubeWithDiagonals n).Adj x y ↔
      x + y = (fun _ : Fin n ↦ (1 : ZMod 2)) ∨
        ∃ j : Fin n, x + y = Pi.single j (1 : ZMod 2) := by
  rw [cubeWithDiagonals_def, cubeLikeGraph_adj, Set.mem_insert_iff, Set.mem_range]
  refine or_congr_right (exists_congr fun j ↦ eq_comm)

end CubeLikeGraphs

section SokolovaTheorem

/-- Dimension-`0` boundary of Sokolová's theorem: `Q_0^d` has a self-loop at `0`, hence
`(cubeWithDiagonals 0).properChromaticNumber = ⊤`. -/
theorem theorem_Sokolova_zero_dim : (cubeWithDiagonals 0).properChromaticNumber = ⊤ := by
  refine Digraph.properChromaticNumber_eq_top_of_not_isLoopless fun hloop ↦ hloop 0 ?_
  rw [cubeWithDiagonals_adj]
  exact Or.inl (funext fun i ↦ Fin.elim0 i)

private def twoTupleEquivFinFour : (Fin 2 → ZMod 2) ≃ Fin 4 where
  toFun v := ⟨(v 0).val * 2 + (v 1).val, by
    have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    have h1 : (v 1).val < 2 := ZMod.val_lt (v 1)
    omega⟩
  invFun k := ![((k.val / 2 : ℕ) : ZMod 2), ((k.val % 2 : ℕ) : ZMod 2)]
  left_inv v := by
    rcases zmod_two_eq_zero_or_one (v 0) with h0 | h0 <;>
      rcases zmod_two_eq_zero_or_one (v 1) with h1 | h1
    all_goals
      have hv : v = ![v 0, v 1] := List.ofFn_inj.mp (by simp)
      rw [hv, h0, h1]
      decide
  right_inv k := by
    fin_cases k <;> decide

/-- Base isomorphism `Q_2^d ≅ K_4` (`main.tex:679, 681`). -/
def cubeWithDiagonals_two_iso_complete_four :
    (cubeWithDiagonals 2).Iso (SimpleGraph.completeGraph (Fin 4)).toDigraph where
  toEquiv := twoTupleEquivFinFour
  map_rel_iff' {x y} := by
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, cubeWithDiagonals_adj,
      ne_eq, twoTupleEquivFinFour.injective.eq_iff]
    rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx0 <;>
      rcases zmod_two_eq_zero_or_one (x 1) with hx1 | hx1 <;>
      rcases zmod_two_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases zmod_two_eq_zero_or_one (y 1) with hy1 | hy1
    all_goals
      have hx : x = ![x 0, x 1] := List.ofFn_inj.mp (by simp)
      have hy : y = ![y 0, y 1] := List.ofFn_inj.mp (by simp)
      rw [hx, hy, hx0, hx1, hy0, hy1]
      decide

/-- Evaluation of `cubeWithDiagonals_two_iso_complete_four`. -/
@[simp] theorem cubeWithDiagonals_two_iso_complete_four_apply (x : Fin 2 → ZMod 2) :
    (cubeWithDiagonals_two_iso_complete_four x).val = (x 0).val * 2 + (x 1).val := by rfl

/-- Exact chromatic number in dimension `2`: `(cubeWithDiagonals 2).properChromaticNumber = 4`. -/
theorem cubeWithDiagonals_two_properChromaticNumber :
    (cubeWithDiagonals 2).properChromaticNumber = 4 := by
  rw [Digraph.Iso.properChromaticNumber_eq cubeWithDiagonals_two_iso_complete_four,
    SimpleGraph.toDigraph_properChromaticNumber, SimpleGraph.chromaticNumber_top,
    Fintype.card_fin]
  norm_num

private def pairToColor (a b : ZMod 3) : ZMod 3 :=
  if a = b ∨ b = a + 1 then a else b

private lemma sokolova_case_edge_zmod3 :
    ∀ lv rv lu ru av au : ZMod 3,
      lv ≠ lu → rv ≠ ru → av ≠ au → lv ≠ av → rv ≠ av → lu ≠ au → ru ≠ au →
        pairToColor lv rv ≠ pairToColor lu ru := by
  decide

private lemma sokolova_case_diag_zmod3 :
    ∀ lv rv lu ru a b : ZMod 3,
      lv ≠ a → rv ≠ a → lu ≠ b → ru ≠ b → a ≠ b → lv ≠ ru → lu ≠ rv →
        pairToColor lv rv ≠ pairToColor lu ru := by
  decide

private lemma fin_castAdd_ne_natAdd {n m : ℕ} (j : Fin n) (i : Fin m) :
    Fin.castAdd m j ≠ Fin.natAdd n i := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

private lemma adj_append_of_single_left {n : ℕ} {v u : Fin n → ZMod 2} {j : Fin n}
    (h : v + u = Pi.single j 1) (a : Fin 2 → ZMod 2) :
    (cubeWithDiagonals (n + 2)).Adj (Fin.append v a) (Fin.append u a) := by
  rw [cubeWithDiagonals_adj]
  right
  refine ⟨Fin.castAdd 2 j, ?_⟩
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · have hi := congrFun h i
    simpa [Fin.append_left, Pi.single_apply] using hi
  · simp [Fin.append_right, zmod_two_add_self, (fin_castAdd_ne_natAdd j i).symm]

private lemma adj_append_of_single_right {n : ℕ} (v : Fin n → ZMod 2)
    {a b : Fin 2 → ZMod 2} {j : Fin 2} (h : a + b = Pi.single j 1) :
    (cubeWithDiagonals (n + 2)).Adj (Fin.append v a) (Fin.append v b) := by
  rw [cubeWithDiagonals_adj]
  right
  refine ⟨Fin.natAdd n j, ?_⟩
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp [Fin.append_left, zmod_two_add_self, fin_castAdd_ne_natAdd i j]
  · have hi := congrFun h i
    simpa [Fin.append_right, Pi.single_apply] using hi

private lemma adj_append_antipodal {n : ℕ} (v : Fin n → ZMod 2)
    {a b : Fin 2 → ZMod 2} (h : a + b = fun _ ↦ 1) :
    (cubeWithDiagonals (n + 2)).Adj (Fin.append v a)
      (Fin.append (v + fun _ ↦ 1) b) := by
  rw [cubeWithDiagonals_adj]
  left
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp [Fin.append_left, ← add_assoc, zmod_two_add_self]
  · have hi := congrFun h i
    simpa [Fin.append_right] using hi

private noncomputable def sokolovaStepColoring {n : ℕ}
    (c : (cubeWithDiagonals (n + 2)).ProperColoring (ZMod 3)) :
    (cubeWithDiagonals n).ProperColoring (ZMod 3) :=
  Digraph.ProperColoring.mk
    (fun v ↦
      pairToColor (c (Fin.append v ![0, 0]))
        (c (Fin.append (v + fun _ ↦ 1) ![1, 0])))
    fun {v u} hvu ↦ by
      rw [cubeWithDiagonals_adj] at hvu
      rcases hvu with hdiag | ⟨j, hj⟩
      · have huv_w : u = v + fun _ ↦ 1 := by
          have h := congrArg (v + ·) hdiag
          simpa [← add_assoc, add_self_eq_zero_fin_zmod_two] using h
        have hu_w : u + (fun _ : Fin n ↦ (1 : ZMod 2)) = v := by
          rw [huv_w, add_assoc, add_self_eq_zero_fin_zmod_two, add_zero]
        let lv := c (Fin.append v ![0, 0])
        let rv := c (Fin.append (v + fun _ ↦ 1) ![1, 0])
        let lu := c (Fin.append u ![0, 0])
        let ru := c (Fin.append (u + fun _ ↦ 1) ![1, 0])
        let a := c (Fin.append v ![0, 1])
        let b := c (Fin.append v ![1, 1])
        have h_lv_a : lv ≠ a :=
          c.valid (adj_append_of_single_right v (j := 1) (by decide))
        have h_rv_a : rv ≠ a :=
          (c.valid (adj_append_antipodal v (a := ![0, 1]) (b := ![1, 0]) (by decide))).symm
        have h_lu_b : lu ≠ b := by
          have hadj := adj_append_antipodal v (a := ![1, 1]) (b := ![0, 0]) (by decide)
          rw [← huv_w] at hadj
          exact (c.valid hadj).symm
        have h_ru_b : ru ≠ b := by
          have hadj := adj_append_of_single_right v (a := ![1, 0]) (b := ![1, 1]) (j := 1)
            (by decide)
          rw [show ru = c (Fin.append v ![1, 0]) by simp [ru, hu_w]]
          exact c.valid hadj
        have h_a_b : a ≠ b :=
          c.valid (adj_append_of_single_right v (a := ![0, 1]) (b := ![1, 1]) (j := 0)
            (by decide))
        have h_lv_ru : lv ≠ ru := by
          rw [show ru = c (Fin.append v ![1, 0]) by simp [ru, hu_w]]
          exact c.valid (adj_append_of_single_right v (a := ![0, 0]) (b := ![1, 0]) (j := 0)
            (by decide))
        have h_lu_rv : lu ≠ rv := by
          have hadj := adj_append_of_single_right u (a := ![0, 0]) (b := ![1, 0]) (j := 0)
            (by decide)
          rw [show rv = c (Fin.append u ![1, 0]) by simp [rv, huv_w]]
          exact c.valid hadj
        exact sokolova_case_diag_zmod3 lv rv lu ru a b
          h_lv_a h_rv_a h_lu_b h_ru_b h_a_b h_lv_ru h_lu_rv
      · have hvu_w : (v + fun _ ↦ 1) + (u + fun _ ↦ 1) = Pi.single j 1 := by
          calc
            (v + fun _ ↦ 1) + (u + fun _ ↦ 1) =
                (v + u) + ((fun _ : Fin n ↦ (1 : ZMod 2)) + fun _ ↦ 1) := by abel
            _ = Pi.single j 1 + 0 := by rw [hj, add_self_eq_zero_fin_zmod_two]
            _ = Pi.single j 1 := add_zero _
        let lv := c (Fin.append v ![0, 0])
        let rv := c (Fin.append (v + fun _ ↦ 1) ![1, 0])
        let lu := c (Fin.append u ![0, 0])
        let ru := c (Fin.append (u + fun _ ↦ 1) ![1, 0])
        let av := c (Fin.append v ![0, 1])
        let au := c (Fin.append u ![0, 1])
        have h_lv_lu : lv ≠ lu := c.valid (adj_append_of_single_left hj ![0, 0])
        have h_rv_ru : rv ≠ ru := c.valid (adj_append_of_single_left hvu_w ![1, 0])
        have h_av_au : av ≠ au := c.valid (adj_append_of_single_left hj ![0, 1])
        have h_lv_av : lv ≠ av :=
          c.valid (adj_append_of_single_right v (a := ![0, 0]) (b := ![0, 1]) (j := 1)
            (by decide))
        have h_rv_av : rv ≠ av :=
          (c.valid (adj_append_antipodal v (a := ![0, 1]) (b := ![1, 0]) (by decide))).symm
        have h_lu_au : lu ≠ au :=
          c.valid (adj_append_of_single_right u (a := ![0, 0]) (b := ![0, 1]) (j := 1)
            (by decide))
        have h_ru_au : ru ≠ au :=
          (c.valid (adj_append_antipodal u (a := ![0, 1]) (b := ![1, 0]) (by decide))).symm
        exact sokolova_case_edge_zmod3 lv rv lu ru av au
          h_lv_lu h_rv_ru h_av_au h_lv_av h_rv_av h_lu_au h_ru_au

private lemma not_properColorable_three_step {n : ℕ}
    (h : ¬ (cubeWithDiagonals n).ProperColorable 3) :
    ¬ (cubeWithDiagonals (n + 2)).ProperColorable 3 := by
  intro hc
  obtain ⟨c⟩ := Digraph.properColorable_iff.mp hc
  let e : Fin 3 ≃ ZMod 3 := (ZMod.finEquiv 3).symm.toEquiv
  have c' := sokolovaStepColoring (c.compEmbedding e.toEmbedding)
  exact h (Digraph.properColorable_iff.mpr ⟨c'.compEmbedding e.symm.toEmbedding⟩)

/-- Lower bound of Sokolová's theorem: for every positive even dimension `2 * (k + 1)`,
`Q_{2(k+1)}^d` is not properly `3`-colorable (`main.tex:681`). -/
theorem not_properColorable_three_cubeWithDiagonals_of_even (k : ℕ) :
    ¬ (cubeWithDiagonals (2 * (k + 1))).ProperColorable 3 := by
  induction k with
  | zero =>
    intro h3
    have hle : (cubeWithDiagonals 2).properChromaticNumber ≤ 3 :=
      Digraph.properChromaticNumber_le_iff.mpr h3
    rw [cubeWithDiagonals_two_properChromaticNumber] at hle
    norm_num at hle
  | succ k ih =>
    rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring]
    exact not_properColorable_three_step ih

private def sumTailHom (n : ℕ) : (Fin (n + 2) → ZMod 2) →+ (Fin 2 → ZMod 2) where
  toFun x := ![x 0, ∑ i : Fin (n + 1), x i.succ]
  map_zero' := by
    ext j
    fin_cases j <;> simp
  map_add' x y := by
    ext j
    fin_cases j
    · simp
    · simp [Finset.sum_add_distrib]

/-- Canonical graph homomorphism `Q_{n+2}^d → Q_2^d` sending `(x₀, x₁, ..., x_{n+1})` to
`(x₀, x₁ + ... + x_{n+1})` (`main.tex:679`). -/
def cubeWithDiagonals_hom_two (n : ℕ) :
    (cubeWithDiagonals (n + 2)).Hom (cubeWithDiagonals 2) :=
  Digraph.addCayleyHom (sumTailHom n) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_insert_iff, Set.mem_range] at hx ⊢
    rcases hx with rfl | ⟨j, rfl⟩
    · have hsum : (∑ _ : Fin (n + 1), (1 : ZMod 2)) = 0 ∨
          (∑ _ : Fin (n + 1), (1 : ZMod 2)) = 1 :=
        zmod_two_eq_zero_or_one _
      rcases hsum with h0 | h1
      · right
        refine ⟨0, ?_⟩
        ext k
        fin_cases k <;> simp [sumTailHom, h0]
      · left
        ext k
        fin_cases k <;> simp [sumTailHom, h1]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · right
        refine ⟨0, ?_⟩
        ext k
        fin_cases k
        · simp [sumTailHom]
        · simp [sumTailHom, Fin.succ_ne_zero]
      · right
        refine ⟨1, ?_⟩
        ext k
        fin_cases k
        · simp [sumTailHom, Fin.succ_ne_zero]
        · have hsingle : (∑ i : Fin (n + 1),
              (Pi.single j'.succ (1 : ZMod 2) : Fin (n + 2) → ZMod 2) i.succ) = 1 := by
            rw [Finset.sum_eq_single j']
            · simp
            · intro i _ hij
              simp [hij]
            · intro hm
              exact absurd (Finset.mem_univ j') hm
          simp [sumTailHom, hsingle])

/-- Evaluation of `cubeWithDiagonals_hom_two`. -/
@[simp] theorem cubeWithDiagonals_hom_two_apply (n : ℕ) (x : Fin (n + 2) → ZMod 2) :
    cubeWithDiagonals_hom_two n x = ![x 0, ∑ i : Fin (n + 1), x i.succ] :=
  Digraph.addCayleyHom_apply (sumTailHom n) _ x

/-- **Sokolová's Theorem** (`\label{theorem-Sokolova}`, `main.tex:677`): for every positive even
integer `n`, the cube-with-diagonals graph `Q_n^d` has proper chromatic number `4`. -/
theorem theorem_Sokolova {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) :
    (cubeWithDiagonals n).properChromaticNumber = 4 := by
  obtain ⟨m, rfl⟩ := hn_even
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [show k + 1 + (k + 1) = 2 * (k + 1) by ring]
  have hle : (cubeWithDiagonals (2 * (k + 1))).properChromaticNumber ≤ 4 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    exact (lemma_pullback (cubeWithDiagonals_hom_two (2 * k))).trans
      cubeWithDiagonals_two_properChromaticNumber.le
  rw [show (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 by norm_num, Digraph.properChromaticNumber_eq_add_one_iff]
  refine ⟨?_, not_properColorable_three_cubeWithDiagonals_of_even k⟩
  rwa [← Digraph.properChromaticNumber_le_iff]

end SokolovaTheorem

section RemarkAntipodalColorings

/-- Disproof of the unguarded Remark at `main.tex:683` (`arXiv:2303.06262v2`): for every `n > 0`,
there exists a (non-proper) `3`-coloring of `Fin n → ZMod 2` assigning distinct colors to every pair
of antipodal vertices `x` and `x + (1, ..., 1)`. -/
theorem remark_Sokolova_nonproper_counterexample {n : ℕ} (hn : 0 < n) :
    ∃ c : (Fin n → ZMod 2) → Fin 3,
      ∀ x : Fin n → ZMod 2, c x ≠ c (x + fun _ ↦ 1) := by
  refine ⟨fun x ↦ if x ⟨0, hn⟩ = 0 then 0 else 1, fun x ↦ ?_⟩
  by_cases hx : x ⟨0, hn⟩ = 0
  · have hx1 : (x + fun _ : Fin n ↦ (1 : ZMod 2)) ⟨0, hn⟩ = 1 := by simp [hx]
    simp [hx, hx1]
  · have hx1 : x ⟨0, hn⟩ = 1 := (zmod_two_eq_zero_or_one _).resolve_left hx
    have hx2 : (x + fun _ : Fin n ↦ (1 : ZMod 2)) ⟨0, hn⟩ = 0 := by
      simp [hx1, zmod_two_add_self]
    simp [hx1, hx2]

/-- Sharp repair of the Remark at `main.tex:683`: in any *proper* `3`-coloring of the positive
even-dimensional hypercube `Q_n`, there exists a pair of antipodal vertices receiving the same
color. -/
theorem remark_Sokolova_repaired_proper {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    (c : (cubeLikeGraph n (Set.range fun j : Fin n ↦ Pi.single j (1 : ZMod 2))).ProperColoring
      (Fin 3)) :
    ∃ x : Fin n → ZMod 2, c x = c (x + fun _ ↦ 1) := by
  by_contra h
  push Not at h
  have hcol : (cubeWithDiagonals n).ProperColorable 3 := by
    refine Digraph.properColorable_iff.mpr ⟨Digraph.ProperColoring.mk c fun {x y} hxy ↦ ?_⟩
    rw [cubeWithDiagonals_adj] at hxy
    rcases hxy with hdiag | ⟨j, hj⟩
    · have hy : y = x + fun _ ↦ 1 := by
        have hadd := congrArg (x + ·) hdiag
        simpa [← add_assoc, add_self_eq_zero_fin_zmod_two] using hadd
      rw [hy]
      exact h x
    · refine c.valid ?_
      rw [cubeLikeGraph_adj, Set.mem_range]
      exact ⟨j, hj.symm⟩
  have h4 := theorem_Sokolova hn_pos hn_even
  rw [show (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 by norm_num,
    Digraph.properChromaticNumber_eq_add_one_iff] at h4
  exact h4.2 hcol

end RemarkAntipodalColorings

section PayanTheorem

private def payanWitnessMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1 + 1)) ℤ :=
  Matrix.of fun k j ↦ Fin.cases (1 : ℤ) (fun j' ↦ if k = j' then 2 else 0) j

private lemma payanWitnessMatrix_col_zero (d : ℕ) :
    heubergerCol (payanWitnessMatrix d) 0 = fun _ ↦ 1 := by
  ext k
  simp [payanWitnessMatrix]

private lemma payanWitnessMatrix_col_succ (d : ℕ) (j' : Fin (d + 1)) :
    heubergerCol (payanWitnessMatrix d) j'.succ = (2 : ℤ) • Pi.single j' (1 : ℤ) := by
  ext k
  by_cases hk : k = j' <;> simp [payanWitnessMatrix, hk]

private def payanGenerators (d : ℕ) : Fin (d + 1) → (Fin d → ZMod 2) :=
  Fin.snoc (fun i : Fin d ↦ Pi.single i (1 : ZMod 2)) (fun _ : Fin d ↦ (1 : ZMod 2))

private lemma symmGenSet_payanGenerators (d : ℕ) :
    symmGenSet (payanGenerators d) =
      insert (fun _ : Fin d ↦ (1 : ZMod 2))
        (Set.range fun j : Fin d ↦ Pi.single j (1 : ZMod 2)) := by
  ext x
  simp only [mem_symmGenSet_iff, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨k, hk | hk⟩
    · cases k using Fin.lastCases with
      | last => left; simpa [payanGenerators] using hk
      | cast i => right; refine ⟨i, ?_⟩; simpa [payanGenerators] using hk.symm
    · rw [neg_eq_self_fin_zmod_two] at hk
      cases k using Fin.lastCases with
      | last => left; simpa [payanGenerators] using hk
      | cast i => right; refine ⟨i, ?_⟩; simpa [payanGenerators] using hk.symm
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last d, Or.inl (by simp [payanGenerators])⟩
    · exact ⟨j.castSucc, Or.inl (by simp [payanGenerators])⟩

private lemma closure_symmGenSet_payanGenerators (d : ℕ) :
    AddSubgroup.closure (symmGenSet (payanGenerators d)) = ⊤ := by
  rw [AddSubgroup.eq_top_iff', symmGenSet_payanGenerators]
  intro u
  have hu : u = ∑ j : Fin d, (u j).val • Pi.single j (1 : ZMod 2) := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hm
      exact absurd (Finset.mem_univ i) hm
  rw [hu]
  refine AddSubgroup.sum_mem _ fun j _ ↦ AddSubgroup.nsmul_mem _ ?_ _
  exact AddSubgroup.subset_closure (Or.inr ⟨j, rfl⟩)

private lemma stdBasisToGroup_payanGenerators_apply (d : ℕ) (v : Fin (d + 1) → ℤ) (r : Fin d) :
    stdBasisToGroup (payanGenerators d) v r =
      (v r.castSucc : ZMod 2) + (v (Fin.last d) : ZMod 2) := by
  rw [stdBasisToGroup_apply, Fin.sum_univ_castSucc]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, payanGenerators, Fin.snoc_castSucc,
    Fin.snoc_last, zsmul_one]
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir
    simp [hir.symm]
  · intro hm
    exact absurd (Finset.mem_univ r) hm

private lemma heubergerSubgroup_payanWitnessMatrix_eq_ker (d : ℕ) :
    heubergerSubgroup (payanWitnessMatrix d) = (stdBasisToGroup (payanGenerators d)).ker := by
  refine le_antisymm ?_ ?_
  · rw [heubergerSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · ext r
      rw [payanWitnessMatrix_col_zero, stdBasisToGroup_payanGenerators_apply]
      simp [zmod_two_add_self]
    · ext r
      rw [payanWitnessMatrix_col_succ, stdBasisToGroup_payanGenerators_apply]
      have h2 : ∀ a : ℤ, ((2 * a : ℤ) : ZMod 2) = 0 := fun a ↦ by
        push_cast
        have hz : (2 : ZMod 2) = 0 := by decide
        rw [hz, zero_mul]
      simp [Pi.smul_apply, h2]
  · intro v hv
    rw [AddMonoidHom.mem_ker] at hv
    have hpar : ∀ r : Fin d, (v r.castSucc : ZMod 2) = (v (Fin.last d) : ZMod 2) := by
      intro r
      have hr := congrFun hv r
      rw [stdBasisToGroup_payanGenerators_apply, Pi.zero_apply] at hr
      calc
        (v r.castSucc : ZMod 2) = (v r.castSucc : ZMod 2) +
            ((v (Fin.last d) : ZMod 2) + (v (Fin.last d) : ZMod 2)) := by
          rw [zmod_two_add_self, add_zero]
        _ = ((v r.castSucc : ZMod 2) + (v (Fin.last d) : ZMod 2)) +
            (v (Fin.last d) : ZMod 2) := by ring
        _ = (v (Fin.last d) : ZMod 2) := by rw [hr, zero_add]
    rcases zmod_two_eq_zero_or_one (v (Fin.last d) : ZMod 2) with h0 | h1
    · have hk_even : ∀ k : Fin (d + 1), ∃ q : ℤ, v k = 2 * q := by
        intro k
        have hzk : (v k : ZMod 2) = 0 := by
          refine Fin.lastCases h0 (fun r ↦ ?_) k
          rw [hpar r, h0]
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (v k) 2).mp hzk with ⟨q, hq⟩
        exact ⟨q, by simpa using hq⟩
      have hv_sum : v = ∑ k : Fin (d + 1),
          (v k / 2) • heubergerCol (payanWitnessMatrix d) k.succ := by
        ext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · rw [Pi.smul_apply, smul_eq_mul, payanWitnessMatrix_col_succ]
          obtain ⟨q, hq⟩ := hk_even i
          simp [hq]
          ring
        · intro k _ hki
          rw [Pi.smul_apply, smul_eq_mul, payanWitnessMatrix_col_succ]
          simp [hki.symm]
        · intro hm
          exact absurd (Finset.mem_univ i) hm
      rw [hv_sum]
      exact AddSubgroup.sum_mem _ fun k _ ↦
        AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup _ _) _
    · have hk_odd : ∀ k : Fin (d + 1), ∃ q : ℤ, v k - 1 = 2 * q := by
        intro k
        have hzk : ((v k - 1 : ℤ) : ZMod 2) = 0 := by
          have hvk : (v k : ZMod 2) = 1 := by
            refine Fin.lastCases h1 (fun r ↦ ?_) k
            rw [hpar r, h1]
          push_cast
          simp [hvk]
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (v k - 1) 2).mp hzk with ⟨q, hq⟩
        exact ⟨q, by simpa using hq⟩
      have hv_sum : v = heubergerCol (payanWitnessMatrix d) 0 +
          ∑ k : Fin (d + 1), ((v k - 1) / 2) • heubergerCol (payanWitnessMatrix d) k.succ := by
        ext i
        rw [Pi.add_apply, payanWitnessMatrix_col_zero, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [Pi.smul_apply, smul_eq_mul, payanWitnessMatrix_col_succ]
          obtain ⟨q, hq⟩ := hk_odd i
          simp [hq]
          omega
        · intro k _ hki
          rw [Pi.smul_apply, smul_eq_mul, payanWitnessMatrix_col_succ]
          simp [hki.symm]
        · intro hm
          exact absurd (Finset.mem_univ i) hm
      rw [hv_sum]
      refine AddSubgroup.add_mem _ (heubergerCol_mem_heubergerSubgroup _ 0) ?_
      exact AddSubgroup.sum_mem _ fun k _ ↦
        AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup _ _) _

private noncomputable def payanWitness_iso_cubeWithDiagonals (d : ℕ) :
    (heubergerGraph (payanWitnessMatrix d)).Iso (cubeWithDiagonals d) :=
  (heubergerIsoAddCayley (payanGenerators d) (payanWitnessMatrix d)
    (closure_symmGenSet_payanGenerators d) (heubergerSubgroup_payanWitnessMatrix_eq_ker d)).trans
    (Digraph.addCayleyEquivIso (AddEquiv.refl (Fin d → ZMod 2)) (by
      simpa [cubeWithDiagonals_def, cubeLikeGraph_def] using symmGenSet_payanGenerators d))

/-- **Payan's Theorem** (`\label{theorem-Payan}`, `main.tex:669, 688`): no cube-like graph on
`ℤ₂^n` has proper chromatic number `3`. -/
theorem theorem_Payan (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    (cubeLikeGraph n S).properChromaticNumber ≠ 3 := by
  intro hchi
  let H : AddSubgroup (Fin n → ZMod 2) := AddSubgroup.closure S
  let S₀ : Set H := Subtype.val ⁻¹' S
  have hcomp : (Digraph.addCayley H S₀).properChromaticNumber = 3 := by
    rw [← addCayley_properChromaticNumber_eq_component (Fin n → ZMod 2) S]
    exact hchi
  have hS₀fin : S₀.Finite := Set.toFinite S₀
  have hS₀symm : ∀ s ∈ S₀, -s ∈ S₀ := fun s hs ↦ by
    change -(s.1) ∈ S
    rwa [neg_eq_self_fin_zmod_two]
  have hS₀gen : AddSubgroup.closure S₀ = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    rintro ⟨x, hx⟩
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact AddSubgroup.subset_closure hy
    | zero => exact zero_mem _
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | neg a _ ha => exact neg_mem ha
  obtain ⟨m, g, hg⟩ := exists_symmGenSet_eq_of_finite_symm hS₀fin hS₀symm
  have hgen : AddSubgroup.closure (symmGenSet g) = ⊤ := by rwa [hg]
  have hcayley : (Digraph.addCayley H (symmGenSet g)).properChromaticNumber = 3 := by rwa [hg]
  cases m with
  | zero =>
    let M₀ : Matrix (Fin 0) (Fin 0) ℤ := 0
    have hker : heubergerSubgroup M₀ = (stdBasisToGroup g).ker := by
      ext v
      rw [Subsingleton.elim v 0]
      exact iff_of_true (zero_mem _) (zero_mem _)
    let φ := heubergerIsoAddCayley g M₀ hgen hker
    have h1 := lemma_bipartite_zero_dim M₀
    rw [Digraph.Iso.properChromaticNumber_eq φ, hcayley] at h1
    norm_num at h1
  | succ m' =>
    obtain ⟨r₀, M₀, hker₀⟩ := exists_heubergerSubgroup_eq (stdBasisToGroup g).ker
    let A' : Matrix (Fin (m' + 1)) (Fin r₀) ℤ := Matrix.of fun i j ↦ M₀ i j % 2
    let M' : Matrix (Fin (m' + 1)) (Fin (r₀ + (m' + 1))) ℤ :=
      Matrix.of fun i j ↦ Fin.addCases (fun j₀ ↦ A' i j₀) (fun k ↦ if i = k then 2 else 0) j
    have htwo_H : ∀ x : H, (2 : ℤ) • x = 0 := fun x ↦
      Subtype.ext (by simp [two_zsmul, add_self_eq_zero_fin_zmod_two])
    have hker' : heubergerSubgroup M' = (stdBasisToGroup g).ker := by
      refine le_antisymm ?_ ?_
      · rw [heubergerSubgroup_def, AddSubgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        refine Fin.addCases (fun j₀ ↦ ?_) (fun k ↦ ?_) j
        · have hdiff : stdBasisToGroup g (heubergerCol M' (Fin.castAdd (m' + 1) j₀)) =
              stdBasisToGroup g (heubergerCol M₀ j₀) := by
            simp only [stdBasisToGroup_apply, heubergerCol_apply, M', Matrix.of_apply,
              Fin.addCases_left, A']
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hdiv : M₀ i j₀ = (M₀ i j₀ / 2) * 2 + M₀ i j₀ % 2 := by omega
            conv_rhs => rw [hdiv, add_zsmul, mul_zsmul, htwo_H, smul_zero, zero_add]
          rw [hdiff]
          have hmem : heubergerCol M₀ j₀ ∈ (stdBasisToGroup g).ker := by
            rw [← hker₀]
            exact heubergerCol_mem_heubergerSubgroup M₀ j₀
          exact hmem
        · simp only [stdBasisToGroup_apply, heubergerCol_apply, M', Matrix.of_apply,
            Fin.addCases_right]
          rw [Finset.sum_eq_single k]
          · simp [htwo_H]
          · intro i _ hik
            simp [hik]
          · intro hm
            exact absurd (Finset.mem_univ k) hm
      · rw [← hker₀, heubergerSubgroup_def, AddSubgroup.closure_le]
        rintro _ ⟨j₀, rfl⟩
        have hcol_eq : heubergerCol M₀ j₀ =
            heubergerCol M' (Fin.castAdd (m' + 1) j₀) +
              ∑ k : Fin (m' + 1), (M₀ k j₀ / 2) • heubergerCol M' (Fin.natAdd r₀ k) := by
          ext i
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            heubergerCol_apply, M', Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, A']
          rw [Finset.sum_eq_single i]
          · simp; omega
          · intro k _ hki
            simp [hki.symm]
          · intro hm
            exact absurd (Finset.mem_univ i) hm
        rw [SetLike.mem_coe, hcol_eq]
        exact AddSubgroup.add_mem _ (heubergerCol_mem_heubergerSubgroup M' _)
          (AddSubgroup.sum_mem _ fun k _ ↦
            AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup M' _) _)
    let φ := heubergerIsoAddCayley g M' hgen hker'
    have hM'3 : (heubergerGraph M').properChromaticNumber = 3 := by
      rw [Digraph.Iso.properChromaticNumber_eq φ, hcayley]
    have hnot2 : (heubergerGraph M').properChromaticNumber ≠ 2 := by
      rw [hM'3]
      norm_num
    have hnot_even : ¬ ∀ j : Fin (r₀ + (m' + 1)), Even (∑ i : Fin (m' + 1), M' i j) := by
      intro heven
      exact hnot2 ((lemma_bipartite M').mpr heven)
    have hex_not_even : ∃ j : Fin (r₀ + (m' + 1)), ¬ Even (∑ i : Fin (m' + 1), M' i j) := by
      by_contra h
      exact hnot_even fun j ↦ Classical.byContradiction fun hne ↦ h ⟨j, hne⟩
    obtain ⟨j, hj_odd⟩ := hex_not_even
    have hj_left : ∃ j₀ : Fin r₀, j = Fin.castAdd (m' + 1) j₀ := by
      cases hjs : finSumFinEquiv.symm j with
      | inl j₀ =>
        refine ⟨j₀, ?_⟩
        have := congrArg finSumFinEquiv hjs
        simpa [finSumFinEquiv_apply_left] using this
      | inr k =>
        have hjk : j = Fin.natAdd r₀ k := by
          have := congrArg finSumFinEquiv hjs
          simpa [finSumFinEquiv_apply_right] using this
        exfalso
        apply hj_odd
        rw [hjk]
        have hsum2 : (∑ i : Fin (m' + 1), M' i (Fin.natAdd r₀ k)) = 2 := by
          simp only [M', Matrix.of_apply, Fin.addCases_right]
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            simp [hik]
          · intro hm
            exact absurd (Finset.mem_univ k) hm
        rw [hsum2]
        exact ⟨1, rfl⟩
    obtain ⟨j₀, rfl⟩ := hj_left
    let y : Fin (m' + 1) → ℤ := heubergerCol M' (Fin.castAdd (m' + 1) j₀)
    have hy_entry : ∀ i : Fin (m' + 1), y i = M₀ i j₀ % 2 := fun i ↦ by
      simp [y, M', A']
    have hy01 : ∀ i : Fin (m' + 1), y i = 0 ∨ y i = 1 := fun i ↦ by
      rw [hy_entry i]
      exact Int.emod_two_eq_zero_or_one (M₀ i j₀)
    let I : Finset (Fin (m' + 1)) := Finset.univ.filter fun i ↦ y i = 1
    let z : ℕ := I.card
    have hsum_z : ∑ i : Fin (m' + 1), y i = (z : ℤ) := by
      have hy_ite : ∀ i : Fin (m' + 1), y i = if y i = 1 then (1 : ℤ) else 0 := fun i ↦ by
        rcases hy01 i with h | h <;> simp [h]
      calc
        ∑ i : Fin (m' + 1), y i = ∑ i : Fin (m' + 1), (if y i = 1 then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hy_ite i
        _ = (z : ℤ) := by simp [I, z]
    have hsum_col : (∑ i : Fin (m' + 1), M' i (Fin.castAdd (m' + 1) j₀)) = ∑ i, y i :=
      Finset.sum_congr rfl fun i _ ↦ (heubergerCol_apply M' (Fin.castAdd (m' + 1) j₀) i).symm
    have hz_odd : Odd z := by
      apply Nat.not_even_iff_odd.mp
      intro hz_even
      apply hj_odd
      rw [hsum_col, hsum_z]
      obtain ⟨t, ht⟩ := hz_even
      exact ⟨(t : ℤ), by omega⟩
    rcases eq_or_ne z 1 with hz1 | hz_ne1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hz1
      have hy_single : y = Pi.single i₀ (1 : ℤ) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          have hmem : i ∈ I := by rw [hi₀]; exact Finset.mem_singleton_self i
          simpa [I] using (Finset.mem_filter.mp hmem).2
        · have hnot : i ∉ I := by rw [hi₀]; simp [hi]
          have hne1 : y i ≠ 1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have hy0 : y i = 0 := (hy01 i).resolve_right hne1
          simp [hy0, hi]
      have hmem_single : Pi.single i₀ (1 : ℤ) ∈ heubergerSubgroup M' := by
        rw [← hy_single]
        exact heubergerCol_mem_heubergerSubgroup M' (Fin.castAdd (m' + 1) j₀)
      have hnl : ¬ (heubergerGraph M').IsLoopless := by
        rw [heubergerGraph_def, isLoopless_sacg_iff]
        push Not
        exact ⟨i₀, hmem_single⟩
      have htop : (heubergerGraph M').properChromaticNumber = ⊤ :=
        Digraph.properChromaticNumber_eq_top_of_not_isLoopless hnl
      rw [hM'3] at htop
      exact absurd htop (by decide)
    · have hz_ge3 : 3 ≤ z := by
        obtain ⟨t, ht⟩ := hz_odd
        omega
      let d : ℕ := z - 1
      have hd_eq : z = d + 1 := by omega
      have hd_pos : 0 < d := by omega
      have hd_even : Even d := by
        obtain ⟨t, ht⟩ := hz_odd
        exact ⟨t, by omega⟩
      let eI : Fin (d + 1) ≃ I := (Fin.castOrderIso hd_eq.symm).toEquiv.trans I.equivFin.symm
      let idx : Fin (d + 1) → Fin (m' + 1) := fun k ↦ (eI k).1
      have hidx_inj : Function.Injective idx := fun a b hab ↦
        eI.injective (Subtype.ext hab)
      have hidx_mem : ∀ k : Fin (d + 1), y (idx k) = 1 := fun k ↦
        (Finset.mem_filter.mp (eI k).2).2
      let M_Y := payanWitnessMatrix d
      let τ_lift : Fin (d + 1) → Fin (m' + 1) → ℤ := fun k ↦ Pi.single (idx k) (1 : ℤ)
      have hcol_lift : ∀ jY : Fin (d + 1 + 1),
          (∑ k : Fin (d + 1), M_Y k jY • τ_lift k) ∈ heubergerSubgroup M' := fun jY ↦ by
        refine Fin.cases ?_ (fun k₀ ↦ ?_) jY
        · have hsum_y : (∑ k : Fin (d + 1), M_Y k 0 • τ_lift k) = y := by
            ext i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M_Y, payanWitnessMatrix,
              Matrix.of_apply, Fin.cases_zero, one_mul, τ_lift]
            by_cases hi : y i = 1
            · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              let k₀ := eI.symm ⟨i, hiI⟩
              have hk₀ : idx k₀ = i := by simp [idx, k₀]
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀, hi]
              · intro k _ hk_ne
                have hne : idx k ≠ i := fun h ↦ hk_ne (hidx_inj (h.trans hk₀.symm))
                simp [hne.symm]
              · intro hm
                exact absurd (Finset.mem_univ k₀) hm
            · have hy0 : y i = 0 := (hy01 i).resolve_right hi
              rw [hy0]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              have hne : idx k ≠ i := fun h ↦ hi (h ▸ hidx_mem k)
              simp [hne.symm]
          rw [hsum_y]
          exact heubergerCol_mem_heubergerSubgroup M' (Fin.castAdd (m' + 1) j₀)
        · have hsum_col : (∑ k : Fin (d + 1), M_Y k k₀.succ • τ_lift k) =
              heubergerCol M' (Fin.natAdd r₀ (idx k₀)) := by
            ext i
            rw [Finset.sum_apply, Finset.sum_eq_single k₀]
            · by_cases hi : i = idx k₀
              · subst hi; simp [M_Y, payanWitnessMatrix, τ_lift, M']
              · simp [M_Y, payanWitnessMatrix, τ_lift, M', hi]
            · intro k _ hk_ne
              simp [M_Y, payanWitnessMatrix, hk_ne]
            · intro hm
              exact absurd (Finset.mem_univ k₀) hm
          rw [hsum_col]
          exact heubergerCol_mem_heubergerSubgroup M' _
      have hgen_lift : ∀ k : Fin (d + 1),
          τ_lift k ∈ symmGenSet (fun i : Fin (m' + 1) ↦ Pi.single i (1 : ℤ)) := fun k ↦
        (mem_symmGenSet_iff _ _).mpr ⟨idx k, Or.inl rfl⟩
      let ψ : (heubergerGraph M_Y).Hom (heubergerGraph M') :=
        sacgHomOfLift M_Y M' τ_lift hcol_lift hgen_lift
      have hle : (heubergerGraph M_Y).properChromaticNumber ≤
          (heubergerGraph M').properChromaticNumber := lemma_pullback ψ
      rw [Digraph.Iso.properChromaticNumber_eq (payanWitness_iso_cubeWithDiagonals d),
        theorem_Sokolova hd_pos hd_even, hM'3] at hle
      norm_num at hle

/-- Finite-set symmetric-difference form of **Payan's Theorem** (`main.tex:296`,
`\label{theorem-Payan}`): for any finite set `A`, no cube-like graph on `Finset A` has proper
chromatic number `3`. -/
theorem theorem_Payan_finset {A : Type*} [Finite A] [DecidableEq A] (S : Set (Finset A)) :
    (finsetCubeLikeGraph A S).properChromaticNumber ≠ 3 := by
  let _ : Fintype A := Fintype.ofFinite A
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  rw [Digraph.Iso.properChromaticNumber_eq (finsetCubeLikeGraph_iso_cubeLikeGraph e S)]
  exact theorem_Payan (Fintype.card A) (finsetToBinary e '' S)

end PayanTheorem

end Papers.arxiv_2303_06262
