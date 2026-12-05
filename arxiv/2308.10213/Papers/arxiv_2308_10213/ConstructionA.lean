module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Choi, Hyosang Kang, Jeonghoon Rhee,
   Youchan Oh, "The boundary of Rauzy fractal and discrete tilings", arXiv:2308.10213 (v1),
   https://arxiv.org/abs/2308.10213v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10213.RauzyWord
public import Mathlib.Analysis.Convex.Hull

/-!
# Rauzy Fractal Construction A, Hexagonal Cells, and Layer Decomposition

Formalization of Section 3 ("Rauzy fractal construction A", including Figures 3–5) of
Choi–Kang–Rhee–Oh, *The boundary of Rauzy fractal and discrete tilings* (`arXiv:2308.10213v1`),
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10213.rauzyU`, `Papers.arxiv_2308_10213.rauzyBasePoint`,
  `Papers.arxiv_2308_10213.rauzyLayerBase`: projected standard basis vectors `u_c`,
  tribonacci base points `b_n`, layer-indexed base vectors `b_i^(j)`, explicit formulas for
  `b_0`–`b_4`, and linear recurrences.
* `Papers.arxiv_2308_10213.aLayerPartOf`, `Papers.arxiv_2308_10213.aLayerNat`,
  `Papers.arxiv_2308_10213.aLayerPart`, `Papers.arxiv_2308_10213.aLayer`: inductive A-layers
  `V_i` and sublayers `V_i^(j)`.
* `Papers.arxiv_2308_10213.aChild`, `Papers.arxiv_2308_10213.aCell`: the six children
  `x^(0)`–`x^(5)` of a point and its hexagonal convex-hull cell.
* `Papers.arxiv_2308_10213.mem_aLayer_iff_tribonacciLen`,
  `Papers.arxiv_2308_10213.iUnion_Ico_aLayer_eq`,
  `Papers.arxiv_2308_10213.iUnion_Icc_aLayer_eq`,
  `Papers.arxiv_2308_10213.aLayer_eq_sdiff`,
  `Papers.arxiv_2308_10213.rauzySet_eq_iUnion_aLayer`: exact length characterizations of
  A-layers and their cumulative unions, and Theorem 1 (`R = ⋃ i : ℤ, V_i`).
* `Papers.arxiv_2308_10213.aLayer_ne_sdiff`,
  `Papers.arxiv_2308_10213.not_two_tribonacciLen_3_le_4`,
  `Papers.arxiv_2308_10213.not_lw6_at_three`, `Papers.arxiv_2308_10213.not_lw7_at_two`,
  `Papers.arxiv_2308_10213.not_xj_bound_at_two`: verified counterexamples for source discrepancies
  in Section 3.

## Source correspondence

* `\label{eqn:ui}`, lines 390–409: `rauzyU`, `rauzyU_eq_rauzyCoords`, `rauzyBasePoint`,
  `rauzyBasePoint_zero`–`rauzyBasePoint_four`, `rauzyBasePoint_succ_succ_succ`, `rauzyLayerBase`,
  `rauzyLayerBase_succ_zero`–`rauzyLayerBase_succ_two`.
* `\label{eqn:vi-layer-1}`–`\label{eqn:vi-layer-6}`: `aLayerPartOf`, `aLayerNat`, `aLayerPart`,
  `aLayer`, `aLayer_neg_one`, `aLayer_ofNat`, `aLayer_lt_neg_one`,
  `aLayer_nonneg_eq_iUnion_aLayerPart`, `mem_aLayerPart_zero_iff`–`mem_aLayerPart_two_iff`.
* `\label{eqn:points-vi-1}`–`\label{eqn:points-vi-6}`, Figure 3a, Figure 5: `aChild`, `aCell`,
  `aChild_mem_aLayerPart_of_mem_prev`, `aChild_mem_aLayer_of_mem_prev`, `aChild_mem_aCell`,
  `mem_aLayer_iff_exists_aChild`.
* `\label{thm:main-1}`: `mem_aLayer_iff_tribonacciLen`, `iUnion_Ico_aLayer_eq`,
  `iUnion_Icc_aLayer_eq`, `aLayer_eq_sdiff`, `rauzySet_eq_iUnion_aLayer`.

## Formalization Notes

* `\label{eqn:vir}` prints `V_i = R_{3i+3} - {b_{3i+3}}` for `i ≥ 0`; because `0 ∈ R_{3i+3}`
  and `0 ∉ V_i` for all `i ≥ 0`, `aLayer_ne_sdiff` refutes this equality, whereas
  `iUnion_Icc_aLayer_eq` holds for `⋃_{k=-1}^i V_k` and `aLayer_eq_sdiff` gives the exact
  difference `(R_{3i+3} \ {b_{3i+3}}) \ (R_{3i} \ {b_{3i}})`.
* In `\label{eqn:lw-6}`, the bound `2 L(b_{3i-3}) ≤ L(b_{3i-2})` fails for all `i ≥ 2`
  (`not_two_tribonacciLen_3_le_4`), and the resulting length inequality fails at `i = 3` for
  `x = x_{43} ∈ V_1` (`not_lw6_at_three`).
* In `\label{eqn:lw-7}`, the bound `L(x_5) ≤ L(b_{3i-6}) + L(b_{3i-1}) + L(b_{3i-2})` fails at
  `i = 2` for `x = x_6 ∈ V_0` (`not_lw7_at_two`).
* The intermediate bound `L(x_j) ≤ L(b_{i-1}^(2)) + L(b_i^(0))` (`0 ≤ j ≤ 9`) fails at
  `i = 2`, `j = 9` for `x = x_6 ∈ V_0` (`not_xj_bound_at_two`).
-/

@[expose] public section

namespace Papers.arxiv_2308_10213

/-! ### 1. Base vectors and explicit formulas -/

section BaseVectors

/-- The 2D projected standard basis vector `u_c` (`c : Fin 3`) in the contracting plane for the
Rauzy substitution. -/
noncomputable def rauzyU (c : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  uVecOf rauzyEigenvector rauzyEigenvector_two_ne_zero c

/-- Definitional expansion of `rauzyU`. -/
theorem rauzyU_def (c : Fin 3) :
    rauzyU c = uVecOf rauzyEigenvector rauzyEigenvector_two_ne_zero c := rfl

/-- `rauzyU c` equals `rauzyCoords` evaluated on the `c`-th standard basis vector. -/
theorem rauzyU_eq_rauzyCoords (c : Fin 3) :
    rauzyU c = rauzyCoords (EuclideanSpace.single c 1) := rfl

/-- Expanding `rauzyCoords (wordVecReal w)` as a linear combination of `rauzyU 0`, `rauzyU 1`,
and `rauzyU 2`. -/
theorem rauzyCoords_wordVecReal (w : List (Fin 3)) :
    rauzyCoords (wordVecReal w) =
      (w.count 0 : ℝ) • rauzyU 0 + (w.count 1 : ℝ) • rauzyU 1 + (w.count 2 : ℝ) • rauzyU 2 := by
  have hw :
      wordVecReal w =
        (w.count 0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
          (w.count 1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
          (w.count 2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [wordVecReal_apply]
  rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [rauzyU_eq_rauzyCoords]

/-- The base Rauzy point `b_n = x_{L([a_n])}` associated with the `n`-th tribonacci word. -/
noncomputable def rauzyBasePoint (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  rauzyPoint (tribonacciLen n)

/-- Definitional expansion of `rauzyBasePoint`. -/
theorem rauzyBasePoint_def (n : ℕ) :
    rauzyBasePoint n = rauzyPoint (tribonacciLen n) := rfl

/-- Every base point `rauzyBasePoint n` lies in `rauzySet`. -/
theorem rauzyBasePoint_mem_rauzySet (n : ℕ) : rauzyBasePoint n ∈ rauzySet :=
  rauzyPoint_mem_rauzySet (tribonacciLen n)

/-- The word length of `rauzyBasePoint n` is `tribonacciLen n`. -/
@[simp]
theorem rauzyLength_rauzyBasePoint (n : ℕ) :
    rauzyLength (rauzyBasePoint n) = tribonacciLen n :=
  rauzyLength_rauzyPoint (tribonacciLen n)

/-- Every base point `rauzyBasePoint n` is nonzero. -/
theorem rauzyBasePoint_ne_zero (n : ℕ) : rauzyBasePoint n ≠ 0 := by
  intro h
  have hlen : tribonacciLen n = 0 := by
    rw [← rauzyLength_rauzyBasePoint n, h, rauzyLength_zero]
  exact (tribonacciLen_pos n).ne' hlen

/-- Additive recurrence `b_{n+3} = b_{n+2} + b_{n+1} + b_n` for base points. -/
theorem rauzyBasePoint_succ_succ_succ (n : ℕ) :
    rauzyBasePoint (n + 3) =
      rauzyBasePoint (n + 2) + rauzyBasePoint (n + 1) + rauzyBasePoint n := by
  simp only [rauzyBasePoint_def, rauzyPoint_tribonacciLen, tribonacciWord_succ_succ_succ,
    wordVecReal_append, map_add]

/-- Explicit formula `b_0 = u_0`. -/
theorem rauzyBasePoint_zero : rauzyBasePoint 0 = rauzyU 0 := by
  rw [rauzyBasePoint_def, rauzyPoint_tribonacciLen, tribonacciWord_zero, rauzyCoords_wordVecReal]
  norm_num

/-- Explicit formula `b_1 = u_0 + u_1`. -/
theorem rauzyBasePoint_one : rauzyBasePoint 1 = rauzyU 0 + rauzyU 1 := by
  rw [rauzyBasePoint_def, rauzyPoint_tribonacciLen, tribonacciWord_one, rauzyCoords_wordVecReal]
  norm_num

/-- Explicit formula `b_2 = 2 u_0 + u_1 + u_2`. -/
theorem rauzyBasePoint_two :
    rauzyBasePoint 2 = (2 : ℝ) • rauzyU 0 + rauzyU 1 + rauzyU 2 := by
  rw [rauzyBasePoint_def, rauzyPoint_tribonacciLen, tribonacciWord_two, rauzyCoords_wordVecReal]
  norm_num

/-- Explicit formula `b_3 = 4 u_0 + 2 u_1 + u_2`. -/
theorem rauzyBasePoint_three :
    rauzyBasePoint 3 = (4 : ℝ) • rauzyU 0 + (2 : ℝ) • rauzyU 1 + rauzyU 2 := by
  rw [rauzyBasePoint_def, rauzyPoint_tribonacciLen, tribonacciWord_three, rauzyCoords_wordVecReal]
  norm_num

/-- Explicit formula `b_4 = 7 u_0 + 4 u_1 + 2 u_2`. -/
theorem rauzyBasePoint_four :
    rauzyBasePoint 4 = (7 : ℝ) • rauzyU 0 + (4 : ℝ) • rauzyU 1 + (2 : ℝ) • rauzyU 2 := by
  rw [rauzyBasePoint_def, rauzyPoint_tribonacciLen, tribonacciWord_four, rauzyCoords_wordVecReal]
  norm_num

/-- The layer-indexed base point `b_i^(j) = b_{3i + j}`. -/
noncomputable def rauzyLayerBase (i : ℕ) (j : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  rauzyBasePoint (3 * i + j.1)

/-- Definitional expansion of `rauzyLayerBase`. -/
theorem rauzyLayerBase_def (i : ℕ) (j : Fin 3) :
    rauzyLayerBase i j = rauzyBasePoint (3 * i + j.1) := rfl

/-- The word length of `rauzyLayerBase i j` is `tribonacciLen (3 * i + j)`. -/
@[simp]
theorem rauzyLength_rauzyLayerBase (i : ℕ) (j : Fin 3) :
    rauzyLength (rauzyLayerBase i j) = tribonacciLen (3 * i + j.1) :=
  rauzyLength_rauzyBasePoint (3 * i + j.1)

/-- Recurrence `b_{i+1}^(0) = b_i^(2) + b_i^(1) + b_i^(0)`. -/
theorem rauzyLayerBase_succ_zero (i : ℕ) :
    rauzyLayerBase (i + 1) 0 =
      rauzyLayerBase i 2 + rauzyLayerBase i 1 + rauzyLayerBase i 0 := by
  simpa only [rauzyLayerBase_def, Fin.val_zero, Fin.val_two, Fin.val_one, Nat.mul_add,
    Nat.add_zero] using rauzyBasePoint_succ_succ_succ (3 * i)

/-- Recurrence `b_{i+1}^(1) = b_{i+1}^(0) + b_i^(2) + b_i^(1)`. -/
theorem rauzyLayerBase_succ_one (i : ℕ) :
    rauzyLayerBase (i + 1) 1 =
      rauzyLayerBase (i + 1) 0 + rauzyLayerBase i 2 + rauzyLayerBase i 1 := by
  simpa only [rauzyLayerBase_def, Fin.val_one, Fin.val_zero, Fin.val_two,
    show 3 * (i + 1) + 1 = (3 * i + 1) + 3 by omega,
    show 3 * (i + 1) + 0 = (3 * i + 1) + 2 by omega] using
    rauzyBasePoint_succ_succ_succ (3 * i + 1)

/-- Recurrence `b_{i+1}^(2) = b_{i+1}^(1) + b_{i+1}^(0) + b_i^(2)`. -/
theorem rauzyLayerBase_succ_two (i : ℕ) :
    rauzyLayerBase (i + 1) 2 =
      rauzyLayerBase (i + 1) 1 + rauzyLayerBase (i + 1) 0 + rauzyLayerBase i 2 := by
  simpa only [rauzyLayerBase_def, Fin.val_two, Fin.val_one, Fin.val_zero,
    show 3 * (i + 1) + 2 = (3 * i + 2) + 3 by omega,
    show 3 * (i + 1) + 1 = (3 * i + 2) + 2 by omega,
    show 3 * (i + 1) + 0 = (3 * i + 2) + 1 by omega] using
    rauzyBasePoint_succ_succ_succ (3 * i + 2)

end BaseVectors

/-! ### 2. Inductive A-layers and sublayers -/

section ALayers

/-- The `j`-th sublayer `V_i^(j)` constructed from a cumulative set `S` of earlier-layer points.
-/
noncomputable def aLayerPartOf (S : Set (EuclideanSpace ℝ (Fin 2))) (i : ℕ) (j : Fin 3) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  match j with
  | 0 => { y | ∃ x ∈ S, x + rauzyLayerBase i 0 = y }
  | 1 => { y | ∃ x ∈ S,
      x + rauzyLayerBase i 1 = y ∨
      x + rauzyLayerBase i 0 + rauzyLayerBase i 1 = y }
  | 2 => { y | ∃ x ∈ S,
      x + rauzyLayerBase i 2 = y ∨
      x + rauzyLayerBase i 0 + rauzyLayerBase i 2 = y ∨
      x + rauzyLayerBase i 1 + rauzyLayerBase i 2 = y }

/-- Definitional expansion of `aLayerPartOf`. -/
theorem aLayerPartOf_def (S : Set (EuclideanSpace ℝ (Fin 2))) (i : ℕ) (j : Fin 3) :
    aLayerPartOf S i j =
      match j with
      | 0 => { y | ∃ x ∈ S, x + rauzyLayerBase i 0 = y }
      | 1 => { y | ∃ x ∈ S,
          x + rauzyLayerBase i 1 = y ∨
          x + rauzyLayerBase i 0 + rauzyLayerBase i 1 = y }
      | 2 => { y | ∃ x ∈ S,
          x + rauzyLayerBase i 2 = y ∨
          x + rauzyLayerBase i 0 + rauzyLayerBase i 2 = y ∨
          x + rauzyLayerBase i 1 + rauzyLayerBase i 2 = y } := rfl

/-- Natural-number-indexed A-layers, shifted by `1` so that `aLayerNat 0 = V_{-1} = {0}` and
`aLayerNat (i + 1) = V_i` for `i : ℕ`. -/
noncomputable def aLayerNat : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {0}
  | i + 1 => ⋃ j : Fin 3, aLayerPartOf (⋃ k : Fin (i + 1), aLayerNat k.1) i j

/-- Base A-layer `aLayerNat 0 = {0}`. -/
theorem aLayerNat_zero : aLayerNat 0 = {0} := by
  rw [aLayerNat]

/-- Recursive step `aLayerNat (i + 1)` as the union of the three sublayers over `Fin 3`. -/
theorem aLayerNat_succ (i : ℕ) :
    aLayerNat (i + 1) = ⋃ j : Fin 3, aLayerPartOf (⋃ k : Fin (i + 1), aLayerNat k.1) i j := by
  rw [aLayerNat]

/-- The `j`-th sublayer `V_i^(j)` of the `i`-th A-layer (`i : ℕ`). -/
noncomputable def aLayerPart (i : ℕ) (j : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  aLayerPartOf (⋃ k : Fin (i + 1), aLayerNat k.1) i j

/-- Definitional expansion of `aLayerPart`. -/
theorem aLayerPart_def (i : ℕ) (j : Fin 3) :
    aLayerPart i j = aLayerPartOf (⋃ k : Fin (i + 1), aLayerNat k.1) i j := rfl

/-- The integer-indexed A-layer `V_i` (`V_{-1} = {0}`, `V_i = ∅` for `i < -1`, and
`V_i = aLayerNat (i.toNat + 1)` for `i ≥ 0`). -/
noncomputable def aLayer : ℤ → Set (EuclideanSpace ℝ (Fin 2))
  | Int.ofNat n => aLayerNat (n + 1)
  | Int.negSucc 0 => {0}
  | Int.negSucc (_ + 1) => ∅

/-- At index `-1`, `aLayer (-1) = {0}`. -/
@[simp]
theorem aLayer_neg_one : aLayer (-1) = {0} := rfl

/-- At nonnegative index `(n : ℤ)`, `aLayer (n : ℤ) = aLayerNat (n + 1)`. -/
theorem aLayer_ofNat (n : ℕ) : aLayer (n : ℤ) = aLayerNat (n + 1) := rfl

/-- For `i < -1`, `aLayer i = ∅`. -/
theorem aLayer_lt_neg_one {i : ℤ} (hi : i < -1) : aLayer i = ∅ := by
  cases i with
  | ofNat n =>
    change (n : ℤ) < -1 at hi
    omega
  | negSucc m =>
    cases m with
    | zero =>
      change (-1 : ℤ) < -1 at hi
      omega
    | succ k => rfl

/-- For `i : ℕ`, `aLayer (i : ℤ)` is the union of the three sublayers `aLayerPart i j`. -/
theorem aLayer_nonneg_eq_iUnion_aLayerPart (i : ℕ) :
    aLayer (i : ℤ) = ⋃ j : Fin 3, aLayerPart i j := by
  rw [aLayer_ofNat, aLayerNat_succ]
  rfl

private lemma iUnion_Ico_aLayer_eq_iUnion_fin (i : ℕ) :
    (⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k) = ⋃ k : Fin (i + 1), aLayerNat k.1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, hy⟩
    cases k with
    | ofNat m =>
      change (m : ℤ) < (i : ℤ) at hk2
      have hm : m < i := by omega
      exact ⟨⟨m + 1, Nat.succ_lt_succ hm⟩, hy⟩
    | negSucc m =>
      cases m with
      | zero =>
        refine ⟨0, ?_⟩
        change y ∈ aLayerNat 0
        rw [aLayerNat_zero]
        exact hy
      | succ r =>
        change -((r + 2 : ℕ) : ℤ) ≥ -1 at hk1
        omega
  · rintro ⟨k, hy⟩
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · refine ⟨-1, ⟨le_rfl, by omega⟩, ?_⟩
      rw [aLayer_neg_one]
      rw [hk0, aLayerNat_zero] at hy
      exact hy
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : m < i := by
        have := k.isLt
        omega
      refine ⟨(m : ℤ), ⟨by omega, by omega⟩, ?_⟩
      rw [aLayer_ofNat]
      simpa [hm] using hy

/-- Membership characterization for `aLayerPart i 0`. -/
theorem mem_aLayerPart_zero_iff {i : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ aLayerPart i 0 ↔
      ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k,
        x + rauzyLayerBase i 0 = y := by
  rw [iUnion_Ico_aLayer_eq_iUnion_fin i]
  rfl

/-- Membership characterization for `aLayerPart i 1`. -/
theorem mem_aLayerPart_one_iff {i : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ aLayerPart i 1 ↔
      ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k,
        x + rauzyLayerBase i 1 = y ∨
        x + rauzyLayerBase i 0 + rauzyLayerBase i 1 = y := by
  rw [iUnion_Ico_aLayer_eq_iUnion_fin i]
  rfl

/-- Membership characterization for `aLayerPart i 2`. -/
theorem mem_aLayerPart_two_iff {i : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ aLayerPart i 2 ↔
      ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k,
        x + rauzyLayerBase i 2 = y ∨
        x + rauzyLayerBase i 0 + rauzyLayerBase i 2 = y ∨
        x + rauzyLayerBase i 1 + rauzyLayerBase i 2 = y := by
  rw [iUnion_Ico_aLayer_eq_iUnion_fin i]
  rfl

end ALayers

/-! ### 3. Hexagonal cells and children -/

section HexagonalCells

/-- The six level-`i` children `x^(0)`–`x^(5)` of a point `x`. -/
noncomputable def aChild (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => x + rauzyLayerBase i 0
  | 1 => x + rauzyLayerBase i 1
  | 2 => x + rauzyLayerBase i 0 + rauzyLayerBase i 1
  | 3 => x + rauzyLayerBase i 2
  | 4 => x + rauzyLayerBase i 0 + rauzyLayerBase i 2
  | 5 => x + rauzyLayerBase i 1 + rauzyLayerBase i 2

@[simp, grind =]
theorem aChild_zero (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aChild i x 0 = x + rauzyLayerBase i 0 := rfl

@[simp, grind =]
theorem aChild_one (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aChild i x 1 = x + rauzyLayerBase i 1 := rfl

@[simp, grind =]
theorem aChild_two (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aChild i x 2 = x + rauzyLayerBase i 0 + rauzyLayerBase i 1 := rfl

@[simp, grind =]
theorem aChild_three (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aChild i x 3 = x + rauzyLayerBase i 2 := rfl

@[simp, grind =]
theorem aChild_four (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aChild i x 4 = x + rauzyLayerBase i 0 + rauzyLayerBase i 2 := rfl

@[simp, grind =]
theorem aChild_five (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aChild i x 5 = x + rauzyLayerBase i 1 + rauzyLayerBase i 2 := rfl

/-- The hexagonal cell of `x` at level `i`, defined as the convex hull of its six children
`aChild i x c`. -/
noncomputable def aCell (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range (aChild i x))

/-- Definitional expansion of `aCell`. -/
theorem aCell_def (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    aCell i x = convexHull ℝ (Set.range (aChild i x)) := rfl

/-- Every child of a point from an earlier A-layer belongs to the corresponding sublayer
`aLayerPart i j`. -/
theorem aChild_mem_aLayerPart_of_mem_prev {i : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k) (c : Fin 6) :
    aChild i x c ∈ aLayerPart i (match c with | 0 => 0 | 1 | 2 => 1 | 3 | 4 | 5 => 2) := by
  fin_cases c
  · exact mem_aLayerPart_zero_iff.mpr ⟨x, hx, rfl⟩
  · exact mem_aLayerPart_one_iff.mpr ⟨x, hx, Or.inl rfl⟩
  · exact mem_aLayerPart_one_iff.mpr ⟨x, hx, Or.inr rfl⟩
  · exact mem_aLayerPart_two_iff.mpr ⟨x, hx, Or.inl rfl⟩
  · exact mem_aLayerPart_two_iff.mpr ⟨x, hx, Or.inr (Or.inl rfl)⟩
  · exact mem_aLayerPart_two_iff.mpr ⟨x, hx, Or.inr (Or.inr rfl)⟩

/-- Every child of a point from an earlier A-layer belongs to `aLayer (i : ℤ)`. -/
theorem aChild_mem_aLayer_of_mem_prev {i : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k) (c : Fin 6) :
    aChild i x c ∈ aLayer (i : ℤ) := by
  rw [aLayer_nonneg_eq_iUnion_aLayerPart]
  exact Set.mem_iUnion.mpr ⟨_, aChild_mem_aLayerPart_of_mem_prev hx c⟩

/-- Every child `aChild i x c` belongs to the cell `aCell i x`. -/
theorem aChild_mem_aCell (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (c : Fin 6) :
    aChild i x c ∈ aCell i x :=
  subset_convexHull ℝ (Set.range (aChild i x)) (Set.mem_range_self c)

/-- A point lies in `aLayer (i : ℤ)` (`i : ℕ`) if and only if it is one of the six level-`i`
children of a point in an earlier A-layer. -/
theorem mem_aLayer_iff_exists_aChild {i : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ aLayer (i : ℤ) ↔
      ∃ x ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) (i : ℤ), aLayer k, ∃ c : Fin 6, aChild i x c = y := by
  constructor
  · intro hy
    rw [aLayer_nonneg_eq_iUnion_aLayerPart, Set.mem_iUnion] at hy
    obtain ⟨j, hj⟩ := hy
    fin_cases j
    · obtain ⟨x, hx, hxy⟩ := mem_aLayerPart_zero_iff.mp hj
      exact ⟨x, hx, 0, hxy⟩
    · obtain ⟨x, hx, hxy | hxy⟩ := mem_aLayerPart_one_iff.mp hj
      · exact ⟨x, hx, 1, hxy⟩
      · exact ⟨x, hx, 2, hxy⟩
    · obtain ⟨x, hx, hxy | hxy | hxy⟩ := mem_aLayerPart_two_iff.mp hj
      · exact ⟨x, hx, 3, hxy⟩
      · exact ⟨x, hx, 4, hxy⟩
      · exact ⟨x, hx, 5, hxy⟩
  · rintro ⟨x, hx, c, rfl⟩
    exact aChild_mem_aLayer_of_mem_prev hx c

end HexagonalCells

/-! ### 4. Length characterization of A-layers and Theorem 1 -/

section LayerCharacterization

/-- Successive tribonacci lengths satisfy `L_{n+1} ≤ 2 L_n`. -/
theorem tribonacciLen_succ_le_two_mul (n : ℕ) :
    tribonacciLen (n + 1) ≤ 2 * tribonacciLen n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have h4 := tribonacciLen_succ_succ_succ (k + 1)
    have h3 := tribonacciLen_succ_succ_succ k
    have hmono : tribonacciLen k ≤ tribonacciLen (k + 2) := tribonacciLen_mono (by omega)
    rw [show k + 3 + 1 = k + 1 + 3 by omega, h4, show k + 1 + 2 = k + 3 by omega,
      show k + 1 + 1 = k + 2 by omega]
    rw [h3]
    omega

private lemma mem_aLayer_and_iUnion_Ico_aux (n : ℕ) :
    ((⋃ k ∈ Set.Ico (-1 : ℤ) (n : ℤ), aLayer k) =
      { x | ∃ l < tribonacciLen (3 * n), rauzyPoint l = x }) ∧
    (∀ x, x ∈ aLayer (n : ℤ) ↔
      ∃ l, tribonacciLen (3 * n) ≤ l ∧ l < tribonacciLen (3 * n + 3) ∧ rauzyPoint l = x) := by
  induction n with
  | zero =>
    have hU :
        (⋃ k ∈ Set.Ico (-1 : ℤ) ((0 : ℕ) : ℤ), aLayer k) =
          { x | ∃ l < tribonacciLen (3 * 0), rauzyPoint l = x } := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_ofPred_eq, Nat.mul_zero,
        tribonacciLen_zero]
      constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, hx⟩
        obtain rfl : k = -1 := by omega
        rw [aLayer_neg_one, Set.mem_singleton_iff] at hx
        exact ⟨0, by decide, by simp [hx]⟩
      · rintro ⟨l, hl, rfl⟩
        obtain rfl : l = 0 := by omega
        exact ⟨-1, ⟨le_rfl, by decide⟩, by simp⟩
    refine ⟨hU, fun y ↦ ?_⟩
    rw [mem_aLayer_iff_exists_aChild, hU]
    simp only [Nat.mul_zero, Nat.zero_add, tribonacciLen_zero, tribonacciLen_three]
    constructor
    · rintro ⟨x, ⟨l, hl, rfl⟩, c, rfl⟩
      obtain rfl : l = 0 := by omega
      simp only [rauzyPoint_zero, aChild, zero_add, rauzyLayerBase_def, Nat.mul_zero,
        Fin.val_zero, Fin.val_one, Fin.val_two, rauzyBasePoint_def,
        tribonacciLen_zero, tribonacciLen_one, tribonacciLen_two]
      fin_cases c
      · exact ⟨1, by decide, by decide, rfl⟩
      · exact ⟨2, by decide, by decide, rfl⟩
      · have h12 : rauzyPoint 1 + rauzyPoint 2 = rauzyPoint 3 := by
          have h := rauzyPoint_add_tribonacciLen_of_lt (n := 1) (l := 1)
            (by rw [tribonacciLen_one]; decide)
          simpa only [tribonacciLen_one, add_comm] using h
        exact ⟨3, by decide, by decide, h12.symm⟩
      · exact ⟨4, by decide, by decide, rfl⟩
      · have h14 : rauzyPoint 1 + rauzyPoint 4 = rauzyPoint 5 := by
          have h := rauzyPoint_add_tribonacciLen_of_lt (n := 2) (l := 1)
            (by rw [tribonacciLen_two]; decide)
          simpa only [tribonacciLen_two, add_comm] using h
        exact ⟨5, by decide, by decide, h14.symm⟩
      · have h24 : rauzyPoint 2 + rauzyPoint 4 = rauzyPoint 6 := by
          have h := rauzyPoint_add_tribonacciLen_of_lt (n := 2) (l := 2)
            (by rw [tribonacciLen_two]; decide)
          simpa only [tribonacciLen_two, add_comm] using h
        exact ⟨6, by decide, by decide, h24.symm⟩
    · rintro ⟨m, hm1, hm2, rfl⟩
      refine ⟨0, ⟨0, by decide, rauzyPoint_zero⟩, ?_⟩
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [rauzyLayerBase_def, rauzyBasePoint_def, tribonacciLen_zero]⟩
      · exact ⟨1, by simp [rauzyLayerBase_def, rauzyBasePoint_def, tribonacciLen_one]⟩
      · refine ⟨2, ?_⟩
        have h := rauzyPoint_add_tribonacciLen_of_lt (n := 1) (l := 1)
          (by rw [tribonacciLen_one]; decide)
        simpa [rauzyLayerBase_def, rauzyBasePoint_def, tribonacciLen_zero,
          tribonacciLen_one, add_comm] using h
      · exact ⟨3, by simp [rauzyLayerBase_def, rauzyBasePoint_def, tribonacciLen_two]⟩
      · refine ⟨4, ?_⟩
        have h := rauzyPoint_add_tribonacciLen_of_lt (n := 2) (l := 1)
          (by rw [tribonacciLen_two]; decide)
        simpa [rauzyLayerBase_def, rauzyBasePoint_def, tribonacciLen_zero,
          tribonacciLen_two, add_comm] using h
      · refine ⟨5, ?_⟩
        have h := rauzyPoint_add_tribonacciLen_of_lt (n := 2) (l := 2)
          (by rw [tribonacciLen_two]; decide)
        simpa [rauzyLayerBase_def, rauzyBasePoint_def, tribonacciLen_one,
          tribonacciLen_two, add_comm] using h
  | succ i ih =>
    obtain ⟨ihU, ihL⟩ := ih
    have hU :
        (⋃ k ∈ Set.Ico (-1 : ℤ) ((i + 1 : ℕ) : ℤ), aLayer k) =
          { x | ∃ l < tribonacciLen (3 * (i + 1)), rauzyPoint l = x } := by
      have hIco :
          Set.Ico (-1 : ℤ) ((i + 1 : ℕ) : ℤ) =
            Set.Ico (-1 : ℤ) (i : ℤ) ∪ {(i : ℤ)} := by
        ext k
        simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
        omega
      rw [hIco, Set.biUnion_union, Set.biUnion_singleton, ihU]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, ihL,
        show 3 * (i + 1) = 3 * i + 3 by omega]
      have hle : tribonacciLen (3 * i) ≤ tribonacciLen (3 * i + 3) :=
        tribonacciLen_mono (by omega)
      constructor
      · rintro (⟨l, hl, rfl⟩ | ⟨l, _, hl, rfl⟩)
        · exact ⟨l, lt_of_lt_of_le hl hle, rfl⟩
        · exact ⟨l, hl, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        rcases lt_or_ge l (tribonacciLen (3 * i)) with hlt | hge
        · exact Or.inl ⟨l, hlt, rfl⟩
        · exact Or.inr ⟨l, hge, hl, rfl⟩
    refine ⟨hU, fun y ↦ ?_⟩
    rw [mem_aLayer_iff_exists_aChild, hU]
    let m0 := 3 * (i + 1)
    have hm0_eq : m0 = 3 * (i + 1) := rfl
    have hm0_ge : 3 ≤ m0 := by dsimp [m0]; omega
    have hL01 : tribonacciLen m0 < tribonacciLen (m0 + 1) := tribonacciLen_lt_succ m0
    have hL12 : tribonacciLen (m0 + 1) < tribonacciLen (m0 + 2) :=
      tribonacciLen_lt_succ (m0 + 1)
    have hL23 : tribonacciLen (m0 + 2) < tribonacciLen (m0 + 3) :=
      tribonacciLen_lt_succ (m0 + 2)
    have hrec3 :
        tribonacciLen (m0 + 3) =
          tribonacciLen (m0 + 2) + tribonacciLen (m0 + 1) + tribonacciLen m0 :=
      tribonacciLen_succ_succ_succ m0
    have hrec2 :
        tribonacciLen (m0 + 2) =
          tribonacciLen (m0 + 1) + tribonacciLen m0 + tribonacciLen (m0 - 1) := by
      have h := tribonacciLen_succ_succ_succ (m0 - 1)
      rw [show m0 - 1 + 3 = m0 + 2 by omega, show m0 - 1 + 2 = m0 + 1 by omega,
        show m0 - 1 + 1 = m0 by omega] at h
      exact h
    have hrec1 :
        tribonacciLen (m0 + 1) =
          tribonacciLen m0 + tribonacciLen (m0 - 1) + tribonacciLen (m0 - 2) := by
      have h := tribonacciLen_succ_succ_succ (m0 - 2)
      rw [show m0 - 2 + 3 = m0 + 1 by omega, show m0 - 2 + 2 = m0 by omega,
        show m0 - 2 + 1 = m0 - 1 by omega] at h
      exact h
    have hrecm0 :
        tribonacciLen m0 =
          tribonacciLen (m0 - 1) + tribonacciLen (m0 - 2) + tribonacciLen (m0 - 3) := by
      have h := tribonacciLen_succ_succ_succ (m0 - 3)
      rw [show m0 - 3 + 3 = m0 by omega, show m0 - 3 + 2 = m0 - 1 by omega,
        show m0 - 3 + 1 = m0 - 2 by omega] at h
      exact h
    have hL_pred : tribonacciLen (m0 - 1) < tribonacciLen m0 := by
      have h := tribonacciLen_lt_succ (m0 - 1)
      rwa [show m0 - 1 + 1 = m0 by omega] at h
    have hL_pred2 : tribonacciLen (m0 - 2) < tribonacciLen (m0 - 1) := by
      have h := tribonacciLen_lt_succ (m0 - 2)
      rwa [show m0 - 2 + 1 = m0 - 1 by omega] at h
    have hL_pred2_pos : 0 < tribonacciLen (m0 - 2) := tribonacciLen_pos (m0 - 2)
    have hL_pred3 : 0 < tribonacciLen (m0 - 3) := tribonacciLen_pos (m0 - 3)
    constructor
    · rintro ⟨x, ⟨l, hl, rfl⟩, c, rfl⟩
      change l < tribonacciLen m0 at hl
      simp only [aChild, rauzyLayerBase_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.add_zero]
      fin_cases c
      · have heq := rauzyPoint_add_tribonacciLen_of_lt hl
        refine ⟨tribonacciLen m0 + l, hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
        simpa only [m0, rauzyBasePoint_def] using heq.symm
      · have hl1 : l < tribonacciLen (m0 + 1) := hl.trans hL01
        have heq := rauzyPoint_add_tribonacciLen_of_lt hl1
        refine ⟨tribonacciLen (m0 + 1) + l, hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
        simpa only [m0, rauzyBasePoint_def] using heq.symm
      · by_cases hle : l ≤ tribonacciLen (m0 - 1)
        · have hl0 : l < tribonacciLen m0 := hl
          have heq0 := rauzyPoint_add_tribonacciLen_of_lt hl0
          have hadd1_lt : tribonacciLen m0 + l < tribonacciLen (m0 + 1) := by omega
          have heq1 := rauzyPoint_add_tribonacciLen_of_lt hadd1_lt
          refine ⟨tribonacciLen (m0 + 1) + (tribonacciLen m0 + l),
            hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
          calc
            rauzyPoint (tribonacciLen (m0 + 1) + (tribonacciLen m0 + l))
                = rauzyPoint (tribonacciLen m0 + l) +
                    rauzyPoint (tribonacciLen (m0 + 1)) := heq1.symm
            _ = (rauzyPoint l + rauzyPoint (tribonacciLen m0)) +
                  rauzyPoint (tribonacciLen (m0 + 1)) := by rw [heq0]
            _ = rauzyPoint l + rauzyBasePoint (3 * (i + 1) + 0) +
                  rauzyBasePoint (3 * (i + 1) + 1) := rfl
        · have hlt : tribonacciLen (m0 - 1) < l := Nat.lt_of_not_le hle
          let l' : ℕ := l - tribonacciLen (m0 - 1)
          have hl'_lt : l' < tribonacciLen (m0 - 2) + tribonacciLen (m0 - 3) := by
            dsimp [l']
            omega
          have hl'_lt2 : l' < tribonacciLen (m0 - 1) := by
            have hstep : tribonacciLen (m0 - 2) + tribonacciLen (m0 - 3) ≤
                tribonacciLen (m0 - 1) := by
              rcases Nat.lt_or_ge (m0 - 3) 1 with hsmall | hbig
              · have hm0_eq3 : m0 = 3 := by omega
                rw [hm0_eq3]
                decide
              · have h_prev : tribonacciLen (m0 - 1) =
                    tribonacciLen (m0 - 2) + tribonacciLen (m0 - 3) +
                      tribonacciLen (m0 - 4) := by
                  have h := tribonacciLen_succ_succ_succ (m0 - 4)
                  rw [show m0 - 4 + 3 = m0 - 1 by omega, show m0 - 4 + 2 = m0 - 2 by omega,
                    show m0 - 4 + 1 = m0 - 3 by omega] at h
                  exact h
                omega
            omega
          have hl_eq : l = tribonacciLen (m0 - 1) + l' := by dsimp [l']; omega
          have heq_l :
              rauzyPoint l = rauzyPoint l' + rauzyBasePoint (m0 - 1) := by
            rw [hl_eq, rauzyBasePoint_def]
            exact (rauzyPoint_add_tribonacciLen_of_lt hl'_lt2).symm
          have hb_rec :
              rauzyBasePoint (m0 - 1) + rauzyBasePoint m0 + rauzyBasePoint (m0 + 1) =
                rauzyBasePoint (m0 + 2) := by
            have h := rauzyBasePoint_succ_succ_succ (m0 - 1)
            rw [show m0 - 1 + 3 = m0 + 2 by omega, show m0 - 1 + 2 = m0 + 1 by omega,
              show m0 - 1 + 1 = m0 by omega] at h
            rw [h]
            abel
          have hl'_lt_m2 : l' < tribonacciLen (m0 + 2) := by
            have : tribonacciLen (m0 - 1) ≤ tribonacciLen (m0 + 2) :=
              tribonacciLen_mono (by omega)
            omega
          have heq2 := rauzyPoint_add_tribonacciLen_of_lt hl'_lt_m2
          refine ⟨tribonacciLen (m0 + 2) + l', hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
          calc
            rauzyPoint (tribonacciLen (m0 + 2) + l')
                = rauzyPoint l' + rauzyBasePoint (m0 + 2) := by
                  simpa only [rauzyBasePoint_def] using heq2.symm
            _ = rauzyPoint l' +
                  (rauzyBasePoint (m0 - 1) + rauzyBasePoint m0 +
                    rauzyBasePoint (m0 + 1)) := by rw [hb_rec]
            _ = (rauzyPoint l' + rauzyBasePoint (m0 - 1)) + rauzyBasePoint m0 +
                  rauzyBasePoint (m0 + 1) := by abel
            _ = rauzyPoint l + rauzyBasePoint (3 * (i + 1) + 0) +
                  rauzyBasePoint (3 * (i + 1) + 1) := by rw [← heq_l]; rfl
      · have hl2 : l < tribonacciLen (m0 + 2) := hl.trans (hL01.trans hL12)
        have heq := rauzyPoint_add_tribonacciLen_of_lt hl2
        refine ⟨tribonacciLen (m0 + 2) + l, hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
        simpa only [m0, rauzyBasePoint_def] using heq.symm
      · have hl0 : l < tribonacciLen m0 := hl
        have heq0 := rauzyPoint_add_tribonacciLen_of_lt hl0
        have hadd_lt : tribonacciLen m0 + l < tribonacciLen (m0 + 2) := by omega
        have heq2 := rauzyPoint_add_tribonacciLen_of_lt hadd_lt
        refine ⟨tribonacciLen (m0 + 2) + (tribonacciLen m0 + l),
          hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
        calc
          rauzyPoint (tribonacciLen (m0 + 2) + (tribonacciLen m0 + l))
              = rauzyPoint (tribonacciLen m0 + l) + rauzyPoint (tribonacciLen (m0 + 2)) :=
                heq2.symm
          _ = (rauzyPoint l + rauzyPoint (tribonacciLen m0)) +
                rauzyPoint (tribonacciLen (m0 + 2)) := by rw [heq0]
          _ = rauzyPoint l + rauzyBasePoint (3 * (i + 1) + 0) +
                rauzyBasePoint (3 * (i + 1) + 2) := rfl
      · have hl1 : l < tribonacciLen (m0 + 1) := hl.trans hL01
        have heq1 := rauzyPoint_add_tribonacciLen_of_lt hl1
        have hadd_lt : tribonacciLen (m0 + 1) + l < tribonacciLen (m0 + 2) := by omega
        have heq2 := rauzyPoint_add_tribonacciLen_of_lt hadd_lt
        refine ⟨tribonacciLen (m0 + 2) + (tribonacciLen (m0 + 1) + l),
          hm0_eq ▸ by omega, hm0_eq ▸ by omega, ?_⟩
        calc
          rauzyPoint (tribonacciLen (m0 + 2) + (tribonacciLen (m0 + 1) + l))
              = rauzyPoint (tribonacciLen (m0 + 1) + l) +
                  rauzyPoint (tribonacciLen (m0 + 2)) := heq2.symm
          _ = (rauzyPoint l + rauzyPoint (tribonacciLen (m0 + 1))) +
                rauzyPoint (tribonacciLen (m0 + 2)) := by rw [heq1]
          _ = rauzyPoint l + rauzyBasePoint (3 * (i + 1) + 1) +
                rauzyBasePoint (3 * (i + 1) + 2) := rfl
    · rintro ⟨m, hm1, hm2, rfl⟩
      rw [← hm0_eq] at hm1 hm2
      have htwo0 : tribonacciLen (m0 + 1) ≤ 2 * tribonacciLen m0 :=
        tribonacciLen_succ_le_two_mul m0
      have htwo1 : tribonacciLen (m0 + 2) ≤ 2 * tribonacciLen (m0 + 1) :=
        tribonacciLen_succ_le_two_mul (m0 + 1)
      rcases lt_or_ge m (tribonacciLen (m0 + 1)) with hm_1 | hm_1
      · let l : ℕ := m - tribonacciLen m0
        have hl : l < tribonacciLen m0 := by dsimp [l]; omega
        have heq := rauzyPoint_add_tribonacciLen_of_lt hl
        refine ⟨rauzyPoint l, ⟨l, hm0_eq ▸ hl, rfl⟩, 0, ?_⟩
        rw [aChild_zero, rauzyLayerBase_def, Fin.val_zero, Nat.add_zero, rauzyBasePoint_def,
          ← hm0_eq, heq, show tribonacciLen m0 + l = m by dsimp [l]; omega]
      · rcases lt_or_ge m (tribonacciLen (m0 + 1) + tribonacciLen m0) with hm_10 | hm_10
        · let l : ℕ := m - tribonacciLen (m0 + 1)
          have hl : l < tribonacciLen m0 := by dsimp [l]; omega
          have hl1 : l < tribonacciLen (m0 + 1) := hl.trans hL01
          have heq := rauzyPoint_add_tribonacciLen_of_lt hl1
          refine ⟨rauzyPoint l, ⟨l, hm0_eq ▸ hl, rfl⟩, 1, ?_⟩
          rw [aChild_one, rauzyLayerBase_def, Fin.val_one, rauzyBasePoint_def,
            ← hm0_eq, heq, show tribonacciLen (m0 + 1) + l = m by dsimp [l]; omega]
        · rcases lt_or_ge m (tribonacciLen (m0 + 2)) with hm_2 | hm_2
          · let l : ℕ := m - (tribonacciLen (m0 + 1) + tribonacciLen m0)
            have hl : l < tribonacciLen m0 := by dsimp [l]; omega
            have heq0 := rauzyPoint_add_tribonacciLen_of_lt hl
            have hadd_lt : tribonacciLen m0 + l < tribonacciLen (m0 + 1) := by omega
            have heq1 := rauzyPoint_add_tribonacciLen_of_lt hadd_lt
            refine ⟨rauzyPoint l, ⟨l, hm0_eq ▸ hl, rfl⟩, 2, ?_⟩
            rw [aChild_two, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_zero, Fin.val_one,
              Nat.add_zero, rauzyBasePoint_def, ← hm0_eq]
            calc
              rauzyPoint l + rauzyPoint (tribonacciLen m0) +
                  rauzyPoint (tribonacciLen (m0 + 1))
                  = rauzyPoint (tribonacciLen m0 + l) +
                      rauzyPoint (tribonacciLen (m0 + 1)) := by rw [heq0]
              _ = rauzyPoint (tribonacciLen (m0 + 1) + (tribonacciLen m0 + l)) := heq1
              _ = rauzyPoint m := by
                    rw [show tribonacciLen (m0 + 1) + (tribonacciLen m0 + l) = m by
                      dsimp [l]; omega]
          · rcases lt_or_ge m (tribonacciLen (m0 + 2) + tribonacciLen m0) with hm_20 | hm_20
            · let l : ℕ := m - tribonacciLen (m0 + 2)
              have hl : l < tribonacciLen m0 := by dsimp [l]; omega
              have hl2 : l < tribonacciLen (m0 + 2) := hl.trans (hL01.trans hL12)
              have heq := rauzyPoint_add_tribonacciLen_of_lt hl2
              refine ⟨rauzyPoint l, ⟨l, hm0_eq ▸ hl, rfl⟩, 3, ?_⟩
              rw [aChild_three, rauzyLayerBase_def, Fin.val_two, rauzyBasePoint_def,
                ← hm0_eq, heq, show tribonacciLen (m0 + 2) + l = m by dsimp [l]; omega]
            · rcases lt_or_ge m (tribonacciLen (m0 + 2) + tribonacciLen (m0 + 1))
                with hm_21 | hm_21
              · let l : ℕ := m - (tribonacciLen (m0 + 2) + tribonacciLen m0)
                have hl : l < tribonacciLen m0 := by dsimp [l]; omega
                have heq0 := rauzyPoint_add_tribonacciLen_of_lt hl
                have hadd_lt : tribonacciLen m0 + l < tribonacciLen (m0 + 2) := by omega
                have heq2 := rauzyPoint_add_tribonacciLen_of_lt hadd_lt
                refine ⟨rauzyPoint l, ⟨l, hm0_eq ▸ hl, rfl⟩, 4, ?_⟩
                rw [aChild_four, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_zero, Fin.val_two,
                  Nat.add_zero, rauzyBasePoint_def, ← hm0_eq]
                calc
                  rauzyPoint l + rauzyPoint (tribonacciLen m0) +
                      rauzyPoint (tribonacciLen (m0 + 2))
                      = rauzyPoint (tribonacciLen m0 + l) +
                          rauzyPoint (tribonacciLen (m0 + 2)) := by rw [heq0]
                  _ = rauzyPoint (tribonacciLen (m0 + 2) + (tribonacciLen m0 + l)) := heq2
                  _ = rauzyPoint m := by
                        rw [show tribonacciLen (m0 + 2) + (tribonacciLen m0 + l) = m by
                          dsimp [l]; omega]
              · let l : ℕ := m - (tribonacciLen (m0 + 2) + tribonacciLen (m0 + 1))
                have hl : l < tribonacciLen m0 := by dsimp [l]; omega
                have hl1 : l < tribonacciLen (m0 + 1) := hl.trans hL01
                have heq1 := rauzyPoint_add_tribonacciLen_of_lt hl1
                have hadd_lt : tribonacciLen (m0 + 1) + l < tribonacciLen (m0 + 2) := by omega
                have heq2 := rauzyPoint_add_tribonacciLen_of_lt hadd_lt
                refine ⟨rauzyPoint l, ⟨l, hm0_eq ▸ hl, rfl⟩, 5, ?_⟩
                rw [aChild_five, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_one, Fin.val_two,
                  rauzyBasePoint_def, ← hm0_eq]
                calc
                  rauzyPoint l + rauzyPoint (tribonacciLen (m0 + 1)) +
                      rauzyPoint (tribonacciLen (m0 + 2))
                      = rauzyPoint (tribonacciLen (m0 + 1) + l) +
                          rauzyPoint (tribonacciLen (m0 + 2)) := by rw [heq1]
                  _ = rauzyPoint (tribonacciLen (m0 + 2) + (tribonacciLen (m0 + 1) + l)) :=
                        heq2
                  _ = rauzyPoint m := by
                        rw [show tribonacciLen (m0 + 2) + (tribonacciLen (m0 + 1) + l) = m by
                          dsimp [l]; omega]

/-- Exact characterization of membership in `aLayer (i : ℤ)` (`i : ℕ`) by word length:
`tribonacciLen (3 * i) ≤ l < tribonacciLen (3 * i + 3)`. -/
theorem mem_aLayer_iff_tribonacciLen {i : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ aLayer (i : ℤ) ↔
      ∃ l, tribonacciLen (3 * i) ≤ l ∧ l < tribonacciLen (3 * i + 3) ∧ rauzyPoint l = x :=
  (mem_aLayer_and_iUnion_Ico_aux i).2 x

/-- The cumulative union of A-layers strictly below level `n : ℕ` equals the set of Rauzy points
of length `< tribonacciLen (3 * n)`. -/
theorem iUnion_Ico_aLayer_eq (n : ℕ) :
    (⋃ k ∈ Set.Ico (-1 : ℤ) (n : ℤ), aLayer k) =
      { x | ∃ l < tribonacciLen (3 * n), rauzyPoint l = x } :=
  (mem_aLayer_and_iUnion_Ico_aux n).1

/-- For `n : ℕ`, the cumulative union `⋃_{k=-1}^n V_k` equals
`rauzyDomainAt2D (3 * n + 3) \ {rauzyBasePoint (3 * n + 3)}`. -/
theorem iUnion_Icc_aLayer_eq (n : ℕ) :
    (⋃ k ∈ Set.Icc (-1 : ℤ) (n : ℤ), aLayer k) =
      rauzyDomainAt2D (3 * n + 3) \ {rauzyBasePoint (3 * n + 3)} := by
  have hIcc : Set.Icc (-1 : ℤ) (n : ℤ) = Set.Ico (-1 : ℤ) ((n + 1 : ℕ) : ℤ) := by
    ext k
    simp only [Set.mem_Icc, Set.mem_Ico]
    omega
  rw [hIcc, iUnion_Ico_aLayer_eq (n + 1)]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, mem_rauzyDomainAt2D_iff,
    rauzyBasePoint_def, show 3 * (n + 1) = 3 * n + 3 by omega]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨⟨l, hl.le, rfl⟩, fun h ↦ ?_⟩
    have hinj := rauzyPoint_injective h
    omega
  · rintro ⟨⟨l, hl, rfl⟩, hne⟩
    refine ⟨l, lt_of_le_of_ne hl fun h ↦ hne (congrArg rauzyPoint h), rfl⟩

/-- Exact set-difference formula for `aLayer (i : ℤ)` (`i : ℕ`):
`V_i = (R_{3i+3} \ {b_{3i+3}}) \ (R_{3i} \ {b_{3i}})`. -/
theorem aLayer_eq_sdiff (i : ℕ) :
    aLayer (i : ℤ) =
      (rauzyDomainAt2D (3 * i + 3) \ {rauzyBasePoint (3 * i + 3)}) \
        (rauzyDomainAt2D (3 * i) \ {rauzyBasePoint (3 * i)}) := by
  ext x
  rw [mem_aLayer_iff_tribonacciLen]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_rauzyDomainAt2D_iff, rauzyBasePoint_def]
  constructor
  · rintro ⟨l, hl1, hl2, rfl⟩
    refine ⟨⟨⟨l, hl2.le, rfl⟩, fun h ↦ ?_⟩, ?_⟩
    · have hinj := rauzyPoint_injective h
      omega
    · rintro ⟨⟨l', hl', hl'eq⟩, hne'⟩
      have hinj := rauzyPoint_injective hl'eq
      have hne'' : l ≠ tribonacciLen (3 * i) := fun h ↦ hne' (congrArg rauzyPoint h)
      omega
  · rintro ⟨⟨⟨l, hl, rfl⟩, hne⟩, hnot⟩
    have hl_lt : l < tribonacciLen (3 * i + 3) :=
      lt_of_le_of_ne hl fun h ↦ hne (congrArg rauzyPoint h)
    have hge : tribonacciLen (3 * i) ≤ l := by
      by_contra hlt
      push Not at hlt
      apply hnot
      refine ⟨⟨l, hlt.le, rfl⟩, fun h ↦ ?_⟩
      have hinj := rauzyPoint_injective h
      omega
    exact ⟨l, hge, hl_lt, rfl⟩

/-- `0` does not lie in `aLayer (i : ℤ)` for any `i : ℕ`. -/
theorem zero_not_mem_aLayer (i : ℕ) : (0 : EuclideanSpace ℝ (Fin 2)) ∉ aLayer (i : ℤ) := by
  rw [mem_aLayer_iff_tribonacciLen]
  rintro ⟨l, hl1, _, hl0⟩
  have hinj : l = 0 := rauzyPoint_injective (hl0.trans rauzyPoint_zero.symm)
  have hpos : 0 < tribonacciLen (3 * i) := tribonacciLen_pos (3 * i)
  omega

/-- Every `rauzyLayerBase i j` lies in `aLayer (i : ℤ)`. -/
theorem rauzyLayerBase_mem_aLayer (i : ℕ) (j : Fin 3) :
    rauzyLayerBase i j ∈ aLayer (i : ℤ) := by
  rw [mem_aLayer_iff_tribonacciLen]
  refine ⟨tribonacciLen (3 * i + j.1), tribonacciLen_mono (by omega), ?_, ?_⟩
  · exact tribonacciLen_strictMono (by omega)
  · rfl

/-- Distinct A-layers are pairwise disjoint. -/
theorem aLayer_pairwise_disjoint : Pairwise fun i j ↦ Disjoint (aLayer i) (aLayer j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  cases i with
  | ofNat ni =>
    cases j with
    | ofNat nj =>
      change x ∈ aLayer (ni : ℤ) at hxi
      change x ∈ aLayer (nj : ℤ) at hxj
      rw [mem_aLayer_iff_tribonacciLen] at hxi hxj
      obtain ⟨li, hli1, hli2, hli_eq⟩ := hxi
      obtain ⟨lj, hlj1, hlj2, hlj_eq⟩ := hxj
      have heq : li = lj := rauzyPoint_injective (hli_eq.trans hlj_eq.symm)
      rcases lt_or_gt_of_ne (fun h ↦ hij (congrArg Int.ofNat h)) with hlt | hlt
      · have hle : tribonacciLen (3 * ni + 3) ≤ tribonacciLen (3 * nj) :=
          tribonacciLen_mono (by omega)
        omega
      · have hle : tribonacciLen (3 * nj + 3) ≤ tribonacciLen (3 * ni) :=
          tribonacciLen_mono (by omega)
        omega
    | negSucc mj =>
      cases mj with
      | zero =>
        change x ∈ aLayer (ni : ℤ) at hxi
        change x ∈ aLayer (-1) at hxj
        rw [aLayer_neg_one, Set.mem_singleton_iff] at hxj
        exact zero_not_mem_aLayer ni (hxj ▸ hxi)
      | succ r =>
        rw [aLayer_lt_neg_one (by change -((r + 2 : ℕ) : ℤ) < -1; omega)] at hxj
        exact hxj
  | negSucc mi =>
    cases mi with
    | zero =>
      change x ∈ aLayer (-1) at hxi
      rw [aLayer_neg_one, Set.mem_singleton_iff] at hxi
      cases j with
      | ofNat nj =>
        change x ∈ aLayer (nj : ℤ) at hxj
        exact zero_not_mem_aLayer nj (hxi ▸ hxj)
      | negSucc mj =>
        cases mj with
        | zero => exact hij rfl
        | succ r =>
          rw [aLayer_lt_neg_one (by change -((r + 2 : ℕ) : ℤ) < -1; omega)] at hxj
          exact hxj
    | succ r =>
      rw [aLayer_lt_neg_one (by change -((r + 2 : ℕ) : ℤ) < -1; omega)] at hxi
      exact hxi

/-- The Rauzy fractal `rauzySet` equals the union of all A-layers `⋃ i : ℤ, aLayer i`. -/
theorem rauzySet_eq_iUnion_aLayer : rauzySet = ⋃ i : ℤ, aLayer i := by
  ext x
  rw [mem_rauzySet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨l, rfl⟩
    by_cases hl0 : l = 0
    · refine ⟨-1, ?_⟩
      rw [hl0, rauzyPoint_zero, aLayer_neg_one, Set.mem_singleton_iff]
    · have hlt : l < tribonacciLen (3 * (l + 1)) :=
        lt_of_lt_of_le (by omega) (add_one_le_tribonacciLen (3 * (l + 1)))
      have hx : rauzyPoint l ∈ ⋃ k ∈ Set.Ico (-1 : ℤ) ((l + 1 : ℕ) : ℤ), aLayer k := by
        rw [iUnion_Ico_aLayer_eq]
        exact ⟨l, hlt, rfl⟩
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨k, _, hk⟩ := hx
      exact ⟨k, hk⟩
  · rintro ⟨i, hx⟩
    cases i with
    | ofNat n =>
      change x ∈ aLayer (n : ℤ) at hx
      obtain ⟨l, _, _, rfl⟩ := mem_aLayer_iff_tribonacciLen.mp hx
      exact ⟨l, rfl⟩
    | negSucc m =>
      cases m with
      | zero =>
        change x ∈ aLayer (-1) at hx
        rw [aLayer_neg_one, Set.mem_singleton_iff] at hx
        exact ⟨0, by simp [hx]⟩
      | succ r =>
        rw [aLayer_lt_neg_one (by change -((r + 2 : ℕ) : ℤ) < -1; omega)] at hx
        exact False.elim hx

end LayerCharacterization

/-! ### 5. Source discrepancy counterexamples -/

section SourceErrata

private lemma tribonacciLen_five : tribonacciLen 5 = 24 := by
  rw [tribonacciLen_succ_succ_succ 2, tribonacciLen_four, tribonacciLen_three, tribonacciLen_two]

private lemma tribonacciLen_six : tribonacciLen 6 = 44 := by
  rw [tribonacciLen_succ_succ_succ 3, tribonacciLen_five, tribonacciLen_four,
    tribonacciLen_three]

private lemma tribonacciLen_seven : tribonacciLen 7 = 81 := by
  rw [tribonacciLen_succ_succ_succ 4, tribonacciLen_six, tribonacciLen_five, tribonacciLen_four]

private lemma tribonacciLen_eight : tribonacciLen 8 = 149 := by
  rw [tribonacciLen_succ_succ_succ 5, tribonacciLen_seven, tribonacciLen_six, tribonacciLen_five]

/-- Refutation of `V_i = R_{3i+3} \ {b_{3i+3}}`: for every `i : ℕ`, `0` belongs to
`R_{3i+3} \ {b_{3i+3}}` but not to `aLayer (i : ℤ)`. -/
theorem aLayer_ne_sdiff (i : ℕ) :
    aLayer (i : ℤ) ≠ rauzyDomainAt2D (3 * i + 3) \ {rauzyBasePoint (3 * i + 3)} := by
  intro h
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      rauzyDomainAt2D (3 * i + 3) \ {rauzyBasePoint (3 * i + 3)} :=
    ⟨zero_mem_rauzyDomainAt2D (3 * i + 3),
      Set.mem_singleton_iff.not.mpr (rauzyBasePoint_ne_zero (3 * i + 3)).symm⟩
  rw [← h] at hmem
  exact zero_not_mem_aLayer i hmem

/-- Counterexample to `2 L(b_{3i-3}) ≤ L(b_{3i-2})` at `i = 2`:
`tribonacciLen 3 + tribonacciLen 3 = 14 > 13 = tribonacciLen 4`. -/
theorem not_two_tribonacciLen_3_le_4 :
    ¬ (tribonacciLen 3 + tribonacciLen 3 ≤ tribonacciLen 4) := by
  rw [tribonacciLen_three, tribonacciLen_four]
  decide

/-- Counterexample to the length bound `L(x_4) ≤ L(b_{3i-1}) + L(b_{3i-2})` at `i = 3` with
`x = rauzyPoint 43 ∈ aLayer 1`: `x_4 = aChild 2 (rauzyPoint 43) 4 = rauzyPoint 236` has length
`236 > 230 = L(b_8) + L(b_7)`. -/
theorem not_lw6_at_three :
    rauzyPoint 43 ∈ aLayer (1 : ℤ) ∧
      ¬ (rauzyLength (aChild 2 (rauzyPoint 43) 4) ≤ tribonacciLen 8 + tribonacciLen 7) := by
  have hL3 : tribonacciLen 3 = 7 := tribonacciLen_three
  have hL6 : tribonacciLen 6 = 44 := tribonacciLen_six
  have hL7 : tribonacciLen 7 = 81 := tribonacciLen_seven
  have hL8 : tribonacciLen 8 = 149 := tribonacciLen_eight
  have hmem : rauzyPoint 43 ∈ aLayer (1 : ℤ) :=
    mem_aLayer_iff_tribonacciLen.mpr
      ⟨43, by rw [show 3 * 1 = 3 by decide, hL3]; decide,
        by rw [show 3 * 1 + 3 = 6 by decide, hL6]; decide, rfl⟩
  have hadd1 : rauzyPoint 43 + rauzyBasePoint 6 = rauzyPoint 87 := by
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 6) (l := 43) (by omega)
    simpa only [rauzyBasePoint_def, hL6, show 44 + 43 = 87 by decide] using h
  have hadd2 : rauzyPoint 87 + rauzyBasePoint 8 = rauzyPoint 236 := by
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 8) (l := 87) (by omega)
    simpa only [rauzyBasePoint_def, hL8, show 149 + 87 = 236 by decide] using h
  have hchild : aChild 2 (rauzyPoint 43) 4 = rauzyPoint 236 := by
    rw [aChild_four, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_zero, Fin.val_two,
      Nat.add_zero, show 3 * 2 = 6 by decide, show 6 + 2 = 8 by decide, hadd1, hadd2]
  refine ⟨hmem, ?_⟩
  rw [hchild, rauzyLength_rauzyPoint, hL8, hL7]
  decide

/-- Counterexample to `L(x_5) ≤ L(b_{3i-6}) + L(b_{3i-1}) + L(b_{3i-2})` at `i = 2` with
`x = rauzyPoint 6 ∈ aLayer 0`: `x_5 = aChild 1 (rauzyPoint 6) 5 = rauzyPoint 43` has length
`43 > 38 = L(b_0) + L(b_5) + L(b_4)`. -/
theorem not_lw7_at_two :
    rauzyPoint 6 ∈ aLayer (0 : ℤ) ∧
      ¬ (rauzyLength (aChild 1 (rauzyPoint 6) 5) ≤
        tribonacciLen 0 + tribonacciLen 5 + tribonacciLen 4) := by
  have hL0 : tribonacciLen 0 = 1 := tribonacciLen_zero
  have hL3 : tribonacciLen 3 = 7 := tribonacciLen_three
  have hL4 : tribonacciLen 4 = 13 := tribonacciLen_four
  have hL5 : tribonacciLen 5 = 24 := tribonacciLen_five
  have hmem : rauzyPoint 6 ∈ aLayer (0 : ℤ) :=
    mem_aLayer_iff_tribonacciLen.mpr
      ⟨6, by rw [show 3 * 0 = 0 by decide, hL0]; decide,
        by rw [show 3 * 0 + 3 = 3 by decide, hL3]; decide, rfl⟩
  have hadd1 : rauzyPoint 6 + rauzyBasePoint 4 = rauzyPoint 19 := by
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 4) (l := 6) (by omega)
    simpa only [rauzyBasePoint_def, hL4, show 13 + 6 = 19 by decide] using h
  have hadd2 : rauzyPoint 19 + rauzyBasePoint 5 = rauzyPoint 43 := by
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 5) (l := 19) (by omega)
    simpa only [rauzyBasePoint_def, hL5, show 24 + 19 = 43 by decide] using h
  have hchild : aChild 1 (rauzyPoint 6) 5 = rauzyPoint 43 := by
    rw [aChild_five, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_one, Fin.val_two,
      show 3 * 1 + 1 = 4 by decide, show 3 * 1 + 2 = 5 by decide, hadd1, hadd2]
  refine ⟨hmem, ?_⟩
  rw [hchild, rauzyLength_rauzyPoint, hL0, hL5, hL4]
  decide

/-- Counterexample to the intermediate length bound `L(x_j) ≤ L(b_{i-1}^(2)) + L(b_i^(0))`
(`0 ≤ j ≤ 9`) at `i = 2`, `j = 9` with `x = rauzyPoint 6 ∈ aLayer 0`:
`x_9 = aChild 1 (rauzyPoint 6) 2 + b_2^(0) = rauzyPoint 70` has length
`70 > 68 = L(b_5) + L(b_6)`. -/
theorem not_xj_bound_at_two :
    rauzyPoint 6 ∈ aLayer (0 : ℤ) ∧
      ¬ (rauzyLength (aChild 1 (rauzyPoint 6) 2 + rauzyLayerBase 2 0) ≤
        tribonacciLen 5 + tribonacciLen 6) := by
  have hL0 : tribonacciLen 0 = 1 := tribonacciLen_zero
  have hL1 : tribonacciLen 1 = 2 := tribonacciLen_one
  have hL2 : tribonacciLen 2 = 4 := tribonacciLen_two
  have hL3 : tribonacciLen 3 = 7 := tribonacciLen_three
  have hL5 : tribonacciLen 5 = 24 := tribonacciLen_five
  have hL6 : tribonacciLen 6 = 44 := tribonacciLen_six
  have hmem : rauzyPoint 6 ∈ aLayer (0 : ℤ) :=
    mem_aLayer_iff_tribonacciLen.mpr
      ⟨6, by rw [show 3 * 0 = 0 by decide, hL0]; decide,
        by rw [show 3 * 0 + 3 = 3 by decide, hL3]; decide, rfl⟩
  have h6 : rauzyPoint 6 = rauzyBasePoint 1 + rauzyBasePoint 2 := by
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 2) (l := 2) (by omega)
    simpa only [rauzyBasePoint_def, hL1, hL2, show 4 + 2 = 6 by decide, add_comm] using h.symm
  have hb5 : rauzyBasePoint 5 = rauzyBasePoint 4 + rauzyBasePoint 3 + rauzyBasePoint 2 :=
    rauzyBasePoint_succ_succ_succ 2
  have hx2_eq : aChild 1 (rauzyPoint 6) 2 = rauzyBasePoint 1 + rauzyBasePoint 5 := by
    rw [aChild_two, rauzyLayerBase_def, rauzyLayerBase_def, Fin.val_zero, Fin.val_one,
      Nat.add_zero, show 3 * 1 = 3 by decide, show 3 + 1 = 4 by decide, h6, hb5]
    abel
  have hx2_26 : aChild 1 (rauzyPoint 6) 2 = rauzyPoint 26 := by
    rw [hx2_eq]
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 5) (l := 2) (by omega)
    simpa only [rauzyBasePoint_def, hL1, hL5, show 24 + 2 = 26 by decide, add_comm] using h
  have hx9_70 : aChild 1 (rauzyPoint 6) 2 + rauzyLayerBase 2 0 = rauzyPoint 70 := by
    rw [hx2_26, rauzyLayerBase_def, Fin.val_zero, Nat.add_zero, show 3 * 2 = 6 by decide]
    have h := rauzyPoint_add_tribonacciLen_of_lt (n := 6) (l := 26) (by omega)
    simpa only [rauzyBasePoint_def, hL6, show 44 + 26 = 70 by decide] using h
  refine ⟨hmem, ?_⟩
  rw [hx9_70, rauzyLength_rauzyPoint, hL5, hL6]
  decide

end SourceErrata

end Papers.arxiv_2308_10213
