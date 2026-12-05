module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import Papers.arxiv_2307_14663.Defs
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid geometry and unweighted unit-disk BFS (`arXiv:2307.14663`, §§5.1, 5.2 optimization grid)

This module formalizes:
1. The planar grid of cell size `c > 0` (standard choice `c = r / √2`), its `5 × 5` neighborhood
   `gridNeighbors` (size 25) and punctured neighborhood `gridNeighborsStrict` (size 24), together
   with the strict same-cell diameter bound `dist_lt_of_same_gridCell` (`dist p q < √2 · c`, hence
   `< r` for `c = r / √2`) and the neighbor-capture lemma `mem_gridNeighbors_of_dist_le`
   (`dist p q ≤ 2 · c → gridCell c q ∈ gridNeighbors (gridCell c p)`).
2. The static planar Voronoi diagram specification `staticVorSpec` (`StateTransitionSpec.ofFn`)
   and the concrete grid-based unit-disk BFS client `unitDiskGridBFS` (`main.tex:918-959`),
   together with the two-consecutive-levels charging proof (`∑_i ∑_τ (n^i_τ + ∑_{τ' ∈ N(τ)} n_{τ'})
   ≤ 49 * n`) and **Theorem 6** (`main.tex:962-965`): `dec_udg_unweighted`, proving exact
   correctness and `O(n log n)` `CostHoare` complexity.
3. The Section 5 optimization-grid lemmas (`main.tex:1221-1246`): `optThreshold_bounds_unweighted`,
   `optThreshold_bounds_weighted`, and `approx_grid_preserves_properties`.

## Main definitions

* `Papers.arxiv_2307_14663.GridCell`, `gridCell`, `gridNeighbors`, `gridNeighborsStrict`,
  `cellPts`: planar grid cells and `5 × 5` neighborhoods.
* `Papers.arxiv_2307_14663.StaticVorOp`, `staticVorSpec`: static planar Voronoi specification.
* `Papers.arxiv_2307_14663.unitDiskGridBFS`: unweighted unit-disk grid BFS decision client.

## Main results

* `Papers.arxiv_2307_14663.dist_lt_of_same_gridCell_std`,
  `mem_gridNeighbors_of_dist_le_std`: exact grid diameter and `5 × 5` neighborhood capture.
* `Papers.arxiv_2307_14663.dec_udg_unweighted`: Theorem 6 (`main.tex:962-965`, `O(n log n)`).
* `Papers.arxiv_2307_14663.optThreshold_bounds_unweighted`,
  `optThreshold_bounds_weighted`, `approx_grid_preserves_properties`: Section 5 optimization grid.
-/

public section

namespace Papers.arxiv_2307_14663

open Cslib.DataStructure Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Planar grid geometry (`main.tex:918-936, 1005-1009`) -/

/-- Integer coordinates `(i, j) ∈ ℤ × ℤ` of a planar grid cell. -/
abbrev GridCell : Type := ℤ × ℤ

/-- Grid cell containing `p : Point2D` in a half-open grid of side length `c > 0`. -/
noncomputable def gridCell (c : ℝ) (p : Point2D) : GridCell :=
  (⌊p 0 / c⌋, ⌊p 1 / c⌋)

/-- Closed `5 × 5` neighborhood `N(τ)` of grid cell `τ` (including `τ` itself,
`main.tex:1006-1008`). -/
def gridNeighbors (τ : GridCell) : Finset GridCell :=
  (Finset.Icc (τ.1 - 2) (τ.1 + 2)) ×ˢ (Finset.Icc (τ.2 - 2) (τ.2 + 2))

/-- Punctured `5 × 5` neighborhood `N(τ) \ {τ}` of size `24` (`main.tex:924-927`). -/
def gridNeighborsStrict (τ : GridCell) : Finset GridCell :=
  (gridNeighbors τ).erase τ

/-- Subset `P_τ` of point indices lying in grid cell `τ`. -/
noncomputable def cellPts {n : ℕ} (P : Fin n → Point2D) (c : ℝ) (τ : GridCell) : Finset (Fin n) :=
  Finset.univ.filter (fun p => gridCell c (P p) = τ)

/-- Membership characterization for `cellPts`. -/
theorem mem_cellPts_iff {n : ℕ} (P : Fin n → Point2D) (c : ℝ) (τ : GridCell) (x : Fin n) :
    x ∈ cellPts P c τ ↔ gridCell c (P x) = τ := by
  simp [cellPts]

/-- `τ ∈ gridNeighbors τ`. -/
theorem mem_gridNeighbors_self (τ : GridCell) : τ ∈ gridNeighbors τ := by
  simp only [gridNeighbors, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Symmetry of `gridNeighbors`. -/
theorem mem_gridNeighbors_symm {τ τ' : GridCell} :
    τ' ∈ gridNeighbors τ ↔ τ ∈ gridNeighbors τ' := by
  simp only [gridNeighbors, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Symmetry of `gridNeighborsStrict`. -/
theorem mem_gridNeighborsStrict_symm {τ τ' : GridCell} :
    τ' ∈ gridNeighborsStrict τ ↔ τ ∈ gridNeighborsStrict τ' := by
  simp only [gridNeighborsStrict, Finset.mem_erase, mem_gridNeighbors_symm, ne_comm]

/-- `gridNeighbors τ` has exact cardinality `25`. -/
theorem card_gridNeighbors (τ : GridCell) : (gridNeighbors τ).card = 25 := by
  simp only [gridNeighbors, Finset.card_product, Int.card_Icc]
  have h1 : (τ.1 + 2 + 1 - (τ.1 - 2)).toNat = 5 := by omega
  have h2 : (τ.2 + 2 + 1 - (τ.2 - 2)).toNat = 5 := by omega
  rw [h1, h2]

/-- `gridNeighborsStrict τ` has exact cardinality `24`. -/
theorem card_gridNeighborsStrict (τ : GridCell) : (gridNeighborsStrict τ).card = 24 := by
  rw [gridNeighborsStrict, Finset.card_erase_of_mem (mem_gridNeighbors_self τ), card_gridNeighbors]

/-- Any two points in the same half-open cell of side `c > 0` lie at Euclidean distance strictly
less than `√2 · c`. -/
theorem dist_lt_of_same_gridCell {c : ℝ} (hc : 0 < c) {p q : Point2D}
    (h : gridCell c p = gridCell c q) : dist p q < Real.sqrt 2 * c := by
  have h0 : ⌊p 0 / c⌋ = ⌊q 0 / c⌋ := congrArg Prod.fst h
  have h1 : ⌊p 1 / c⌋ = ⌊q 1 / c⌋ := congrArg Prod.snd h
  have hcoord : ∀ a b : ℝ, ⌊a / c⌋ = ⌊b / c⌋ → (a - b) ^ 2 < c ^ 2 := by
    intro a b hfl
    have ha1 : (⌊a / c⌋ : ℝ) ≤ a / c := Int.floor_le (a / c)
    have ha2 : a / c < (⌊a / c⌋ : ℝ) + 1 := Int.lt_floor_add_one (a / c)
    have hb1 : (⌊a / c⌋ : ℝ) ≤ b / c := by rw [hfl]; exact Int.floor_le (b / c)
    have hb2 : b / c < (⌊a / c⌋ : ℝ) + 1 := by rw [hfl]; exact Int.lt_floor_add_one (b / c)
    have hdiff1 : -1 < a / c - b / c := by linarith
    have hdiff2 : a / c - b / c < 1 := by linarith
    have hmul1 : -c < a - b := by
      have := (lt_div_iff₀ hc).mp (show -1 < (a - b) / c by linarith [sub_div a b c])
      linarith
    have hmul2 : a - b < c := by
      have := (div_lt_iff₀ hc).mp (show (a - b) / c < 1 by linarith [sub_div a b c])
      linarith
    nlinarith
  have hx := hcoord (p 0) (q 0) h0
  have hy := hcoord (p 1) (q 1) h1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  have hsum : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (Real.sqrt 2 * c) ^ 2 := by
    have hsq2 : (Real.sqrt 2 * c) ^ 2 = 2 * c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsq : Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) <
      Real.sqrt ((Real.sqrt 2 * c) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsum
  rwa [Real.sqrt_sq (by positivity)] at hsq

/-- For standard cell size `r / √2` (`0 < r`), any two points in the same grid cell lie at
Euclidean distance strictly less than `r`. -/
theorem dist_lt_of_same_gridCell_std {r : ℝ} (hr : 0 < r) {p q : Point2D}
    (h : gridCell (r / Real.sqrt 2) p = gridCell (r / Real.sqrt 2) q) : dist p q < r := by
  have hc : 0 < r / Real.sqrt 2 := div_pos hr (Real.sqrt_pos.mpr (by norm_num))
  have hlt := dist_lt_of_same_gridCell hc h
  have heq : Real.sqrt 2 * (r / Real.sqrt 2) = r :=
    mul_div_cancel₀ r (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  rwa [heq] at hlt

/-- Any two points at Euclidean distance `≤ 2 · c` lie in mutually `5 × 5`-neighboring cells of
side `c > 0`. -/
theorem mem_gridNeighbors_of_dist_le {c : ℝ} (hc : 0 < c) {p q : Point2D}
    (h : dist p q ≤ 2 * c) : gridCell c q ∈ gridNeighbors (gridCell c p) := by
  have hcoord : ∀ a b : ℝ, |a - b| ≤ 2 * c →
      ⌊a / c⌋ - 2 ≤ ⌊b / c⌋ ∧ ⌊b / c⌋ ≤ ⌊a / c⌋ + 2 := by
    intro a b hab
    have hab1 : a - b ≤ 2 * c := (abs_le.mp hab).2
    have hab2 : -(2 * c) ≤ a - b := (abs_le.mp hab).1
    have hdiv1 : a / c - b / c ≤ 2 := by
      rw [← sub_div, div_le_iff₀ hc]; linarith
    have hdiv2 : -2 ≤ a / c - b / c := by
      rw [← sub_div, le_div_iff₀ hc]; linarith
    have hfa1 : (⌊a / c⌋ : ℝ) ≤ a / c := Int.floor_le _
    have hfa2 : a / c < (⌊a / c⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hfb1 : (⌊b / c⌋ : ℝ) ≤ b / c := Int.floor_le _
    have hfb2 : b / c < (⌊b / c⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlt_hi : (⌊b / c⌋ : ℝ) < (⌊a / c⌋ : ℝ) + 3 := by linarith
    have hlt_lo : (⌊a / c⌋ : ℝ) < (⌊b / c⌋ : ℝ) + 3 := by linarith
    have hhi_int : ⌊b / c⌋ < ⌊a / c⌋ + 3 := by exact_mod_cast hlt_hi
    have hlo_int : ⌊a / c⌋ < ⌊b / c⌋ + 3 := by exact_mod_cast hlt_lo
    omega
  have hsq_sum : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ (2 * c) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at h
    simp only [Real.dist_eq, sq_abs] at h
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)]
  have hx_abs : |p 0 - q 0| ≤ 2 * c := by
    rw [← Real.sqrt_sq_eq_abs]
    have h1 : (p 0 - q 0) ^ 2 ≤ (2 * c) ^ 2 := by nlinarith [sq_nonneg (p 1 - q 1)]
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
  have hy_abs : |p 1 - q 1| ≤ 2 * c := by
    rw [← Real.sqrt_sq_eq_abs]
    have h1 : (p 1 - q 1) ^ 2 ≤ (2 * c) ^ 2 := by nlinarith [sq_nonneg (p 0 - q 0)]
    exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
  simp only [gridNeighbors, gridCell, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hcoord (p 0) (q 0) hx_abs, hcoord (p 1) (q 1) hy_abs⟩

/-- For standard cell size `r / √2` (`0 < r`), any two points at Euclidean distance `≤ r` lie in
mutually `5 × 5`-neighboring cells. -/
theorem mem_gridNeighbors_of_dist_le_std {r : ℝ} (hr : 0 < r) {p q : Point2D}
    (h : dist p q ≤ r) :
    gridCell (r / Real.sqrt 2) q ∈ gridNeighbors (gridCell (r / Real.sqrt 2) p) := by
  have hc : 0 < r / Real.sqrt 2 := div_pos hr (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2c : r ≤ 2 * (r / Real.sqrt 2) := by
    have hmul : 2 * (r / Real.sqrt 2) = Real.sqrt 2 * r := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      calc 2 * (r / Real.sqrt 2)
          = (Real.sqrt 2 * Real.sqrt 2) * (r / Real.sqrt 2) := by rw [hsq]
        _ = Real.sqrt 2 * (Real.sqrt 2 * (r / Real.sqrt 2)) := by ring
        _ = Real.sqrt 2 * r := by rw [mul_div_cancel₀ r hne]
    rw [hmul]
    nlinarith
  exact mem_gridNeighbors_of_dist_le hc (h.trans h2c)

/-! ### Static planar Voronoi diagram specification (`staticVorSpec`) -/

/-- Operations supported by a static unweighted planar Voronoi diagram (`main.tex:923-933`):
building `Vor(S)` on a finite subset `S ⊆ Fin n` and querying the Euclidean nearest neighbor of
a point `p : Point2D`. -/
inductive StaticVorOp (n : ℕ) where
  /-- Build the static planar Voronoi diagram `Vor(S)` for site subset `S`. -/
  | build (S : Finset (Fin n))
  /-- Query the Euclidean nearest neighbor of `p` in the currently loaded Voronoi diagram. -/
  | query (p : Point2D)

/-- Return type of each `StaticVorOp` operation. -/
@[expose] def StaticVorOp.Result {n : ℕ} : StaticVorOp n → Type
  | .build _ => Unit
  | .query _ => Option (Fin n)

/-- Combinatorial weight of a `StaticVorOp` (`|S|` for `build S`, `1` for `query`), matching
Eq. (eq:icost) (`main.tex:947-950`) up to the `O(log n)` factor. -/
def StaticVorOp.weight {n : ℕ} : StaticVorOp n → ℕ
  | .build S => S.card
  | .query _ => 1

/-- Pure transition function for the static unweighted Voronoi diagram on `P : Fin n → Point2D`. -/
noncomputable def staticVorStep {n : ℕ} (P : Fin n → Point2D) (S : Finset (Fin n)) :
    (o : StaticVorOp n) → Finset (Fin n) × o.Result
  | .build S' => (S', ())
  | .query p => (S, minByFinset S (fun j => dist p (P j)))

/-- Static planar Voronoi `StateTransitionSpec` for `P : Fin n → Point2D`. -/
noncomputable abbrev staticVorSpec {n : ℕ} (P : Fin n → Point2D) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (staticVorStep P)

/-- Functional-transition instance for `staticVorSpec P`. -/
noncomputable instance instHasStepFnStaticVorSpec {n : ℕ} (P : Fin n → Point2D) :
    (staticVorSpec P).HasStepFn (staticVorStep P) :=
  StateTransitionSpec.instHasStepFnOfFn (staticVorStep P) _

/-! ### Grid-based unweighted unit-disk BFS client (`main.tex:920-959`) -/

/-- Query each candidate point `q ∈ qs` in the currently loaded `Vor(S)`, collecting all unreached
points `q ∉ V` whose nearest neighbor in `S` lies within distance `r`. -/
noncomputable def queryVorCandidates {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (V : Finset (Fin n)) :
    List (Fin n) → (staticVorSpec P).Client (Finset (Fin n))
  | [] => .pure ∅
  | q :: rest =>
    .liftBind (.query (P q)) fun ans =>
      (queryVorCandidates P r V rest).bind fun acc =>
        match ans with
        | none => .pure acc
        | some v =>
          @ite _ (q ∉ V ∧ dist (P q) (P v) ≤ r) (Classical.propDecidable _)
            (.pure (insert q acc)) (.pure acc)

/-- Process one active grid cell `τ` at BFS level `i` (`main.tex:923-936`):
builds `Vor(P^i_τ)`, immediately adds `P_τ \ V` (same-cell points), and locates all points of
`P_{τ'}` for `τ' ∈ N(τ) \ {τ}` in `Vor(P^i_τ)`. -/
noncomputable def processActiveCell {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (V P_cur : Finset (Fin n)) (τ : GridCell) :
    (staticVorSpec P).Client (Finset (Fin n)) :=
  let c := r / Real.sqrt 2
  let S_τ := P_cur ∩ cellPts P c τ
  let sameCell := cellPts P c τ \ V
  let nbrPts : List (Fin n) :=
    (gridNeighborsStrict τ).toList.flatMap (fun τ' => (cellPts P c τ').toList)
  .liftBind (.build S_τ) fun _ =>
    (queryVorCandidates P r V nbrPts).bind fun fromNbrs =>
      .pure (sameCell ∪ fromNbrs)

/-- Process all active grid cells of the current BFS level. -/
noncomputable def expandActiveCells {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (V P_cur : Finset (Fin n)) : List GridCell → (staticVorSpec P).Client (Finset (Fin n))
  | [] => .pure ∅
  | τ :: rest =>
    (processActiveCell P r V P_cur τ).bind fun s₁ =>
      (expandActiveCells P r V P_cur rest).bind fun s₂ =>
        .pure (s₁ ∪ s₂)

/-- Run `rem` levels of the grid-based unit-disk BFS starting from reached set `V` and current
frontier `P_cur`, returning `decide (t ∈ V_final)`. -/
noncomputable def gridBFSLoop {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (t : Fin n) :
    ℕ → Finset (Fin n) → Finset (Fin n) → (staticVorSpec P).Client Bool
  | 0, V, _ => .pure (decide (t ∈ V))
  | rem + 1, V, P_cur =>
    let cells := (P_cur.image (fun p => gridCell (r / Real.sqrt 2) (P p))).toList
    (expandActiveCells P r V P_cur cells).bind fun P_next =>
      gridBFSLoop P r t rem (V ∪ P_next) P_next

/-- Full unweighted unit-disk grid BFS decision client (`main.tex:918-965`):
determines whether `(unitDiskGraph P r).edist s t ≤ k` for every `r : ℝ`. -/
noncomputable def unitDiskGridBFS {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (s t : Fin n) (k : ℕ) : (staticVorSpec P).Client Bool :=
  @ite _ (0 < r) (Classical.propDecidable _)
    (gridBFSLoop P r t (min k n) {s} {s})
    (@ite _ (r = 0) (Classical.propDecidable _)
      (.pure (@decide (s = t ∨ (1 ≤ k ∧ P s = P t)) (Classical.propDecidable _)))
      (.pure (decide (s = t))))

/-! ### Exactness and two-consecutive-levels `O(n log n)` charging (`main.tex:940-965`) -/

private theorem queryVorCandidates_spec {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (V S : Finset (Fin n)) :
    ∀ qs : List (Fin n),
      let res := (staticVorSpec P).clientResult S (queryVorCandidates P r V qs)
      let st' := (staticVorSpec P).clientState S (queryVorCandidates P r V qs)
      let hist := (staticVorSpec P).clientHistory S (queryVorCandidates P r V qs)
      st' = S ∧
      (∀ x : Fin n, x ∈ res ↔ x ∈ qs ∧ x ∉ V ∧ ∃ v ∈ S, dist (P x) (P v) ≤ r) ∧
      (hist.map StaticVorOp.weight).sum = qs.length := by
  intro qs
  induction qs with
  | nil =>
    simp [queryVorCandidates, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory]
  | cons q rest ih =>
    rcases ih with ⟨hst, hmem, hwt⟩
    cases hmin : minByFinset S (fun j => dist (P q) (P j)) with
    | none =>
      have hS_empty : S = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      have hrun : (staticVorSpec P).runClient S (queryVorCandidates P r V (q :: rest)) =
          ((staticVorSpec P).clientResult S (queryVorCandidates P r V rest),
            (staticVorSpec P).clientState S (queryVorCandidates P r V rest),
            .query (P q) :: (staticVorSpec P).clientHistory S (queryVorCandidates P r V rest)) := by
        simp only [queryVorCandidates, StateTransitionSpec.runClient, staticVorStep, hmin,
          StateTransitionSpec.runClient_bind]
        simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.clientHistory, List.append_nil]
      refine ⟨?_, ?_, ?_⟩
      · simpa [StateTransitionSpec.clientState, hrun] using hst
      · intro x
        rw [StateTransitionSpec.clientResult, hrun]
        dsimp only
        rw [hmem x]
        simp [hS_empty]
      · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
          StaticVorOp.weight, List.length_cons, hwt]
        omega
    | some v =>
      have hvS : v ∈ S := minByFinset_mem hmin
      have hv_min : ∀ u ∈ S, dist (P q) (P v) ≤ dist (P q) (P u) :=
        fun u hu => minByFinset_le hmin hu
      have hq_iff : (q ∉ V ∧ dist (P q) (P v) ≤ r) ↔
          (q ∉ V ∧ ∃ u ∈ S, dist (P q) (P u) ≤ r) := by
        constructor
        · rintro ⟨hqV, hle⟩; exact ⟨hqV, v, hvS, hle⟩
        · rintro ⟨hqV, u, huS, hle⟩; exact ⟨hqV, (hv_min u huS).trans hle⟩
      by_cases hcond : q ∉ V ∧ dist (P q) (P v) ≤ r
      · rcases hcond with ⟨hqV, hqv⟩
        have hrun : (staticVorSpec P).runClient S (queryVorCandidates P r V (q :: rest)) =
            (insert q ((staticVorSpec P).clientResult S (queryVorCandidates P r V rest)),
              (staticVorSpec P).clientState S (queryVorCandidates P r V rest),
              .query (P q) ::
                (staticVorSpec P).clientHistory S (queryVorCandidates P r V rest)) := by
          simp only [queryVorCandidates, StateTransitionSpec.runClient, staticVorStep, hmin,
            StateTransitionSpec.runClient_bind, hqV, hqv, not_false_eq_true, and_self, ↓reduceIte]
          simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            StateTransitionSpec.clientHistory, List.append_nil]
        refine ⟨?_, ?_, ?_⟩
        · simpa [StateTransitionSpec.clientState, hrun] using hst
        · intro x
          simp only [StateTransitionSpec.clientResult, hrun, Finset.mem_insert, hmem x,
            List.mem_cons]
          constructor
          · rintro (rfl | ⟨hxR, hxV, hxS⟩)
            · exact ⟨Or.inl rfl, hq_iff.mp ⟨hqV, hqv⟩⟩
            · exact ⟨Or.inr hxR, hxV, hxS⟩
          · rintro ⟨rfl | hxR, hxV, hxS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxR, hxV, hxS⟩
        · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
            StaticVorOp.weight, List.length_cons, hwt]
          omega
      · have hrun : (staticVorSpec P).runClient S (queryVorCandidates P r V (q :: rest)) =
            ((staticVorSpec P).clientResult S (queryVorCandidates P r V rest),
              (staticVorSpec P).clientState S (queryVorCandidates P r V rest),
              .query (P q) ::
                (staticVorSpec P).clientHistory S (queryVorCandidates P r V rest)) := by
          simp only [queryVorCandidates, StateTransitionSpec.runClient, staticVorStep, hmin,
            StateTransitionSpec.runClient_bind, hcond, ↓reduceIte]
          simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
            StateTransitionSpec.clientHistory, List.append_nil]
        refine ⟨?_, ?_, ?_⟩
        · simpa [StateTransitionSpec.clientState, hrun] using hst
        · intro x
          simp only [StateTransitionSpec.clientResult, hrun, hmem x, List.mem_cons]
          constructor
          · rintro ⟨hxR, hxV, hxS⟩; exact ⟨Or.inr hxR, hxV, hxS⟩
          · rintro ⟨rfl | hxR, hxV, hxS⟩
            · exact absurd (hq_iff.mpr ⟨hxV, hxS⟩) hcond
            · exact ⟨hxR, hxV, hxS⟩
        · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
            StaticVorOp.weight, List.length_cons, hwt]
          omega

private theorem processActiveCell_spec {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 < r)
    (V P_cur : Finset (Fin n)) (hPV : P_cur ⊆ V) (τ : GridCell)
    (hact : (P_cur ∩ cellPts P (r / Real.sqrt 2) τ).Nonempty) (S : Finset (Fin n)) :
    let c := r / Real.sqrt 2
    let res := (staticVorSpec P).clientResult S (processActiveCell P r V P_cur τ)
    let hist := (staticVorSpec P).clientHistory S (processActiveCell P r V P_cur τ)
    (∀ x : Fin n, x ∈ res ↔
      x ∉ V ∧ ∃ u ∈ P_cur ∩ cellPts P c τ, (unitDiskGraph P r).Adj u x) ∧
    (hist.map StaticVorOp.weight).sum =
      (P_cur ∩ cellPts P c τ).card +
        ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card := by
  set c := r / Real.sqrt 2
  set S_τ := P_cur ∩ cellPts P c τ
  set sameCell := cellPts P c τ \ V
  set nbrPts : List (Fin n) :=
    (gridNeighborsStrict τ).toList.flatMap (fun τ' => (cellPts P c τ').toList)
  obtain ⟨_, hq_mem, hq_wt⟩ := queryVorCandidates_spec P r V S_τ nbrPts
  have hrun : (staticVorSpec P).runClient S (processActiveCell P r V P_cur τ) =
      (sameCell ∪ (staticVorSpec P).clientResult S_τ (queryVorCandidates P r V nbrPts),
        (staticVorSpec P).clientState S_τ (queryVorCandidates P r V nbrPts),
        .build S_τ :: (staticVorSpec P).clientHistory S_τ (queryVorCandidates P r V nbrPts)) := by
    simp only [processActiveCell, StateTransitionSpec.runClient, staticVorStep,
      StateTransitionSpec.runClient_bind]
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory, List.append_nil, c, S_τ, sameCell, nbrPts]
  refine ⟨?_, ?_⟩
  · intro x
    simp only [StateTransitionSpec.clientResult, hrun, Finset.mem_union, Finset.mem_sdiff,
      hq_mem x, sameCell]
    constructor
    · rintro (⟨hxτ, hxV⟩ | ⟨_, hxV, u, huS, hdist⟩)
      · obtain ⟨u, huS⟩ := hact
        have hu_cell : gridCell c (P u) = τ :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp huS).2).2
        have hx_cell : gridCell c (P x) = τ := (Finset.mem_filter.mp hxτ).2
        have hux_ne : u ≠ x := fun h => hxV (h ▸ hPV (Finset.mem_inter.mp huS).1)
        have hdist : dist (P u) (P x) ≤ r :=
          (dist_lt_of_same_gridCell_std hr (hu_cell.trans hx_cell.symm)).le
        exact ⟨hxV, u, huS, (unitDiskGraph_adj_iff P r u x).mpr ⟨hux_ne, hdist⟩⟩
      · have hux_ne : u ≠ x := fun h => hxV (h ▸ hPV (Finset.mem_inter.mp huS).1)
        rw [dist_comm] at hdist
        exact ⟨hxV, u, huS, (unitDiskGraph_adj_iff P r u x).mpr ⟨hux_ne, hdist⟩⟩
    · rintro ⟨hxV, u, huS, hadj⟩
      have hdist : dist (P u) (P x) ≤ r := ((unitDiskGraph_adj_iff P r u x).mp hadj).2
      have hu_cell : gridCell c (P u) = τ :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp huS).2).2
      by_cases hxτ : gridCell c (P x) = τ
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxτ⟩, hxV⟩
      · refine Or.inr ⟨?_, hxV, u, huS, by rwa [dist_comm]⟩
        have hnbr : gridCell c (P x) ∈ gridNeighborsStrict τ := by
          rw [gridNeighborsStrict, Finset.mem_erase]
          refine ⟨hxτ, ?_⟩
          rw [← hu_cell]
          exact mem_gridNeighbors_of_dist_le_std hr hdist
        simp only [nbrPts, List.mem_flatMap, Finset.mem_toList]
        exact ⟨gridCell c (P x), hnbr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · simp only [StateTransitionSpec.clientHistory, hrun, List.map_cons, List.sum_cons,
      StaticVorOp.weight, hq_wt]
    congr 1
    simp only [nbrPts, List.length_flatMap, Finset.length_toList]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl

private theorem expandActiveCells_spec {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 < r)
    (V P_cur : Finset (Fin n)) (hPV : P_cur ⊆ V) :
    ∀ (cells : List GridCell),
      (∀ τ ∈ cells, (P_cur ∩ cellPts P (r / Real.sqrt 2) τ).Nonempty) →
      ∀ (S : Finset (Fin n)),
      let c := r / Real.sqrt 2
      let res := (staticVorSpec P).clientResult S (expandActiveCells P r V P_cur cells)
      let hist := (staticVorSpec P).clientHistory S (expandActiveCells P r V P_cur cells)
      (∀ x : Fin n, x ∈ res ↔
        x ∉ V ∧ ∃ τ ∈ cells, ∃ u ∈ P_cur ∩ cellPts P c τ, (unitDiskGraph P r).Adj u x) ∧
      (hist.map StaticVorOp.weight).sum =
        (cells.map fun τ =>
          (P_cur ∩ cellPts P c τ).card +
            ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card).sum := by
  intro cells
  induction cells with
  | nil =>
    intro _ S
    simp [expandActiveCells, StateTransitionSpec.clientResult, StateTransitionSpec.clientHistory]
  | cons τ rest ih =>
    intro hact S
    obtain ⟨hmem_τ, hwt_τ⟩ := processActiveCell_spec P hr V P_cur hPV τ
      (hact τ List.mem_cons_self) S
    set S₁ := (staticVorSpec P).clientState S (processActiveCell P r V P_cur τ)
    obtain ⟨hmem_r, hwt_r⟩ := ih (fun τ' hτ' => hact τ' (List.mem_cons_of_mem _ hτ')) S₁
    have hrun : (staticVorSpec P).runClient S (expandActiveCells P r V P_cur (τ :: rest)) =
        ((staticVorSpec P).clientResult S (processActiveCell P r V P_cur τ) ∪
            (staticVorSpec P).clientResult S₁ (expandActiveCells P r V P_cur rest),
          (staticVorSpec P).clientState S₁ (expandActiveCells P r V P_cur rest),
          (staticVorSpec P).clientHistory S (processActiveCell P r V P_cur τ) ++
            (staticVorSpec P).clientHistory S₁ (expandActiveCells P r V P_cur rest)) := by
      simp only [expandActiveCells, StateTransitionSpec.runClient_bind,
        StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, List.append_nil, S₁]
    refine ⟨?_, ?_⟩
    · intro x
      simp only [StateTransitionSpec.clientResult, hrun, Finset.mem_union, hmem_τ x, hmem_r x,
        List.mem_cons]
      constructor
      · rintro (⟨hxV, u, hu, hadj⟩ | ⟨hxV, τ', hτ', u, hu, hadj⟩)
        · exact ⟨hxV, τ, Or.inl rfl, u, hu, hadj⟩
        · exact ⟨hxV, τ', Or.inr hτ', u, hu, hadj⟩
      · rintro ⟨hxV, τ', rfl | hτ', u, hu, hadj⟩
        · exact Or.inl ⟨hxV, u, hu, hadj⟩
        · exact Or.inr ⟨hxV, τ', hτ', u, hu, hadj⟩
    · simp only [StateTransitionSpec.clientHistory, hrun, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, hwt_τ, hwt_r]

private theorem edist_le_succ_iff_udg {n : ℕ} (G : SimpleGraph (Fin n)) (s x : Fin n) (d : ℕ) :
    G.edist s x ≤ ((d + 1 : ℕ) : ℕ∞) ↔
      G.edist s x ≤ (d : ℕ∞) ∨ (¬ G.edist s x ≤ (d : ℕ∞) ∧
        ∃ u : Fin n, G.edist s u = (d : ℕ∞) ∧ G.Adj u x) := by
  constructor
  · intro hle
    by_cases hd : G.edist s x ≤ (d : ℕ∞)
    · exact Or.inl hd
    · refine Or.inr ⟨hd, ?_⟩
      obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk G s x (d + 1)).mp hle
      have hlen : p.length = d + 1 := by
        by_contra hne
        exact hd ((edist_le_iff_exists_walk G s x d).mpr ⟨p, by omega⟩)
      cases hr : p.reverse with
      | nil =>
        have : p.length = 0 := by simpa using congrArg SimpleGraph.Walk.length hr
        omega
      | @cons _ u _ hadj q =>
        have hq_len : q.reverse.length = d := by
          have := congrArg SimpleGraph.Walk.length hr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this ⊢
          omega
        have hu_le : G.edist s u ≤ (d : ℕ∞) :=
          (edist_le_iff_exists_walk G s u d).mpr ⟨q.reverse, hq_len.le⟩
        have hu_ge : (d : ℕ∞) ≤ G.edist s u := by
          by_contra hlt
          push Not at hlt
          have hne_top : G.edist s u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hu_le
          lift G.edist s u to ℕ using hne_top with m hm
          have hmd : m < d := by exact_mod_cast hlt
          obtain ⟨q', hq'⟩ := (edist_le_iff_exists_walk G s u m).mp (le_of_eq hm.symm)
          exact hd ((edist_le_iff_exists_walk G s x d).mpr
            ⟨q'.concat hadj.symm, by rw [SimpleGraph.Walk.length_concat]; omega⟩)
        exact ⟨u, le_antisymm hu_le hu_ge, hadj.symm⟩
  · rintro (hd | ⟨_, u, hu, hadj⟩)
    · exact hd.trans (by exact_mod_cast Nat.le_succ d)
    · obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk G s u d).mp (le_of_eq hu)
      exact (edist_le_iff_exists_walk G s x (d + 1)).mpr
        ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

private noncomputable def levelSet {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (s : Fin n)
    (i : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p => (unitDiskGraph P r).edist s p = (i : ℕ∞))

private noncomputable def activeCellsAt {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (s : Fin n)
    (i : ℕ) : Finset GridCell :=
  (levelSet P r s i).image (fun p => gridCell (r / Real.sqrt 2) (P p))

private theorem gridBFSLoop_spec {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 < r) (s t : Fin n) :
    ∀ (rem d : ℕ) (V P_cur S : Finset (Fin n)),
      (∀ x : Fin n, x ∈ V ↔ (unitDiskGraph P r).edist s x ≤ (d : ℕ∞)) →
      P_cur = levelSet P r s d →
      let res := (staticVorSpec P).clientResult S (gridBFSLoop P r t rem V P_cur)
      let hist := (staticVorSpec P).clientHistory S (gridBFSLoop P r t rem V P_cur)
      (res = true ↔ (unitDiskGraph P r).edist s t ≤ ((d + rem : ℕ) : ℕ∞)) ∧
      (hist.map StaticVorOp.weight).sum =
        ∑ i ∈ Finset.Ico d (d + rem),
          ((levelSet P r s i).card +
            ∑ τ ∈ activeCellsAt P r s i,
              ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P (r / Real.sqrt 2) τ').card) := by
  intro rem
  induction rem with
  | zero =>
    intro d V P_cur S hV _
    simp only [gridBFSLoop, StateTransitionSpec.clientResult, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, decide_eq_true_eq, Nat.add_zero, Finset.Ico_self,
      Finset.sum_empty, List.map_nil, List.sum_nil, and_true]
    exact hV t
  | succ rem ih =>
    intro d V P_cur S hV hP
    set c := r / Real.sqrt 2
    have hPV : P_cur ⊆ V := by
      intro x hx
      rw [hP] at hx
      exact (hV x).mpr (le_of_eq (Finset.mem_filter.mp hx).2)
    set cellsFin : Finset GridCell := P_cur.image (fun p => gridCell c (P p))
    have hcells_eq : cellsFin = activeCellsAt P r s d := by
      simp only [cellsFin, activeCellsAt, hP, c]
    have hact : ∀ τ ∈ cellsFin.toList, (P_cur ∩ cellPts P c τ).Nonempty := by
      intro τ hτ
      rw [Finset.mem_toList] at hτ
      obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp hτ
      exact ⟨u, Finset.mem_inter.mpr ⟨huP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    obtain ⟨hmem_exp, hwt_exp⟩ := expandActiveCells_spec P hr V P_cur hPV cellsFin.toList hact S
    set P_next := (staticVorSpec P).clientResult S (expandActiveCells P r V P_cur cellsFin.toList)
    set S₁ := (staticVorSpec P).clientState S (expandActiveCells P r V P_cur cellsFin.toList)
    have hP_next_eq : P_next = levelSet P r s (d + 1) := by
      ext x
      rw [hmem_exp x]
      simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxV, τ, _, u, hu, hadj⟩
        have huL : (unitDiskGraph P r).edist s u = (d : ℕ∞) := by
          have := (Finset.mem_inter.mp hu).1
          rw [hP] at this
          exact (Finset.mem_filter.mp this).2
        have hgt : ¬ (unitDiskGraph P r).edist s x ≤ (d : ℕ∞) := fun h => hxV ((hV x).mpr h)
        have hle : (unitDiskGraph P r).edist s x ≤ ((d + 1 : ℕ) : ℕ∞) :=
          (edist_le_succ_iff_udg (unitDiskGraph P r) s x d).mpr (Or.inr ⟨hgt, u, huL, hadj⟩)
        have hne_top : (unitDiskGraph P r).edist s x ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        lift (unitDiskGraph P r).edist s x to ℕ using hne_top with m hm
        have h1 : m ≤ d + 1 := by exact_mod_cast hle
        have h2 : ¬ m ≤ d := fun h => hgt (by exact_mod_cast h)
        exact_mod_cast (show m = d + 1 by omega)
      · intro heq
        have hle : (unitDiskGraph P r).edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := le_of_eq heq
        have hgt : ¬ (unitDiskGraph P r).edist s x ≤ (d : ℕ∞) := by
          rw [heq]; exact_mod_cast (show ¬ d + 1 ≤ d by omega)
        rcases (edist_le_succ_iff_udg (unitDiskGraph P r) s x d).mp hle with hd | ⟨_, u, hu, hadj⟩
        · exact absurd hd hgt
        · have huP : u ∈ P_cur := by
            rw [hP]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          refine ⟨fun hxV => hgt ((hV x).mp hxV), gridCell c (P u), ?_, u, ?_, hadj⟩
          · rw [Finset.mem_toList]; exact Finset.mem_image_of_mem _ huP
          · exact Finset.mem_inter.mpr ⟨huP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hV' : ∀ x : Fin n,
        x ∈ V ∪ P_next ↔ (unitDiskGraph P r).edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := by
      intro x
      rw [Finset.mem_union, hV x, hP_next_eq, edist_le_succ_iff_udg]
      simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hle | heq)
        · exact Or.inl hle
        · have hle : (unitDiskGraph P r).edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := le_of_eq heq
          exact (edist_le_succ_iff_udg (unitDiskGraph P r) s x d).mp hle
      · intro h
        have hle := (edist_le_succ_iff_udg (unitDiskGraph P r) s x d).mpr h
        by_cases hd : (unitDiskGraph P r).edist s x ≤ (d : ℕ∞)
        · exact Or.inl hd
        · right
          have hne_top : (unitDiskGraph P r).edist s x ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
          lift (unitDiskGraph P r).edist s x to ℕ using hne_top with m hm
          have h1 : m ≤ d + 1 := by exact_mod_cast hle
          have h2 : ¬ m ≤ d := fun h' => hd (by exact_mod_cast h')
          exact_mod_cast (show m = d + 1 by omega)
    obtain ⟨hres_tail, hwt_tail⟩ := ih (d + 1) (V ∪ P_next) P_next S₁ hV' hP_next_eq
    have hrun : (staticVorSpec P).runClient S (gridBFSLoop P r t (rem + 1) V P_cur) =
        ((staticVorSpec P).clientResult S₁ (gridBFSLoop P r t rem (V ∪ P_next) P_next),
          (staticVorSpec P).clientState S₁ (gridBFSLoop P r t rem (V ∪ P_next) P_next),
          (staticVorSpec P).clientHistory S (expandActiveCells P r V P_cur cellsFin.toList) ++
            (staticVorSpec P).clientHistory S₁ (gridBFSLoop P r t rem (V ∪ P_next) P_next)) := by
      simp only [gridBFSLoop, StateTransitionSpec.runClient_bind,
        StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
        StateTransitionSpec.clientHistory, P_next, S₁, cellsFin, c]
    have hpart : ∑ τ ∈ cellsFin, (P_cur ∩ cellPts P c τ).card = (levelSet P r s d).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter, cellPts, Finset.mem_filter,
          Finset.mem_univ, true_and, hP]
        constructor
        · rintro ⟨_, _, hx, _⟩; exact hx
        · intro hx
          exact ⟨gridCell c (P x), by rw [hcells_eq]; exact Finset.mem_image_of_mem _ hx, hx, rfl⟩
      · intro τ₁ _ τ₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
        have h1 : gridCell c (P x) = τ₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).2).2
        have h2 : gridCell c (P x) = τ₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).2).2
        exact h1.symm.trans h2
    have hwt_step : (cellsFin.toList.map fun τ =>
          (P_cur ∩ cellPts P (r / Real.sqrt 2) τ).card +
            ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P (r / Real.sqrt 2) τ').card).sum =
        (levelSet P r s d).card +
          ∑ τ ∈ activeCellsAt P r s d,
            ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card := by
      have hlist_sum : (cellsFin.toList.map fun τ =>
            (P_cur ∩ cellPts P c τ).card +
              ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card).sum =
          ∑ τ ∈ cellsFin,
            ((P_cur ∩ cellPts P c τ).card +
              ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      change (cellsFin.toList.map fun τ =>
          (P_cur ∩ cellPts P c τ).card +
            ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card).sum = _
      rw [hlist_sum, Finset.sum_add_distrib, hpart, hcells_eq]
    refine ⟨?_, ?_⟩
    · simp only [StateTransitionSpec.clientResult, hrun, hres_tail,
        show d + 1 + rem = d + (rem + 1) by omega]
    · simp only [StateTransitionSpec.clientHistory, hrun, List.map_append, List.sum_append,
        hwt_exp, hwt_step, hwt_tail]
      rw [show d + 1 + rem = d + (rem + 1) by omega,
        Finset.sum_eq_sum_Ico_succ_bot (show d < d + (rem + 1) by omega)]

private theorem two_consecutive_levels_active {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 < r)
    (s : Fin n) (τ : GridCell) (N : ℕ) :
    ((Finset.range N).filter (fun i => τ ∈ activeCellsAt P r s i)).card ≤ 2 := by
  classical
  set S := (Finset.range N).filter (fun i => τ ∈ activeCellsAt P r s i)
  by_cases hne : S.Nonempty
  · set m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_act : τ ∈ activeCellsAt P r s m := (Finset.mem_filter.mp hm_mem).2
    obtain ⟨u, huL, huτ⟩ := Finset.mem_image.mp hm_act
    have hu_ed : (unitDiskGraph P r).edist s u = (m : ℕ∞) := (Finset.mem_filter.mp huL).2
    have hsub : S ⊆ {m, m + 1} := by
      intro i hi
      have hm_le_i : m ≤ i := Finset.min'_le S i hi
      have hi_act : τ ∈ activeCellsAt P r s i := (Finset.mem_filter.mp hi).2
      obtain ⟨v, hvL, hvτ⟩ := Finset.mem_image.mp hi_act
      have hv_ed : (unitDiskGraph P r).edist s v = (i : ℕ∞) := (Finset.mem_filter.mp hvL).2
      have hi_le_m1 : i ≤ m + 1 := by
        by_cases huv : u = v
        · subst huv
          have : (i : ℕ∞) = (m : ℕ∞) := hv_ed.symm.trans hu_ed
          have : i = m := by exact_mod_cast this
          omega
        · have hadj : (unitDiskGraph P r).Adj u v :=
            (unitDiskGraph_adj_iff P r u v).mpr
              ⟨huv, (dist_lt_of_same_gridCell_std hr (huτ.trans hvτ.symm)).le⟩
          have hv_le : (unitDiskGraph P r).edist s v ≤ ((m + 1 : ℕ) : ℕ∞) := by
            obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk _ s u m).mp (le_of_eq hu_ed)
            exact (edist_le_iff_exists_walk _ s v (m + 1)).mpr
              ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
          rw [hv_ed] at hv_le
          exact_mod_cast hv_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (by
      have := Finset.card_insert_le m ({m + 1} : Finset ℕ)
      simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem gridBFS_total_weight_le {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 < r)
    (s : Fin n) (N : ℕ) :
    ∑ i ∈ Finset.Ico 0 N,
      ((levelSet P r s i).card +
        ∑ τ ∈ activeCellsAt P r s i,
          ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P (r / Real.sqrt 2) τ').card) ≤ 49 * n := by
  classical
  set c := r / Real.sqrt 2
  rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib]
  have hsum1 : ∑ i ∈ Finset.range N, (levelSet P r s i).card ≤ n := by
    rw [← Finset.card_biUnion]
    · exact (Finset.card_le_univ _).trans (by simp)
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun x hxi hxj => hij ?_
      have h1 : (unitDiskGraph P r).edist s x = (i : ℕ∞) := (Finset.mem_filter.mp hxi).2
      have h2 : (unitDiskGraph P r).edist s x = (j : ℕ∞) := (Finset.mem_filter.mp hxj).2
      exact_mod_cast h1.symm.trans h2
  have hsum2 : ∑ i ∈ Finset.range N,
      ∑ τ ∈ activeCellsAt P r s i,
        ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card ≤ 48 * n := by
    have hinner : ∀ i,
        ∑ τ ∈ activeCellsAt P r s i,
          ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card =
        ∑ q : Fin n,
          ((gridNeighborsStrict (gridCell c (P q))).filter
            (fun τ => τ ∈ activeCellsAt P r s i)).card := by
      intro i
      have h1 : ∀ τ, ∑ τ' ∈ gridNeighborsStrict τ, (cellPts P c τ').card =
          (Finset.univ.filter
            (fun q : Fin n => gridCell c (P q) ∈ gridNeighborsStrict τ)).card := by
        intro τ
        rw [← Finset.card_biUnion]
        · congr 1
          ext q
          simp only [Finset.mem_biUnion, cellPts, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨τ', hτ', hq⟩; rwa [hq]
          · intro hq; exact ⟨gridCell c (P q), hq, rfl⟩
        · intro τ₁ _ τ₂ _ hne
          refine Finset.disjoint_left.mpr fun q h1 h2 => hne ?_
          exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      simp_rw [h1, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext τ
      simp only [Finset.mem_filter, mem_gridNeighborsStrict_symm]
      tauto
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hq_bound : ∀ q : Fin n,
        ∑ i ∈ Finset.range N,
          ((gridNeighborsStrict (gridCell c (P q))).filter
            (fun τ => τ ∈ activeCellsAt P r s i)).card ≤ 48 := by
      intro q
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ τ ∈ gridNeighborsStrict (gridCell c (P q)),
            ∑ i ∈ Finset.range N, (if τ ∈ activeCellsAt P r s i then (1 : ℕ) else 0)
          = ∑ τ ∈ gridNeighborsStrict (gridCell c (P q)),
              ((Finset.range N).filter (fun i => τ ∈ activeCellsAt P r s i)).card := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.card_filter]
        _ ≤ ∑ _τ ∈ gridNeighborsStrict (gridCell c (P q)), 2 :=
            Finset.sum_le_sum fun τ _ => two_consecutive_levels_active P hr s τ N
        _ = 48 := by
            rw [Finset.sum_const, smul_eq_mul, card_gridNeighborsStrict]
    calc ∑ q : Fin n, ∑ i ∈ Finset.range N,
          ((gridNeighborsStrict (gridCell c (P q))).filter
            (fun τ => τ ∈ activeCellsAt P r s i)).card
        ≤ ∑ _q : Fin n, 48 := Finset.sum_le_sum fun q _ => hq_bound q
      _ = 48 * n := by simp [mul_comm]
  omega

private theorem edist_le_min_card_iff_udg {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Fin n) (k : ℕ) :
    G.edist s t ≤ ((min k n : ℕ) : ℕ∞) ↔ G.edist s t ≤ (k : ℕ∞) := by
  constructor
  · intro h; exact h.trans (by exact_mod_cast Nat.min_le_left k n)
  · intro h
    obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk G s t k).mp h
    let q := p.bypass
    have hq_k : q.length ≤ k := (SimpleGraph.Walk.length_bypass_le_length p).trans hp
    have hq_n : q.length ≤ n := by
      have hlen : q.support.length ≤ Fintype.card (Fin n) :=
        p.bypass_isPath.support_nodup.length_le_card
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
      omega
    exact (edist_le_iff_exists_walk G s t (min k n)).mpr ⟨q, le_min hq_k hq_n⟩

/-- Full functional specification of `unitDiskGridBFS`: exact reachability in at most `k` hops
for every `r : ℝ`, and total Voronoi operation weight at most `49 * n`. -/
theorem unitDiskGridBFS_spec {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (s t : Fin n) (k : ℕ) :
    ((staticVorSpec P).clientResult ∅ (unitDiskGridBFS P r s t k) = true ↔
      (unitDiskGraph P r).edist s t ≤ (k : ℕ∞)) ∧
    (((staticVorSpec P).clientHistory ∅ (unitDiskGridBFS P r s t k)).map
      StaticVorOp.weight).sum ≤ 49 * n := by
  by_cases hr : 0 < r
  · simp only [unitDiskGridBFS, hr, ↓reduceIte]
    have hV0 : ∀ x : Fin n, x ∈ ({s} : Finset (Fin n)) ↔
        (unitDiskGraph P r).edist s x ≤ ((0 : ℕ) : ℕ∞) := by
      intro x
      rw [Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
        eq_comm]
    have hP0 : ({s} : Finset (Fin n)) = levelSet P r s 0 := by
      ext x
      simp only [levelSet, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.cast_zero]
      rw [SimpleGraph.edist_eq_zero_iff, eq_comm]
    obtain ⟨hres, hwt⟩ := gridBFSLoop_spec P hr s t (min k n) 0 {s} {s} ∅ hV0 hP0
    simp only [zero_add, edist_le_min_card_iff_udg] at hres
    simp only [zero_add] at hwt
    exact ⟨hres, hwt.le.trans (gridBFS_total_weight_le P hr s (min k n))⟩
  · by_cases hr0 : r = 0
    · subst hr0
      simp only [unitDiskGridBFS, lt_irrefl, ↓reduceIte, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, decide_eq_true_eq,
        List.map_nil, List.sum_nil, Nat.zero_le, and_true]
      constructor
      · rintro (rfl | ⟨hk1, hPst⟩)
        · simp
        · by_cases hst : s = t
          · subst hst; simp
          · have hadj : (unitDiskGraph P 0).Adj s t :=
              (unitDiskGraph_adj_iff P 0 s t).mpr ⟨hst, by simp [hPst]⟩
            exact (edist_le_iff_exists_walk _ s t k).mpr ⟨.cons hadj .nil, by simp [hk1]⟩
      · intro hed
        obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk _ s t k).mp hed
        cases p with
        | nil => exact Or.inl rfl
        | @cons _ v _ hadj q =>
          right
          refine ⟨by simp at hp; omega, ?_⟩
          have hwalk_eq : ∀ {a b : Fin n} (w : (unitDiskGraph P 0).Walk a b), P a = P b := by
            intro a b w
            induction w with
            | nil => rfl
            | @cons x y z hxy _ ih =>
              have hd : dist (P x) (P y) ≤ 0 := ((unitDiskGraph_adj_iff P 0 x y).mp hxy).2
              exact (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).trans ih
          exact hwalk_eq (.cons hadj q)
    · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr) hr0
      simp only [unitDiskGridBFS, hr, hr0, ↓reduceIte, StateTransitionSpec.clientResult,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, decide_eq_true_eq,
        List.map_nil, List.sum_nil, Nat.zero_le, and_true]
      constructor
      · rintro rfl; simp
      · intro hed
        obtain ⟨p, _⟩ := (edist_le_iff_exists_walk _ s t k).mp hed
        cases p with
        | nil => rfl
        | @cons _ v _ hadj _ =>
          have hd : dist (P s) (P v) ≤ r := ((unitDiskGraph_adj_iff P r s v).mp hadj).2
          linarith [dist_nonneg (x := P s) (y := P v)]

/-- **Theorem 6** (`main.tex:962-965`, Section 5.1): Given `P : Fin n → Point2D`, `s`, `t`, `k`,
and `r`, `unitDiskGridBFS P r s t k` determines whether the unweighted shortest path from `s` to
`t` in the unit disk graph `G_r` has at most `k` edges in `O(n log n)` time whenever building a
static Voronoi diagram `Vor(S)` costs `≤ C · |S| · (log₂ n + 1)` and each point location query
costs `≤ C · (log₂ n + 1)`. -/
theorem dec_udg_unweighted (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * (Nat.log 2 n : ℝ)) ∧
      ∀ (n : ℕ) (P : Fin n → Point2D) (r : ℝ) (s t : Fin n) (k : ℕ)
        (charge : Finset (Fin n) → StaticVorOp n → ℕ),
        (∀ st S, charge st (.build S) ≤ C * S.card * (Nat.log 2 n + 1)) →
        (∀ st p, charge st (.query p) ≤ C * (Nat.log 2 n + 1)) →
        (staticVorSpec P).CostHoare charge (· = ∅) (unitDiskGridBFS P r s t k)
          (fun b _ => b = true ↔ (unitDiskGraph P r).edist s t ≤ (k : ℕ∞))
          (fun _ => f n) := by
  let f : ℕ → ℕ := fun n => 49 * n * (C * (Nat.log 2 n + 1))
  refine ⟨f, ?_, ?_, fun n P r s t k charge hbuild hquery => ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a + 1 ≤ Nat.log 2 b + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hab) 1
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 49 hab) (Nat.mul_le_mul_left C hlog)
  · refine IsBigO.of_bound (98 * (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hL2 : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
    have hnat : f n ≤ 98 * C * (n * Nat.log 2 n) := by
      simp only [f]
      calc 49 * n * (C * (Nat.log 2 n + 1))
          ≤ 49 * n * (C * (2 * Nat.log 2 n)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C hL2)
        _ = 98 * C * (n * Nat.log 2 n) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hnat
  · rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
    obtain ⟨hres, hwt⟩ := unitDiskGridBFS_spec P r s t k
    refine ⟨fun st hst => ?_, fun st hst => ?_⟩
    · subst hst
      exact ⟨(staticVorSpec P).validHistory_of_forall_valid (fun _ _ => trivial) _ _, hres⟩
    · subst hst
      let wOp : StaticVorOp n → ℕ := fun o => o.weight * (C * (Nat.log 2 n + 1))
      have hch : ∀ st', ∀ o ∈ (staticVorSpec P).clientHistory ∅ (unitDiskGridBFS P r s t k),
          charge st' o ≤ wOp o := by
        intro st' o _
        cases o with
        | build S =>
          simp only [wOp, StaticVorOp.weight]
          calc charge st' (.build S) ≤ C * S.card * (Nat.log 2 n + 1) := hbuild st' S
            _ = S.card * (C * (Nat.log 2 n + 1)) := by ring
        | query p =>
          simp only [wOp, StaticVorOp.weight, one_mul]
          exact hquery st' p
      have htc := (staticVorSpec P).totalCost_le_sum_map (s := ∅) charge wOp hch
      have hmap : (((staticVorSpec P).clientHistory ∅ (unitDiskGridBFS P r s t k)).map wOp).sum =
          (((staticVorSpec P).clientHistory ∅ (unitDiskGridBFS P r s t k)).map
            StaticVorOp.weight).sum * (C * (Nat.log 2 n + 1)) := by
        induction ((staticVorSpec P).clientHistory ∅ (unitDiskGridBFS P r s t k)) with
        | nil => simp
        | cons o os ih =>
          simp only [List.map_cons, List.sum_cons, ih, wOp]
          ring
      rw [hmap] at htc
      exact htc.trans (Nat.mul_le_mul_right _ hwt)

/-! ### Section 5 optimization-grid bounds (`main.tex:1221-1246`) -/

/-- Unweighted optimal threshold bounds (`main.tex:1227`):
if `1 ≤ k`, `0 ≤ rStar`, `(unitDiskGraph P rStar).edist s t ≤ k`, and `rStar` is minimal feasible,
then `‖P t - P s‖ / k ≤ rStar ≤ ‖P t - P s‖`. -/
theorem optThreshold_bounds_unweighted {n : ℕ} (P : Fin n → Point2D) (s t : Fin n) {k : ℕ}
    (hk : 1 ≤ k) {rStar : ℝ} (hr0 : 0 ≤ rStar)
    (hfeas : (unitDiskGraph P rStar).edist s t ≤ (k : ℕ∞))
    (hmin : ∀ r : ℝ, 0 ≤ r → (unitDiskGraph P r).edist s t ≤ (k : ℕ∞) → rStar ≤ r) :
    dist (P s) (P t) / (k : ℝ) ≤ rStar ∧ rStar ≤ dist (P s) (P t) := by
  constructor
  · obtain ⟨p, hp⟩ := (edist_le_iff_exists_walk _ s t k).mp hfeas
    have htri : ∀ {a b : Fin n} (w : (unitDiskGraph P rStar).Walk a b),
        dist (P a) (P b) ≤ (w.length : ℝ) * rStar := by
      intro a b w
      induction w with
      | nil => simp
      | @cons x y z hxy q ih =>
        have hd : dist (P x) (P y) ≤ rStar := ((unitDiskGraph_adj_iff P rStar x y).mp hxy).2
        have hlen : ((SimpleGraph.Walk.cons hxy q).length : ℝ) = (q.length : ℝ) + 1 := by
          simp [SimpleGraph.Walk.length_cons]
        rw [hlen]
        linarith [dist_triangle (P x) (P y) (P z)]
    have h1 := htri p
    have hpk : (p.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
    have h2 : dist (P s) (P t) ≤ (k : ℝ) * rStar :=
      h1.trans (mul_le_mul_of_nonneg_right hpk hr0)
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)), mul_comm]
  · refine hmin (dist (P s) (P t)) dist_nonneg ?_
    by_cases hst : s = t
    · subst hst; simp
    · have hadj : (unitDiskGraph P (dist (P s) (P t))).Adj s t :=
        (unitDiskGraph_adj_iff P _ s t).mpr ⟨hst, le_rfl⟩
      exact (edist_le_iff_exists_walk _ s t k).mpr ⟨.cons hadj .nil, by simp [hk]⟩

/-- Weighted optimal threshold bounds (`main.tex:1228-1230`):
if `0 ≤ rStar`, `(unitDiskGraph P rStar).Reachable s t`, `‖P t - P s‖ ≤ wBound`, and `rStar` is
minimal feasible, then `‖P t - P s‖ / n ≤ rStar ≤ ‖P t - P s‖`. -/
theorem optThreshold_bounds_weighted {n : ℕ} (P : Fin n → Point2D) (s t : Fin n) {wBound : ℝ≥0}
    {rStar : ℝ} (hr0 : 0 ≤ rStar) (hreach : (unitDiskGraph P rStar).Reachable s t)
    (hw : dist (P s) (P t) ≤ (wBound : ℝ))
    (hmin : ∀ r : ℝ, 0 ≤ r →
      optDist (unitDiskGraph P r) (pointWeightNN P) s t ≤ (wBound : ℝ≥0∞) → rStar ≤ r) :
    dist (P s) (P t) / (n : ℝ) ≤ rStar ∧ rStar ≤ dist (P s) (P t) := by
  constructor
  · obtain ⟨p₀⟩ := hreach
    let p := p₀.bypass
    have hlen_n : p.length ≤ n := by
      have hlen : p.support.length ≤ Fintype.card (Fin n) :=
        p₀.bypass_isPath.support_nodup.length_le_card
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
      omega
    have htri : ∀ {a b : Fin n} (w : (unitDiskGraph P rStar).Walk a b),
        dist (P a) (P b) ≤ (w.length : ℝ) * rStar := by
      intro a b w
      induction w with
      | nil => simp
      | @cons x y z hxy q ih =>
        have hd : dist (P x) (P y) ≤ rStar := ((unitDiskGraph_adj_iff P rStar x y).mp hxy).2
        have hlen : ((SimpleGraph.Walk.cons hxy q).length : ℝ) = (q.length : ℝ) + 1 := by
          simp [SimpleGraph.Walk.length_cons]
        rw [hlen]
        linarith [dist_triangle (P x) (P y) (P z)]
    have h1 := htri p
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := Nat.pos_of_ne_zero (Fin.pos s).ne'
      exact_mod_cast this
    have hpn : (p.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_n
    have h2 : dist (P s) (P t) ≤ (n : ℝ) * rStar :=
      h1.trans (mul_le_mul_of_nonneg_right hpn hr0)
    rwa [div_le_iff₀ hn_pos, mul_comm]
  · refine hmin (dist (P s) (P t)) dist_nonneg ?_
    by_cases hst : s = t
    · subst hst; simp [optDist_self]
    · have hadj : (unitDiskGraph P (dist (P s) (P t))).Adj s t :=
        (unitDiskGraph_adj_iff P _ s t).mpr ⟨hst, le_rfl⟩
      have h1 := optDist_le_walkWeight (pointWeightNN P) (SimpleGraph.Walk.cons hadj .nil)
      refine h1.trans ?_
      rw [walkWeight_cons, walkWeight_nil, add_zero, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        coe_pointWeightNN]
      exact hw

/-- Approximation-grid invariance (`main.tex:1239-1244`): if `0 < r_j`, `0 < ε ≤ √2 - 1`, and
`r_j ≤ rStar < (1 + ε) · r_j`, then the grid of fixed cell size `c = r_j / √2` (independent of
the unknown `rStar`) preserves both grid properties for `G_{rStar}`:
1. points in the same cell lie at distance `< r_j ≤ rStar`;
2. points at distance `≤ rStar` lie in mutually `5 × 5`-neighboring cells. -/
theorem approx_grid_preserves_properties {r_j rStar ε : ℝ}
    (hrj : 0 < r_j) (hε_le : ε ≤ Real.sqrt 2 - 1)
    (hlo : r_j ≤ rStar) (hhi : rStar < (1 + ε) * r_j) :
    let c := r_j / Real.sqrt 2
    (∀ p q : Point2D, gridCell c p = gridCell c q → dist p q < rStar) ∧
    (∀ p q : Point2D, dist p q ≤ rStar → gridCell c q ∈ gridNeighbors (gridCell c p)) := by
  intro c
  have hc : 0 < c := div_pos hrj (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨fun p q hsame => (dist_lt_of_same_gridCell_std hrj hsame).trans_le hlo,
    fun p q hdist => ?_⟩
  have h2c : rStar ≤ 2 * c := by
    have hmul : 2 * c = Real.sqrt 2 * r_j := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      dsimp only [c]
      calc 2 * (r_j / Real.sqrt 2)
          = (Real.sqrt 2 * Real.sqrt 2) * (r_j / Real.sqrt 2) := by rw [hsq]
        _ = Real.sqrt 2 * (Real.sqrt 2 * (r_j / Real.sqrt 2)) := by ring
        _ = Real.sqrt 2 * r_j := by rw [mul_div_cancel₀ r_j hne]
    rw [hmul]
    nlinarith
  exact mem_gridNeighbors_of_dist_le hc (hdist.trans h2c)

end Papers.arxiv_2307_14663
