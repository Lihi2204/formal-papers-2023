module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Guoce Xin, Yingrui Zhang,
   "Inverting the General Order Sweep Map", arXiv:2307.15357v1, https://arxiv.org/abs/2307.15357v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Multiset.Sum
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Diagrams, General Dyck Paths, and the Order Sweep Map

Core definitions, row-count identities, and Order sweep sorting keys for Ying Wang, Guoce Xin, and
Yingrui Zhang, *"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v1`).

## Main declarations

- `Papers.arxiv_2307_15357.PathDiagram`: a path diagram $T(P, R)$ of size $N$.
- `Papers.arxiv_2307_15357.PathDiagram.redCount`, `blueCount`, `rowCount`, `IsBalanced`,
  `IsIncreasing`, `IsPositiveDiagram`: segment counts and structural predicates on path diagrams.
- `Papers.arxiv_2307_15357.PathDiagram.rowCount_sub_rowCount_pred`: difference of adjacent row
  counts equals starts minus ends at level $j$.
- `Papers.arxiv_2307_15357.ofPath`, `pathType`, `IsFreePath`, `IsDyckPath`, `FreePaths`,
  `DyckPaths`, `minRank`, `minDiagram`: connected paths ending at level $0$, their multiset type,
  general Free/Dyck paths, and minimal positive path diagrams.
- `Papers.arxiv_2307_15357.isBalanced_ofPath`: any path starting and ending at level $0$ is row
  balanced.
- `Papers.arxiv_2307_15357.PermSeq`, `sweep`, `osweep`, `hib`: sequences of permutations
  $\phi = (\phi_1, \phi_2, \dots)$, the classical sweep map, the general Order sweep map, and the
  horizontal shift diagram $\mathrm{HIB}^{\phi_k}(P)$.

## Source correspondence

- `arXiv:2307.15357v1` (`1_OrderSweepGeneral.tex`):
  - Path diagrams, row counts, and Lemma 1 (`\label{l-DifferenceLevelCount}`, lines 161--205).
  - Connected paths, V-paths, minimal diagrams, and Proposition 2 (`\label{p-zero-row-count}`,
    lines 207--228).
  - Sweep map, general Free/Dyck paths, Order sweep map, and $\mathrm{HIB}^{\phi_k}$ decomposition
    (lines 231--328).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. Path Diagrams and Row Counts -/

/-- A path diagram $T(P, R)$ of size $N$, consisting of a path sequence
$P = (b_1, \dots, b_N)$ and a starting rank sequence $R = (r_1, \dots, r_N)$. -/
@[ext]
structure PathDiagram (N : ℕ) where
  /-- Vertical displacement $b_i$ of each arrow $A_i = (1, b_i)$. -/
  path : Fin N → ℤ
  /-- Starting level $r_i$ of each arrow $A_i$ at lattice point $(i, r_i)$. -/
  rank : Fin N → ℤ
  deriving DecidableEq

namespace PathDiagram

variable {N : ℕ}

/-- The end rank $r_i + b_i$ of arrow $A_i$ in a path diagram $T$. -/
def endRank (T : PathDiagram N) (i : Fin N) : ℤ :=
  T.rank i + T.path i

theorem endRank_def (T : PathDiagram N) : T.endRank = fun i ↦ T.rank i + T.path i := by rfl

@[simp]
theorem endRank_apply (T : PathDiagram N) (i : Fin N) : T.endRank i = T.rank i + T.path i := by
  rfl

/-- The V-path $\mathrm{VPath}(T)$ obtained by vertically shifting the arrows of $T$ to form a
connected path. -/
def vpath (T : PathDiagram N) : Fin N → ℤ :=
  T.path

theorem vpath_def (T : PathDiagram N) : T.vpath = T.path := by rfl

@[simp]
theorem vpath_apply (T : PathDiagram N) (i : Fin N) : T.vpath i = T.path i := by rfl

/-- Predicate that arrow $i$ of $T$ contributes a red (upward) segment in row $j$, i.e., between
levels $j$ and $j + 1$ with $b_i > 0$. -/
def HasRedSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) : Prop :=
  T.rank i ≤ j ∧ j < T.endRank i

@[simp]
theorem hasRedSeg_iff (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    T.HasRedSeg i j ↔ T.rank i ≤ j ∧ j < T.rank i + T.path i := by rfl

instance instDecidableHasRedSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    Decidable (T.HasRedSeg i j) :=
  decidable_of_iff _ (T.hasRedSeg_iff i j).symm

/-- Predicate that arrow $i$ of $T$ contributes a blue (downward) segment in row $j$, i.e., between
levels $j$ and $j + 1$ with $b_i < 0$. -/
def HasBlueSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) : Prop :=
  T.endRank i ≤ j ∧ j < T.rank i

@[simp]
theorem hasBlueSeg_iff (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    T.HasBlueSeg i j ↔ T.rank i + T.path i ≤ j ∧ j < T.rank i := by rfl

instance instDecidableHasBlueSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    Decidable (T.HasBlueSeg i j) :=
  decidable_of_iff _ (T.hasBlueSeg_iff i j).symm

/-- Predicate that arrow $i$ has either a red or a blue segment in row $j$. -/
def HasSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) : Prop :=
  T.HasRedSeg i j ∨ T.HasBlueSeg i j

@[simp]
theorem hasSeg_iff (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    T.HasSeg i j ↔ T.HasRedSeg i j ∨ T.HasBlueSeg i j := by rfl

instance instDecidableHasSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    Decidable (T.HasSeg i j) :=
  decidable_of_iff _ (T.hasSeg_iff i j).symm

theorem not_hasRedSeg_and_hasBlueSeg (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    ¬ (T.HasRedSeg i j ∧ T.HasBlueSeg i j) := by
  simp only [hasRedSeg_iff, hasBlueSeg_iff]
  omega

/-- Signed segment contribution of arrow $i$ to row $j$: $+1$ for red, $-1$ for blue, $0$
otherwise. -/
def arrowRowContrib (T : PathDiagram N) (i : Fin N) (j : ℤ) : ℤ :=
  (if T.HasRedSeg i j then 1 else 0) - (if T.HasBlueSeg i j then 1 else 0)

theorem arrowRowContrib_def (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    T.arrowRowContrib i j =
      (if T.HasRedSeg i j then 1 else 0) - (if T.HasBlueSeg i j then 1 else 0) := by rfl

/-- The red segment count $c^r(j)$ of row $j$ in $T$. -/
def redCount (T : PathDiagram N) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ T.HasRedSeg i j).card

theorem redCount_def (T : PathDiagram N) (j : ℤ) :
    T.redCount j = (Finset.univ.filter fun i : Fin N ↦ T.HasRedSeg i j).card := by rfl

/-- The blue segment count $c^b(j)$ of row $j$ in $T$. -/
def blueCount (T : PathDiagram N) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ T.HasBlueSeg i j).card

theorem blueCount_def (T : PathDiagram N) (j : ℤ) :
    T.blueCount j = (Finset.univ.filter fun i : Fin N ↦ T.HasBlueSeg i j).card := by rfl

/-- The signed row count $c(j) = c^r(j) - c^b(j)$ of row $j$ in $T$. -/
def rowCount (T : PathDiagram N) (j : ℤ) : ℤ :=
  (T.redCount j : ℤ) - (T.blueCount j : ℤ)

theorem rowCount_def (T : PathDiagram N) (j : ℤ) :
    T.rowCount j = (T.redCount j : ℤ) - (T.blueCount j : ℤ) := by rfl

/-- Number of arrows starting at level $j$ in $T$. -/
def startCount (T : PathDiagram N) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ T.rank i = j).card

theorem startCount_def (T : PathDiagram N) (j : ℤ) :
    T.startCount j = (Finset.univ.filter fun i : Fin N ↦ T.rank i = j).card := by rfl

/-- Number of arrows ending at level $j$ in $T$. -/
def endCount (T : PathDiagram N) (j : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ T.endRank i = j).card

theorem endCount_def (T : PathDiagram N) (j : ℤ) :
    T.endCount j = (Finset.univ.filter fun i : Fin N ↦ T.endRank i = j).card := by rfl

theorem rowCount_eq_sum_arrowRowContrib (T : PathDiagram N) (j : ℤ) :
    T.rowCount j = ∑ i : Fin N, T.arrowRowContrib i j := by
  simp only [rowCount_def, redCount_def, blueCount_def, arrowRowContrib_def, Finset.sum_sub_distrib,
    Finset.sum_boole]

/-- Single-arrow four-case identity: the difference between row $j$ and row $j - 1$ contributions
of arrow $i$ equals $[r_i = j] - [r_i + b_i = j]$. -/
private lemma arrowRowContrib_sub_pred (T : PathDiagram N) (i : Fin N) (j : ℤ) :
    T.arrowRowContrib i j - T.arrowRowContrib i (j - 1) =
      (if T.rank i = j then 1 else 0) - (if T.endRank i = j then 1 else 0) := by
  simp only [arrowRowContrib_def, hasRedSeg_iff, hasBlueSeg_iff, endRank_apply]
  split_ifs <;> omega

/-- Difference of adjacent row counts equals the number of arrows starting at level $j$ minus the
number of arrows ending at level $j$. -/
theorem rowCount_sub_rowCount_pred (T : PathDiagram N) (j : ℤ) :
    T.rowCount j - T.rowCount (j - 1) = (T.startCount j : ℤ) - (T.endCount j : ℤ) := by
  rw [rowCount_eq_sum_arrowRowContrib, rowCount_eq_sum_arrowRowContrib, ← Finset.sum_sub_distrib]
  simp_rw [arrowRowContrib_sub_pred]
  simp only [Finset.sum_sub_distrib, Finset.sum_boole, startCount_def, endCount_def]

/-- A path diagram $T$ is row balanced if $c(j) = 0$ for every integer $j$. -/
def IsBalanced (T : PathDiagram N) : Prop :=
  ∀ j : ℤ, T.rowCount j = 0

@[simp]
theorem isBalanced_iff (T : PathDiagram N) :
    T.IsBalanced ↔ ∀ j : ℤ, T.rowCount j = 0 := by rfl

/-- In a balanced path diagram, every level $j$ has equally many starting and ending arrows. -/
theorem startCount_eq_endCount_of_isBalanced {T : PathDiagram N} (hbal : T.IsBalanced) (j : ℤ) :
    T.startCount j = T.endCount j := by
  have h := T.rowCount_sub_rowCount_pred j
  rw [hbal j, hbal (j - 1)] at h
  omega

/-- A path diagram $T$ is (weakly) increasing if its starting rank sequence is monotone. -/
def IsIncreasing (T : PathDiagram N) : Prop :=
  Monotone T.rank

@[simp]
theorem isIncreasing_iff (T : PathDiagram N) :
    T.IsIncreasing ↔ Monotone T.rank := by rfl

/-- A path diagram $T$ is positive if it is weakly increasing, all starting ranks are nonnegative,
and all end ranks are nonnegative. (Note: for $N \ge 1$, the paper's convention is that every arrow
starts and ends at level $\ge 0$, as witnessed by the minimal diagram formula
$r_1 = \max\{0,-b_1\}$.) -/
def IsPositiveDiagram (T : PathDiagram N) : Prop :=
  T.IsIncreasing ∧ (∀ i : Fin N, 0 ≤ T.rank i) ∧ (∀ i : Fin N, 0 ≤ T.endRank i)

@[simp]
theorem isPositiveDiagram_iff (T : PathDiagram N) :
    T.IsPositiveDiagram ↔
      T.IsIncreasing ∧ (∀ i : Fin N, 0 ≤ T.rank i) ∧ (∀ i : Fin N, 0 ≤ T.endRank i) := by rfl

/-- Permuting the columns of a path diagram by $\sigma \in \mathfrak{S}_N$ (horizontal shift). -/
def permuteCols (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) : PathDiagram N where
  path := T.path ∘ σ
  rank := T.rank ∘ σ

@[simp]
theorem permuteCols_path (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (T.permuteCols σ).path i = T.path (σ i) := by rfl

@[simp]
theorem permuteCols_rank (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (T.permuteCols σ).rank i = T.rank (σ i) := by rfl

theorem permuteCols_endRank (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (T.permuteCols σ).endRank i = T.endRank (σ i) := by rfl

/-- Horizontal shifting of arrows preserves every row's red segment count. -/
@[simp]
theorem redCount_permuteCols (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) (j : ℤ) :
    (T.permuteCols σ).redCount j = T.redCount j := by
  simp only [redCount_def, hasRedSeg_iff, permuteCols_rank, permuteCols_path]
  exact Finset.card_bij (fun i _ ↦ σ i) (by simp) (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, by simpa using hb, σ.apply_symm_apply b⟩)

/-- Horizontal shifting of arrows preserves every row's blue segment count. -/
@[simp]
theorem blueCount_permuteCols (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) (j : ℤ) :
    (T.permuteCols σ).blueCount j = T.blueCount j := by
  simp only [blueCount_def, hasBlueSeg_iff, permuteCols_rank, permuteCols_path]
  exact Finset.card_bij (fun i _ ↦ σ i) (by simp) (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, by simpa using hb, σ.apply_symm_apply b⟩)

/-- Horizontal shifting of arrows preserves every row count $c(j)$. -/
@[simp]
theorem rowCount_permuteCols (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) (j : ℤ) :
    (T.permuteCols σ).rowCount j = T.rowCount j := by
  simp [rowCount_def]

theorem isBalanced_permuteCols_iff (T : PathDiagram N) (σ : Equiv.Perm (Fin N)) :
    (T.permuteCols σ).IsBalanced ↔ T.IsBalanced := by
  simp [isBalanced_iff]

/-- Outside a finite level bound, every row has zero red and blue segments. -/
theorem hasRedSeg_bounds {T : PathDiagram N} {i : Fin N} {j : ℤ} (h : T.HasRedSeg i j) :
    T.rank i ≤ j ∧ j < T.endRank i := h

theorem hasBlueSeg_bounds {T : PathDiagram N} {i : Fin N} {j : ℤ} (h : T.HasBlueSeg i j) :
    T.endRank i ≤ j ∧ j < T.rank i := h

theorem rowCount_eq_zero_of_lt_bot {T : PathDiagram N} {B : ℤ}
    (hB : ∀ i : Fin N, B ≤ T.rank i ∧ B ≤ T.endRank i) {j : ℤ} (hj : j < B) :
    T.rowCount j = 0 := by
  rw [rowCount_eq_sum_arrowRowContrib]
  apply Finset.sum_eq_zero
  intro i _
  have ⟨h1, h2⟩ := hB i
  simp only [arrowRowContrib_def, hasRedSeg_iff, hasBlueSeg_iff]
  rw [endRank_apply] at h2
  split_ifs <;> omega

theorem rowCount_eq_zero_of_ge_top {T : PathDiagram N} {U : ℤ}
    (hU : ∀ i : Fin N, T.rank i ≤ U ∧ T.endRank i ≤ U) {j : ℤ} (hj : U ≤ j) :
    T.rowCount j = 0 := by
  rw [rowCount_eq_sum_arrowRowContrib]
  apply Finset.sum_eq_zero
  intro i _
  have ⟨h1, h2⟩ := hU i
  simp only [arrowRowContrib_def, hasRedSeg_iff, hasBlueSeg_iff]
  rw [endRank_apply] at h2
  split_ifs <;> omega

/-- Existence of a lower bound below which all row counts of $T$ vanish. -/
theorem exists_bot_bound (T : PathDiagram N) :
    ∃ B : ℤ, ∀ i : Fin N, B ≤ T.rank i ∧ B ≤ T.endRank i := by
  induction N with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let T' : PathDiagram n := ⟨fun i ↦ T.path i.castSucc, fun i ↦ T.rank i.castSucc⟩
    obtain ⟨B', hB'⟩ := ih T'
    refine ⟨min B' (min (T.rank (Fin.last n)) (T.endRank (Fin.last n))), fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · constructor <;> omega
    · have ⟨h1, h2⟩ := hB' k
      change B' ≤ T.rank k.castSucc at h1
      change B' ≤ T.endRank k.castSucc at h2
      constructor <;> omega

/-- Existence of an upper bound above which all row counts of $T$ vanish. -/
theorem exists_top_bound (T : PathDiagram N) :
    ∃ U : ℤ, ∀ i : Fin N, T.rank i ≤ U ∧ T.endRank i ≤ U := by
  induction N with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let T' : PathDiagram n := ⟨fun i ↦ T.path i.castSucc, fun i ↦ T.rank i.castSucc⟩
    obtain ⟨U', hU'⟩ := ih T'
    refine ⟨max U' (max (T.rank (Fin.last n)) (T.endRank (Fin.last n))), fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · constructor <;> omega
    · have ⟨h1, h2⟩ := hU' k
      change T.rank k.castSucc ≤ U' at h1
      change T.endRank k.castSucc ≤ U' at h2
      constructor <;> omega

/-- A path diagram is balanced if and only if at every integer level $j$, the number of starting
arrows equals the number of ending arrows. -/
theorem isBalanced_iff_startCount_eq_endCount (T : PathDiagram N) :
    T.IsBalanced ↔ ∀ j : ℤ, T.startCount j = T.endCount j := by
  refine ⟨fun h j ↦ startCount_eq_endCount_of_isBalanced h j, fun h j ↦ ?_⟩
  obtain ⟨B, hB⟩ := T.exists_bot_bound
  have hstep : ∀ m : ℕ, T.rowCount (B - 1 + m) = 0 := by
    intro m
    induction m with
    | zero =>
      simpa using T.rowCount_eq_zero_of_lt_bot hB (by omega : B - 1 < B)
    | succ k ih =>
      have hdiff := T.rowCount_sub_rowCount_pred (B - 1 + (k + 1 : ℕ))
      have heq : B - 1 + (k + 1 : ℕ) - 1 = B - 1 + (k : ℕ) := by omega
      rw [heq, ih, h (B - 1 + (k + 1 : ℕ)), sub_self, sub_zero] at hdiff
      exact hdiff
  by_cases hj : j < B
  · exact T.rowCount_eq_zero_of_lt_bot hB hj
  · have hm : j = B - 1 + (j - (B - 1)).toNat := by omega
    rw [hm]
    exact hstep (j - (B - 1)).toNat

/-- Summing the row contributions of arrow `i` over an interval `[B, U)` containing both endpoints
recovers `T.path i`. -/
theorem sum_arrowRowContrib_Ico (T : PathDiagram N) (i : Fin N) {B U : ℤ}
    (hB : B ≤ T.rank i ∧ B ≤ T.endRank i) (hU : T.rank i ≤ U ∧ T.endRank i ≤ U) :
    ∑ j ∈ Finset.Ico B U, T.arrowRowContrib i j = T.path i := by
  simp_rw [arrowRowContrib_def]
  rw [Finset.sum_sub_distrib]
  have hB1 : B ≤ T.rank i := hB.1
  have hB2 : B ≤ T.rank i + T.path i := by simpa [endRank_apply] using hB.2
  have hU1 : T.rank i ≤ U := hU.1
  have hU2 : T.rank i + T.path i ≤ U := by simpa [endRank_apply] using hU.2
  have hred : (∑ j ∈ Finset.Ico B U, if T.HasRedSeg i j then (1 : ℤ) else 0) =
      if T.rank i ≤ T.endRank i then T.endRank i - T.rank i else 0 := by
    have hsum : (∑ j ∈ Finset.Ico B U, if T.HasRedSeg i j then (1 : ℤ) else 0) =
        (((Finset.Ico B U).filter fun j ↦ T.HasRedSeg i j).card : ℤ) := by simp
    have hsub : (Finset.Ico B U).filter (fun j ↦ T.HasRedSeg i j) =
        Finset.Ico (T.rank i) (T.endRank i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, hasRedSeg_iff, endRank_apply]
      omega
    rw [hsum, hsub, Int.card_Ico]
    split_ifs <;> omega
  have hblue : (∑ j ∈ Finset.Ico B U, if T.HasBlueSeg i j then (1 : ℤ) else 0) =
      if T.endRank i ≤ T.rank i then T.rank i - T.endRank i else 0 := by
    have hsum : (∑ j ∈ Finset.Ico B U, if T.HasBlueSeg i j then (1 : ℤ) else 0) =
        (((Finset.Ico B U).filter fun j ↦ T.HasBlueSeg i j).card : ℤ) := by simp
    have hsub : (Finset.Ico B U).filter (fun j ↦ T.HasBlueSeg i j) =
        Finset.Ico (T.endRank i) (T.rank i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, hasBlueSeg_iff, endRank_apply]
      omega
    rw [hsum, hsub, Int.card_Ico]
    split_ifs <;> omega
  rw [hred, hblue, endRank_apply]
  split_ifs <;> omega

/-- Summing row counts over an interval `[B, U)` containing all arrow endpoints equals the total
path sum `∑ i, T.path i`. -/
theorem sum_rowCount_Ico (T : PathDiagram N) {B U : ℤ}
    (hB : ∀ i : Fin N, B ≤ T.rank i ∧ B ≤ T.endRank i)
    (hU : ∀ i : Fin N, T.rank i ≤ U ∧ T.endRank i ≤ U) :
    ∑ j ∈ Finset.Ico B U, T.rowCount j = ∑ i : Fin N, T.path i := by
  simp_rw [rowCount_eq_sum_arrowRowContrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact T.sum_arrowRowContrib_Ico i (hB i) (hU i)

end PathDiagram

/-! ### 2. Connected Paths, Multiset Types, Minimal Diagrams, and Proposition 2 -/

/-- Prefix sum $b_1 + \dots + b_k$ (for $0 \le k \le N$) of a path sequence
$P : \mathrm{Fin}\,N \to \mathbb{Z}$. -/
def prefixSum {N : ℕ} (P : Fin N → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), P i

theorem prefixSum_def {N : ℕ} (P : Fin N → ℤ) (k : ℕ) :
    prefixSum P k = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), P i := by rfl

@[simp]
theorem prefixSum_zero {N : ℕ} (P : Fin N → ℤ) : prefixSum P 0 = 0 := by
  simp [prefixSum_def]

theorem prefixSum_succ {N : ℕ} (P : Fin N → ℤ) {k : ℕ} (hk : k < N) :
    prefixSum P (k + 1) = prefixSum P k + P ⟨k, hk⟩ := by
  simp only [prefixSum_def]
  have hfilter : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  · ring
  · simp

@[simp]
theorem prefixSum_length {N : ℕ} (P : Fin N → ℤ) :
    prefixSum P N = ∑ i : Fin N, P i := by
  simp only [prefixSum_def]
  have hfilter : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < N) = Finset.univ := by
    ext i
    simp
  rw [hfilter]

/-- Starting level $b_0 = -(b_1 + \dots + b_N)$ of a connected path $P$ ending at level $0$. -/
def startLevel {N : ℕ} (P : Fin N → ℤ) : ℤ :=
  - ∑ i : Fin N, P i

theorem startLevel_def {N : ℕ} (P : Fin N → ℤ) : startLevel P = - ∑ i : Fin N, P i := by rfl

/-- Starting rank sequence $r_i = b_0 + b_1 + \dots + b_{i-1}$ of a connected path $P$ ending at
level $0$. -/
def pathRank {N : ℕ} (P : Fin N → ℤ) (i : Fin N) : ℤ :=
  startLevel P + prefixSum P i

theorem pathRank_def {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    pathRank P i = startLevel P + prefixSum P i := by rfl

/-- Connected path diagram $T(P, R_P)$ associated to a path $P$ ending at level $0$. -/
def ofPath {N : ℕ} (P : Fin N → ℤ) : PathDiagram N where
  path := P
  rank := pathRank P

@[simp]
theorem ofPath_path {N : ℕ} (P : Fin N → ℤ) : (ofPath P).path = P := by rfl

@[simp]
theorem ofPath_rank {N : ℕ} (P : Fin N → ℤ) : (ofPath P).rank = pathRank P := by rfl

@[simp]
theorem ofPath_vpath {N : ℕ} (P : Fin N → ℤ) : (ofPath P).vpath = P := by rfl

theorem ofPath_endRank {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    (ofPath P).endRank i = startLevel P + prefixSum P ((i : ℕ) + 1) := by
  simp only [PathDiagram.endRank_apply, ofPath_rank, ofPath_path, pathRank_def,
    prefixSum_succ P i.isLt]
  ring

/-- The multiset type $\mathrm{type}(P) = \{b_1, \dots, b_N\}^*$ of a path $P$. -/
def pathType {N : ℕ} (P : Fin N → ℤ) : Multiset ℤ :=
  Finset.univ.val.map P

theorem pathType_def {N : ℕ} (P : Fin N → ℤ) : pathType P = Finset.univ.val.map P := by rfl

@[simp]
theorem card_pathType {N : ℕ} (P : Fin N → ℤ) : (pathType P).card = N := by
  simp [pathType_def]

@[simp]
theorem sum_pathType {N : ℕ} (P : Fin N → ℤ) : (pathType P).sum = ∑ i : Fin N, P i := by
  simp [pathType_def, Finset.sum]

theorem pathType_comp_perm {N : ℕ} (P : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    pathType (P ∘ σ) = pathType P := by
  simp only [pathType_def, ← Multiset.map_map]
  congr 1
  have hbij : Finset.map σ.toEmbedding Finset.univ = Finset.univ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  exact congrArg Finset.val hbij

/-- If a path $P$ starts and ends at level $0$ (i.e. $b_1 + \dots + b_N = 0$), then its connected
path diagram is row balanced. -/
theorem isBalanced_ofPath {N : ℕ} {P : Fin N → ℤ} (hsum : ∑ i : Fin N, P i = 0) :
    (ofPath P).IsBalanced := by
  rw [PathDiagram.isBalanced_iff_startCount_eq_endCount]
  intro j
  cases N with
  | zero => simp [PathDiagram.startCount_def, PathDiagram.endCount_def]
  | succ n =>
    simp only [PathDiagram.startCount_def, PathDiagram.endCount_def]
    let f : Fin (n + 1) → Fin (n + 1) := fun i ↦
      if h : (i : ℕ) + 1 < n + 1 then ⟨(i : ℕ) + 1, h⟩ else ⟨0, Nat.succ_pos n⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by simpa using congrArg Fin.val hab)
      · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
      · exact Fin.ext (by omega)
    have hend_eq : ∀ i : Fin (n + 1), (ofPath P).endRank i = (ofPath P).rank (f i) := by
      intro i
      rw [ofPath_endRank, ofPath_rank, pathRank_def]
      dsimp only [f]
      split_ifs with hi
      · rfl
      · have hi_eq : (i : ℕ) + 1 = n + 1 := by omega
        rw [hi_eq, prefixSum_length, hsum, prefixSum_zero]
    symm
    refine Finset.card_bij (fun i _ ↦ f i) ?_ (fun a _ b _ h ↦ hf_inj h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← hend_eq i]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      by_cases hb0 : (b : ℕ) = 0
      · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hend_eq]
          have hfn : f ⟨n, Nat.lt_succ_self n⟩ = b := by
            ext
            dsimp only [f]
            rw [dite_eq_right (fun h ↦ False.elim (Nat.lt_irrefl _ h))]
            exact hb0.symm
          rw [hfn, hb]
        · ext
          dsimp only [f]
          rw [dite_eq_right (fun h ↦ False.elim (Nat.lt_irrefl _ h))]
          exact hb0.symm
      · refine ⟨⟨(b : ℕ) - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hend_eq]
          have hfb : f ⟨(b : ℕ) - 1, by omega⟩ = b := by
            ext
            dsimp only [f]
            rw [dite_eq_left (by omega)]
            dsimp only
            omega
          rw [hfb, hb]
        · ext
          dsimp only [f]
          rw [dite_eq_left (by omega)]
          dsimp only
          omega

/-- A path $P = (b_1, \dots, b_N)$ is a general Free path if $b_1 + \dots + b_N = 0$. -/
def IsFreePath {N : ℕ} (P : Fin N → ℤ) : Prop :=
  ∑ i : Fin N, P i = 0

@[simp]
theorem isFreePath_iff {N : ℕ} (P : Fin N → ℤ) :
    IsFreePath P ↔ ∑ i : Fin N, P i = 0 := by rfl

/-- A path $P = (b_1, \dots, b_N)$ is a general Dyck path if $b_1 + \dots + b_N = 0$ and all
intermediate starting levels $b_1 + \dots + b_{i-1}$ are nonnegative. -/
def IsDyckPath {N : ℕ} (P : Fin N → ℤ) : Prop :=
  IsFreePath P ∧ ∀ i : Fin N, 0 ≤ prefixSum P i

@[simp]
theorem isDyckPath_iff {N : ℕ} (P : Fin N → ℤ) :
    IsDyckPath P ↔ (∑ i : Fin N, P i = 0) ∧ ∀ i : Fin N, 0 ≤ prefixSum P i := by rfl

theorem IsDyckPath.isFreePath {N : ℕ} {P : Fin N → ℤ} (hP : IsDyckPath P) : IsFreePath P :=
  hP.1

theorem IsDyckPath.sum_eq_zero {N : ℕ} {P : Fin N → ℤ} (hP : IsDyckPath P) :
    ∑ i : Fin N, P i = 0 := by
  rw [← isFreePath_iff]
  exact hP.1

theorem IsDyckPath.prefixSum_nonneg {N : ℕ} {P : Fin N → ℤ} (hP : IsDyckPath P) :
    ∀ k : ℕ, 0 ≤ prefixSum P k := by
  intro k
  by_cases hk : k < N
  · exact hP.2 ⟨k, hk⟩
  · have heq : prefixSum P k = ∑ i : Fin N, P i := by
      simp only [prefixSum_def]
      have hfilter : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) = Finset.univ := by
        ext i; simp; omega
      rw [hfilter]
    rw [heq, hP.sum_eq_zero]

theorem IsDyckPath.pathRank_eq_prefixSum {N : ℕ} {P : Fin N → ℤ} (hP : IsDyckPath P) (i : Fin N) :
    pathRank P i = prefixSum P i := by
  simp [pathRank_def, startLevel_def, hP.sum_eq_zero]

theorem IsDyckPath.pathRank_nonneg {N : ℕ} {P : Fin N → ℤ} (hP : IsDyckPath P) (i : Fin N) :
    0 ≤ pathRank P i := by
  rw [hP.pathRank_eq_prefixSum]
  exact hP.2 i

theorem IsDyckPath.endRank_nonneg {N : ℕ} {P : Fin N → ℤ} (hP : IsDyckPath P) (i : Fin N) :
    0 ≤ (ofPath P).endRank i := by
  rw [ofPath_endRank, startLevel_def, hP.sum_eq_zero, neg_zero, zero_add]
  exact hP.prefixSum_nonneg ((i : ℕ) + 1)

/-- The finite type $\mathcal{F}_M$ of general Free paths of multiset type $M$. -/
abbrev FreePaths (M : Multiset ℤ) : Type :=
  {P : Fin M.card → ℤ // pathType P = M ∧ IsFreePath P}

/-- The finite type $\mathcal{D}_M$ of general Dyck paths of multiset type $M$. -/
abbrev DyckPaths (M : Multiset ℤ) : Type :=
  {P : Fin M.card → ℤ // pathType P = M ∧ IsDyckPath P}

instance instDecidableIsFreePath {N : ℕ} (P : Fin N → ℤ) : Decidable (IsFreePath P) :=
  decidable_of_iff _ (isFreePath_iff P).symm

instance instDecidableIsDyckPath {N : ℕ} (P : Fin N → ℤ) : Decidable (IsDyckPath P) :=
  decidable_of_iff _ (isDyckPath_iff P).symm

/-- Canonical minimal weakly increasing rank sequence $R^{(0)}$ making $T(P, R^{(0)})$ a positive
path diagram: $r_0 = \max(0, -b_0)$ and $r_{i+1} = \max(r_i, -b_{i+1})$. -/
def minRankAux {N : ℕ} (P : Fin N → ℤ) : (k : ℕ) → k < N → ℤ
  | 0, hk => max 0 (- P ⟨0, hk⟩)
  | k + 1, hk => max (minRankAux P k (Nat.lt_of_succ_lt hk)) (- P ⟨k + 1, hk⟩)

/-- Canonical minimal starting rank sequence $R^{(0)}$ for a path sequence $P$. -/
def minRank {N : ℕ} (P : Fin N → ℤ) (i : Fin N) : ℤ :=
  minRankAux P i.1 i.2

theorem minRank_zero {N : ℕ} (P : Fin N → ℤ) (h0 : 0 < N) :
    minRank P ⟨0, h0⟩ = max 0 (- P ⟨0, h0⟩) := by rfl

theorem minRank_succ {N : ℕ} (P : Fin N → ℤ) {k : ℕ} (hk : k + 1 < N) :
    minRank P ⟨k + 1, hk⟩ = max (minRank P ⟨k, Nat.lt_of_succ_lt hk⟩) (- P ⟨k + 1, hk⟩) := by
  rfl

/-- Minimal positive path diagram $T(P, R^{(0)})$ associated to $P$. -/
def minDiagram {N : ℕ} (P : Fin N → ℤ) : PathDiagram N where
  path := P
  rank := minRank P

@[simp]
theorem minDiagram_path {N : ℕ} (P : Fin N → ℤ) : (minDiagram P).path = P := by rfl

@[simp]
theorem minDiagram_rank {N : ℕ} (P : Fin N → ℤ) : (minDiagram P).rank = minRank P := by rfl

theorem minDiagram_isPositive {N : ℕ} (P : Fin N → ℤ) :
    (minDiagram P).IsPositiveDiagram := by
  rw [PathDiagram.isPositiveDiagram_iff, PathDiagram.isIncreasing_iff, minDiagram_rank]
  refine ⟨?_, ?_, ?_⟩
  · cases N with
    | zero => intro a; exact Fin.elim0 a
    | succ n =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      change minRank P ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ minRank P ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      rw [minRank_succ]
      exact le_max_left _ _
  · intro ⟨k, hk⟩
    induction k with
    | zero =>
      rw [minRank_zero]
      exact le_max_left _ _
    | succ m ih =>
      rw [minRank_succ]
      exact le_trans (ih (Nat.lt_of_succ_lt hk)) (le_max_left _ _)
  · intro ⟨k, hk⟩
    simp only [PathDiagram.endRank_apply, minDiagram_rank, minDiagram_path]
    cases k with
    | zero =>
      rw [minRank_zero]
      omega
    | succ m =>
      rw [minRank_succ]
      omega

/-- Every positive path diagram $T(P, R)$ satisfies $R^{(0)} \preceq R$ pointwise. -/
theorem minRank_le_of_isPositiveDiagram {N : ℕ} {P R : Fin N → ℤ}
    (hpos : (PathDiagram.mk P R).IsPositiveDiagram) (i : Fin N) :
    minRank P i ≤ R i := by
  rw [PathDiagram.isPositiveDiagram_iff, PathDiagram.isIncreasing_iff] at hpos
  obtain ⟨hinc, hrank0, hend0⟩ := hpos
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [minRank_zero]
    have h0 : 0 ≤ R ⟨0, hk⟩ := hrank0 ⟨0, hk⟩
    have he := hend0 ⟨0, hk⟩
    simp only [PathDiagram.endRank_apply] at he
    change 0 ≤ R ⟨0, hk⟩ + P ⟨0, hk⟩ at he
    omega
  | succ m ih =>
    rw [minRank_succ]
    have hm : R ⟨m, Nat.lt_of_succ_lt hk⟩ ≤ R ⟨m + 1, hk⟩ :=
      hinc (Fin.mk_le_mk.mpr (Nat.le_succ m))
    have he := hend0 ⟨m + 1, hk⟩
    simp only [PathDiagram.endRank_apply] at he
    change 0 ≤ R ⟨m + 1, hk⟩ + P ⟨m + 1, hk⟩ at he
    have hih := ih (Nat.lt_of_succ_lt hk)
    omega

/-! ### 3. Sweep Map, Order Sweep Map, and Horizontal Shift Decomposition -/

/-- A sequence of permutations $\phi = (\phi_1, \phi_2, \dots)$ with $\phi_k \in \mathfrak{S}_k$
for every $k \in \mathbb{N}$. -/
abbrev PermSeq : Type := ∀ k : ℕ, Equiv.Perm (Fin k)

/-- Inverse sequence $\phi^{-1} = (\phi_1^{-1}, \phi_2^{-1}, \dots)$ of a permutation sequence. -/
def PermSeq.inv (φ : PermSeq) : PermSeq := fun k ↦ (φ k).symm

@[simp]
theorem PermSeq.inv_apply (φ : PermSeq) (k : ℕ) : φ.inv k = (φ k).symm := by rfl

@[simp]
theorem PermSeq.inv_inv (φ : PermSeq) : φ.inv.inv = φ := by
  funext k; rfl

/-- The reversal permutation sequence $\phi_k = k\,(k-1)\,\cdots\,2\,1$, under which the Order sweep
map specializes to the classical sweep map. -/
def revPermSeq : PermSeq := fun _ ↦ Fin.revPerm

@[simp]
theorem revPermSeq_apply (k : ℕ) : revPermSeq k = Fin.revPerm := by rfl

/-- Primary rank group for sweep sorting: nonnegative levels $r \ge 0$ come before negative levels
$r < 0$, and within each group smaller levels come first
($0, 1, \dots, \infty, -\infty, \dots, -1$). -/
def sweepRankGroup (r : ℤ) : ℕ :=
  if 0 ≤ r then 0 else 1

theorem sweepRankGroup_def (r : ℤ) : sweepRankGroup r = if 0 ≤ r then 0 else 1 := by rfl

@[simp]
theorem sweepRankGroup_of_nonneg {r : ℤ} (hr : 0 ≤ r) : sweepRankGroup r = 0 := by
  simp [sweepRankGroup, hr]

@[simp]
theorem sweepRankGroup_of_neg {r : ℤ} (hr : r < 0) : sweepRankGroup r = 1 := by
  simp [sweepRankGroup, not_le.mpr hr]

/-- Set of column indices whose arrow in path $P$ starts at level $0$. -/
def zeroRankSet {N : ℕ} (P : Fin N → ℤ) : Finset (Fin N) :=
  {i : Fin N | pathRank P i = 0}

@[simp]
theorem mem_zeroRankSet {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    i ∈ zeroRankSet P ↔ pathRank P i = 0 := by
  simp [zeroRankSet]

/-- Number $k$ of arrows starting at rank $0$ in path $P$. -/
def zeroRankCard {N : ℕ} (P : Fin N → ℤ) : ℕ :=
  (zeroRankSet P).card

theorem zeroRankCard_def {N : ℕ} (P : Fin N → ℤ) :
    zeroRankCard P = (zeroRankSet P).card := by rfl

/-- Order isomorphism enumerating the rank-$0$ arrow indices of $P$ from left to right. -/
def zeroRankEnum {N : ℕ} (P : Fin N → ℤ) : Fin (zeroRankCard P) ≃o zeroRankSet P :=
  (zeroRankSet P).orderIsoOfFin (zeroRankCard_def P).symm

/-- Injective sorting key for the Order sweep map with permutation sequence $\phi$:
1. Nonnegative starting ranks precede negative starting ranks (`sweepRankGroup`).
2. Within each sign group, starting ranks are ordered increasingly
   ($0, 1, \dots$ then $-\infty, \dots, -1$).
3. At level $0$, if the $k$ arrows starting at level $0$ are $B_1, \dots, B_k$ from left to right,
   the $a$-th output arrow at level $0$ is $B_{\phi_k(a)}$, so arrow $B_m$ receives tie-breaker
   $\phi_k^{-1}(m)$; at every nonzero level, arrows are listed from right to left (`Fin.rev i`). -/
def osweepKey {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) (i : Fin N) : ℕ ×ₗ ℤ ×ₗ ℕ :=
  toLex (sweepRankGroup (pathRank P i),
    toLex (pathRank P i,
      if h0 : pathRank P i = 0 then
        (((φ (zeroRankCard P)).symm
          ((zeroRankEnum P).symm ⟨i, mem_zeroRankSet P i |>.mpr h0⟩)) : ℕ)
      else
        (Fin.rev i : ℕ)))

theorem osweepKey_def {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) (i : Fin N) :
    osweepKey φ P i = toLex (sweepRankGroup (pathRank P i),
      toLex (pathRank P i,
        if h0 : pathRank P i = 0 then
          (((φ (zeroRankCard P)).symm
            ((zeroRankEnum P).symm ⟨i, mem_zeroRankSet P i |>.mpr h0⟩)) : ℕ)
        else
          (Fin.rev i : ℕ))) := by rfl

theorem osweepKey_injective {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    Function.Injective (osweepKey φ P) := by
  intro i j hij
  have hpair := toLex.injective hij
  have h2 := toLex.injective (Prod.mk.inj hpair).2
  obtain ⟨hr, htie⟩ := Prod.mk.inj h2
  by_cases h0 : pathRank P i = 0
  · have hj0 : pathRank P j = 0 := hr ▸ h0
    simp only [h0, hj0, ↓reduceDIte, Fin.val_inj] at htie
    have heq := (φ (zeroRankCard P)).symm.injective htie
    have hsub := (zeroRankEnum P).symm.injective heq
    exact congrArg Subtype.val hsub
  · have hj0 : pathRank P j ≠ 0 := hr ▸ h0
    simp only [h0, hj0, ↓reduceDIte, Fin.val_inj] at htie
    exact Fin.rev_injective htie

/-- Sorting permutation $\sigma \in \mathfrak{S}_N$ of the Order sweep map: $\sigma(a)$ is the
column index in $P$ of the $(a+1)$-th arrow in Order sweep order. -/
def osweepPerm {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) : Equiv.Perm (Fin N) :=
  Tuple.sort (osweepKey φ P)

theorem osweepPerm_def {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    osweepPerm φ P = Tuple.sort (osweepKey φ P) := by rfl

theorem strictMono_osweepKey_comp_osweepPerm {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    StrictMono (osweepKey φ P ∘ osweepPerm φ P) := by
  rw [osweepPerm_def]
  refine (Tuple.monotone_sort (osweepKey φ P)).strictMono_of_injective ?_
  exact (osweepKey_injective φ P).comp (Tuple.sort (osweepKey φ P)).injective

theorem eq_osweepPerm_of_strictMono {N : ℕ} {φ : PermSeq} {P : Fin N → ℤ}
    {σ : Equiv.Perm (Fin N)} (hσ : StrictMono (osweepKey φ P ∘ σ)) :
    σ = osweepPerm φ P := by
  rw [osweepPerm_def, Tuple.eq_sort_iff]
  refine ⟨hσ.monotone, ?_⟩
  rw [Tuple.isStable_iff]
  intro i j hij
  have heq := osweepKey_injective φ P hij
  subst heq
  simp

/-- The Order sweep map $\mathrm{Osweep}^\phi(P)$ on a path $P$ of length $N$. -/
def osweep {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) : Fin N → ℤ :=
  P ∘ osweepPerm φ P

theorem osweep_def {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    osweep φ P = P ∘ osweepPerm φ P := by rfl

@[simp]
theorem osweep_apply {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) (i : Fin N) :
    osweep φ P i = P (osweepPerm φ P i) := by rfl

/-- The classical sweep map $\mathrm{sweep}(P)$, listing nonnegative starting ranks $0, 1, \dots$
then negative starting ranks $-\infty, \dots, -1$, and listing equal-rank arrows from right to
left. -/
def sweepKey {N : ℕ} (P : Fin N → ℤ) (i : Fin N) : ℕ ×ₗ ℤ ×ₗ ℕ :=
  toLex (sweepRankGroup (pathRank P i), toLex (pathRank P i, (Fin.rev i : ℕ)))

theorem sweepKey_def {N : ℕ} (P : Fin N → ℤ) (i : Fin N) :
    sweepKey P i =
      toLex (sweepRankGroup (pathRank P i), toLex (pathRank P i, (Fin.rev i : ℕ))) := by rfl

theorem sweepKey_injective {N : ℕ} (P : Fin N → ℤ) : Function.Injective (sweepKey P) := by
  intro i j hij
  have hpair := toLex.injective hij
  have h2 := toLex.injective (Prod.mk.inj hpair).2
  have htie : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) := (Prod.mk.inj h2).2
  exact Fin.rev_injective (Fin.ext htie)

/-- Sorting permutation of the classical sweep map. -/
def sweepPerm {N : ℕ} (P : Fin N → ℤ) : Equiv.Perm (Fin N) :=
  Tuple.sort (sweepKey P)

theorem sweepPerm_def {N : ℕ} (P : Fin N → ℤ) :
    sweepPerm P = Tuple.sort (sweepKey P) := by rfl

theorem strictMono_sweepKey_comp_sweepPerm {N : ℕ} (P : Fin N → ℤ) :
    StrictMono (sweepKey P ∘ sweepPerm P) := by
  rw [sweepPerm_def]
  refine (Tuple.monotone_sort (sweepKey P)).strictMono_of_injective ?_
  exact (sweepKey_injective P).comp (Tuple.sort (sweepKey P)).injective

theorem eq_sweepPerm_of_strictMono {N : ℕ} {P : Fin N → ℤ} {σ : Equiv.Perm (Fin N)}
    (hσ : StrictMono (sweepKey P ∘ σ)) : σ = sweepPerm P := by
  rw [sweepPerm_def, Tuple.eq_sort_iff]
  refine ⟨hσ.monotone, ?_⟩
  rw [Tuple.isStable_iff]
  intro i j hij
  have heq := sweepKey_injective P hij
  subst heq
  simp

/-- The classical sweep map $\mathrm{sweep}(P)$ on a path $P$ of length $N$. -/
def sweep {N : ℕ} (P : Fin N → ℤ) : Fin N → ℤ :=
  P ∘ sweepPerm P

theorem sweep_def {N : ℕ} (P : Fin N → ℤ) : sweep P = P ∘ sweepPerm P := by rfl

@[simp]
theorem sweep_apply {N : ℕ} (P : Fin N → ℤ) (i : Fin N) : sweep P i = P (sweepPerm P i) := by rfl

/-- When $\phi_k = k\,(k-1)\,\cdots\,2\,1$ (`revPermSeq`) for all $k$, `osweep` reduces to
`sweep`. -/
theorem osweep_revPermSeq_eq_sweep {N : ℕ} (P : Fin N → ℤ) :
    osweep revPermSeq P = sweep P := by
  suffices hperm : osweepPerm revPermSeq P = sweepPerm P by
    simp [osweep_def, sweep_def, hperm]
  refine eq_sweepPerm_of_strictMono ?_
  intro a b hab
  have hos := strictMono_osweepKey_comp_osweepPerm revPermSeq P hab
  simp only [Function.comp_apply, osweepKey, sweepKey, revPermSeq_apply] at hos ⊢
  rcases Prod.Lex.lt_iff.mp hos with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.lt_iff.mpr (Or.inl h1)
  · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, ?_⟩)
    rcases Prod.Lex.lt_iff.mp h2 with hr | ⟨hr, htie⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl hr)
    · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨hr, ?_⟩)
      dsimp only [ofLex_toLex] at hr htie ⊢
      by_cases h0 : pathRank P (osweepPerm revPermSeq P a) = 0
      · have hb0 : pathRank P (osweepPerm revPermSeq P b) = 0 := hr ▸ h0
        simp only [h0, hb0, ↓reduceDIte] at htie
        have hrev_eq : ∀ u : Fin (zeroRankCard P),
            (Fin.revPerm.symm u : ℕ) = (Fin.rev u : ℕ) := fun _ ↦ rfl
        rw [hrev_eq, hrev_eq] at htie
        have hrev_lt :
            (zeroRankEnum P).symm ⟨osweepPerm revPermSeq P b,
              (mem_zeroRankSet P _).mpr hb0⟩ <
            (zeroRankEnum P).symm ⟨osweepPerm revPermSeq P a,
              (mem_zeroRankSet P _).mpr h0⟩ :=
          Fin.rev_lt_rev.mp (Fin.lt_def.mpr htie)
        have hmono_lt := (zeroRankEnum P).strictMono hrev_lt
        rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hmono_lt
        have hval_lt : osweepPerm revPermSeq P b < osweepPerm revPermSeq P a :=
          Subtype.coe_lt_coe.mpr hmono_lt
        exact Fin.lt_def.mp (Fin.rev_lt_rev.mpr hval_lt)
      · have hb0 : pathRank P (osweepPerm revPermSeq P b) ≠ 0 := hr ▸ h0
        simpa [h0, hb0] using htie

/-- Both `osweep` and `sweep` preserve the multiset type of a path. -/
@[simp]
theorem pathType_osweep {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    pathType (osweep φ P) = pathType P :=
  pathType_comp_perm P (osweepPerm φ P)

@[simp]
theorem pathType_sweep {N : ℕ} (P : Fin N → ℤ) :
    pathType (sweep P) = pathType P :=
  pathType_comp_perm P (sweepPerm P)

theorem sum_osweep {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    ∑ i : Fin N, osweep φ P i = ∑ i : Fin N, P i :=
  Equiv.sum_comp (osweepPerm φ P) P

theorem sum_sweep {N : ℕ} (P : Fin N → ℤ) :
    ∑ i : Fin N, sweep P i = ∑ i : Fin N, P i :=
  Equiv.sum_comp (sweepPerm P) P

/-- Horizontal-shift decomposition diagram $\mathrm{HIB}^{\phi_k}(P)$: horizontally shifting the
arrows of `ofPath P` into Order sweep order. -/
def hib {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) : PathDiagram N :=
  (ofPath P).permuteCols (osweepPerm φ P)

theorem hib_def {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    hib φ P = (ofPath P).permuteCols (osweepPerm φ P) := by rfl

@[simp]
theorem vpath_hib {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    (hib φ P).vpath = osweep φ P := by rfl

@[simp]
theorem hib_path {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) :
    (hib φ P).path = osweep φ P := by rfl

@[simp]
theorem hib_rank {N : ℕ} (φ : PermSeq) (P : Fin N → ℤ) (i : Fin N) :
    (hib φ P).rank i = pathRank P (osweepPerm φ P i) := by rfl

/-- For a path $P$ whose starting ranks are all nonnegative, $\mathrm{HIB}^{\phi_k}(P)$ is weakly
increasing. -/
theorem hib_isIncreasing_of_nonneg_rank {N : ℕ} (φ : PermSeq) {P : Fin N → ℤ}
    (hnonneg : ∀ i : Fin N, 0 ≤ pathRank P i) :
    (hib φ P).IsIncreasing := by
  intro a b hab
  simp only [hib_rank]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hos := strictMono_osweepKey_comp_osweepPerm φ P hlt
    simp only [Function.comp_apply, osweepKey, sweepRankGroup_of_nonneg (hnonneg _)] at hos
    rcases Prod.Lex.lt_iff.mp hos with h1 | ⟨_, h2⟩
    · dsimp only [ofLex_toLex] at h1; omega
    · rcases Prod.Lex.lt_iff.mp h2 with hr | ⟨hr, _⟩
      · dsimp only [ofLex_toLex] at hr; exact le_of_lt hr
      · dsimp only [ofLex_toLex] at hr; exact le_of_eq hr

theorem hib_isBalanced_of_isFreePath {N : ℕ} (φ : PermSeq) {P : Fin N → ℤ} (hP : IsFreePath P) :
    (hib φ P).IsBalanced := by
  rw [hib_def, PathDiagram.isBalanced_permuteCols_iff]
  exact isBalanced_ofPath hP

theorem hib_isPositive_of_isDyckPath {N : ℕ} (φ : PermSeq) {D : Fin N → ℤ} (hD : IsDyckPath D) :
    (hib φ D).IsPositiveDiagram := by
  refine ⟨hib_isIncreasing_of_nonneg_rank φ hD.pathRank_nonneg, ?_, ?_⟩
  · intro i
    rw [hib_rank]
    exact hD.pathRank_nonneg (osweepPerm φ D i)
  · intro i
    simpa [hib_def] using hD.endRank_nonneg (osweepPerm φ D i)

/-- Every strictly monotone self-map on `Fin k` is the identity. -/
private lemma strictMono_fin_eq_id {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    g = id := by
  have hge : ∀ n : ℕ, (hn : n < k) → n ≤ (g ⟨n, hn⟩ : ℕ) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 : m ≤ (g ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) := ih (Nat.lt_of_succ_lt hm)
      have h2 : (g ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) < (g ⟨m + 1, hm⟩ : ℕ) :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      omega
  have hle : ∀ d : ℕ, ∀ n : ℕ, (hn : n < k) → k - 1 - n = d → (g ⟨n, hn⟩ : ℕ) ≤ n := by
    intro d
    induction d with
    | zero =>
      intro n hn hd
      have hval : (g ⟨n, hn⟩ : ℕ) < k := (g ⟨n, hn⟩).2
      omega
    | succ d' ih =>
      intro n hn hd
      have hnext : n + 1 < k := by omega
      have h1 : (g ⟨n + 1, hnext⟩ : ℕ) ≤ n + 1 := ih (n + 1) hnext (by omega)
      have h2 : (g ⟨n, hn⟩ : ℕ) < (g ⟨n + 1, hnext⟩ : ℕ) :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      omega
  funext x
  exact Fin.ext (Nat.le_antisymm (hle (k - 1 - x.1) x.1 x.2 rfl) (hge x.1 x.2))

/-- At index $a < k$ (where $k$ is the number of rank-$0$ arrows of a path $D$ with nonnegative
ranks), the arrow selected by `osweepPerm φ D` is the $\phi_k(a)$-th rank-$0$ arrow from left to
right. -/
theorem osweepPerm_apply_lt_zeroRankCard {N : ℕ} (φ : PermSeq) {D : Fin N → ℤ}
    (hD : ∀ i : Fin N, 0 ≤ pathRank D i) {a : Fin N} (ha : (a : ℕ) < zeroRankCard D) :
    osweepPerm φ D a = (zeroRankEnum D (φ (zeroRankCard D) ⟨a, ha⟩)).1 := by
  have hk_le : zeroRankCard D ≤ N := by
    rw [zeroRankCard_def]
    exact (zeroRankSet D).card_le_univ.trans (by simp)
  have hstrict := strictMono_osweepKey_comp_osweepPerm φ D
  let S0 : Finset (Fin N) := Finset.univ.filter (fun x : Fin N ↦ (x : ℕ) < zeroRankCard D)
  have hcard_S0 : S0.card = zeroRankCard D := by
    rw [← Finset.card_range (zeroRankCard D)]
    refine Finset.card_bij (fun x _ ↦ (x : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro x hx
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.mpr hx
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm hk_le⟩, by simp [S0, hm], rfl⟩
  have himage : S0.image (osweepPerm φ D) = zeroRankSet D := by
    apply Finset.eq_of_subset_of_card_le
    · by_contra hnot
      rw [Finset.not_subset] at hnot
      obtain ⟨z, hz_im, hz_not0⟩ := hnot
      obtain ⟨x, hx_S0, rfl⟩ := Finset.mem_image.mp hz_im
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx_S0
      simp only [mem_zeroRankSet] at hz_not0
      have hpos_x : 0 < pathRank D (osweepPerm φ D x) :=
        lt_of_le_of_ne (hD _) (Ne.symm hz_not0)
      let Sx : Finset (Fin N) := Finset.univ.filter (fun y : Fin N ↦ (y : ℕ) < (x : ℕ))
      have hsub : zeroRankSet D ⊆ Sx.image (osweepPerm φ D) := by
        intro w hw
        simp only [mem_zeroRankSet] at hw
        refine Finset.mem_image.mpr ⟨(osweepPerm φ D).symm w, ?_,
          (osweepPerm φ D).apply_symm_apply w⟩
        simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : x ≤ (osweepPerm φ D).symm w := Fin.le_def.mpr (Nat.le_of_not_lt hge)
        have hmono := hib_isIncreasing_of_nonneg_rank φ hD hle
        rw [hib_rank, hib_rank, Equiv.apply_symm_apply] at hmono
        omega
      have hcard_lt : (Sx.image (osweepPerm φ D)).card ≤ (x : ℕ) := by
        calc (Sx.image (osweepPerm φ D)).card
            ≤ Sx.card := Finset.card_image_le
          _ = (x : ℕ) := by
            rw [← Finset.card_range (x : ℕ)]
            refine Finset.card_bij (fun y _ ↦ (y : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
            · intro y hy
              simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exact Finset.mem_range.mpr hy
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨⟨m, lt_trans hm x.2⟩,
                (by simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm), rfl⟩
      have hcard_ge := Finset.card_le_card hsub
      rw [← zeroRankCard_def] at hcard_ge
      omega
    · rw [Finset.card_image_of_injective _ (osweepPerm φ D).injective, hcard_S0, zeroRankCard_def]
  have hmem_σ : ∀ m : Fin (zeroRankCard D),
      osweepPerm φ D ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩ ∈ zeroRankSet D := by
    intro m
    have hm_im : osweepPerm φ D ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩ ∈ S0.image (osweepPerm φ D) :=
      Finset.mem_image.mpr ⟨⟨m.1, lt_of_lt_of_le m.2 hk_le⟩, by simp [S0, m.2], rfl⟩
    rwa [himage] at hm_im
  let g : Fin (zeroRankCard D) → Fin (zeroRankCard D) := fun m ↦
    (φ (zeroRankCard D)).symm
      ((zeroRankEnum D).symm ⟨osweepPerm φ D ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩, hmem_σ m⟩)
  have hg_strict : StrictMono g := by
    intro m₁ m₂ hm
    have hlt_fin :
        (⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩ : Fin N) < ⟨m₂.1, lt_of_lt_of_le m₂.2 hk_le⟩ :=
      Fin.mk_lt_mk.mpr hm
    have hos := hstrict hlt_fin
    have hr1 : pathRank D (osweepPerm φ D ⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩) = 0 :=
      (mem_zeroRankSet D _).mp (hmem_σ m₁)
    have hr2 : pathRank D (osweepPerm φ D ⟨m₂.1, lt_of_lt_of_le m₂.2 hk_le⟩) = 0 :=
      (mem_zeroRankSet D _).mp (hmem_σ m₂)
    simp only [Function.comp_apply, osweepKey] at hos
    rcases Prod.Lex.lt_iff.mp hos with h1 | ⟨_, h2⟩
    · dsimp only [ofLex_toLex] at h1
      rw [hr1, hr2] at h1
      omega
    · rcases Prod.Lex.lt_iff.mp h2 with hr | ⟨_, htie⟩
      · dsimp only [ofLex_toLex] at hr
        omega
      · dsimp only [ofLex_toLex] at htie
        simp only [hr1, hr2, ↓reduceDIte] at htie
        exact Fin.lt_def.mpr htie
  have hg_id := strictMono_fin_eq_id hg_strict
  have hga := congrFun hg_id ⟨a.1, ha⟩
  dsimp only [g, id] at hga
  have happly := congrArg (fun x ↦ (zeroRankEnum D ((φ (zeroRankCard D)) x)).1) hga
  simpa using happly

/-- For any multiset `M`, the collection of general Free paths of type `M` is finite. -/
theorem finite_freePaths (M : Multiset ℤ) : Finite (FreePaths M) := by
  have hinj : Function.Injective (fun P : FreePaths M ↦ fun i : Fin M.card ↦
      (⟨P.1 i, by
        have hmem : P.1 i ∈ pathType P.1 := by
          simp only [pathType_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
          exact ⟨i, rfl⟩
        rw [P.2.1] at hmem
        exact Multiset.mem_toFinset.mpr hmem⟩ : M.toFinset)) := by
    intro P Q hPQ
    ext i
    exact congrArg Subtype.val (congrFun hPQ i)
  exact Finite.of_injective _ hinj

/-- For any multiset `M`, the collection of general Dyck paths of type `M` is finite. -/
theorem finite_dyckPaths (M : Multiset ℤ) : Finite (DyckPaths M) := by
  have hinj : Function.Injective
      (fun P : DyckPaths M ↦ (⟨P.1, P.2.1, P.2.2.isFreePath⟩ : FreePaths M)) := by
    intro P Q hPQ
    ext i
    exact congrFun (congrArg Subtype.val hPQ) i
  have : Finite (FreePaths M) := finite_freePaths M
  exact Finite.of_injective _ hinj

end Papers.arxiv_2307_15357
