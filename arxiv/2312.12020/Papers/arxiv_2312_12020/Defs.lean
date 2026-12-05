module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. M. Danish Lohani, Ashutosh Tiwari, Mohd
   Shoaib Khan, "Spatial Metric Space for Pattern Recognition Problems", arXiv:2312.12020,
   https://arxiv.org/abs/2312.12020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12020/README.md.
-/

public import PaperLib.Analysis.SequenceSpace.DoubleSequenceBV.Banach
public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Distance
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Basic Notations, Bounded Variation, Double Sequences, and AIFSs (`arXiv:2312.12020`, Section 2)

This module formalizes the notations and foundational definitions from Section 2 of Q. M. Danish
Lohani, Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial Metric Space for Pattern Recognition
Problems* (`arXiv:2312.12020`, CC0 1.0):

1. **Sequence carriers** (`DoubleSeq`, `PairSeq`): real-valued double sequences `ℕ × ℕ → ℝ` and
   two-dimensional real-valued sequences `ℕ → ℝ × ℝ`.
2. **Interval partitions and absolutely summable variation** (`Partition`, `absTotalVariation`,
   `IsBoundedAbsVariation`): strict finite partitions `c = y₀ < y₁ < ⋯ < yₖ = d` of `[c, d]`,
   the anchored variation functional `|g(y₁)| + ∑_{i=2}^k |g(yᵢ) - g(yᵢ₋₁)|`, concrete bounded and
   unbounded variation witnesses (`isBoundedAbsVariation_const`,
   `not_isBoundedAbsVariation_alternating`), and exact equivalence with Mathlib's
   `BoundedVariationOn g (Set.Icc c d)` (`isBoundedAbsVariation_iff_boundedVariationOn`).
3. **Banach space `bv₁₁` of double sequences** (`DoubleSequenceBV.BV11`,
   `bv11Metric_eq_tsum_delta11`): series representation of the `Δ₁₁`-bounded-variation metric on
   real double sequences.
4. **Two-dimensional AIFS sequences and axiomatic distance/similarity measures** (`toPairSeq`,
   `toPairSeq_injective`, `range_toPairSeq`, `IntuitionisticFuzzy.AIFS`,
   `IntuitionisticFuzzy.IsAIFSDistance`, `IntuitionisticFuzzy.IsAIFSSimilarity`,
   `IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff`).

## Main declarations

- `Papers.arxiv_2312_12020.DoubleSeq`, `Papers.arxiv_2312_12020.PairSeq`.
- `Papers.arxiv_2312_12020.Partition`, `Papers.arxiv_2312_12020.Partition.le`,
  `Papers.arxiv_2312_12020.Partition.points_mem_Icc`, `Papers.arxiv_2312_12020.Partition.pos_k`,
  `Papers.arxiv_2312_12020.Partition.midpoint`.
- `Papers.arxiv_2312_12020.absTotalVariation`,
  `Papers.arxiv_2312_12020.absTotalVariation_def`,
  `Papers.arxiv_2312_12020.absTotalVariation_of_k_pos`,
  `Papers.arxiv_2312_12020.absTotalVariation_nonneg`.
- `Papers.arxiv_2312_12020.IsBoundedAbsVariation`,
  `Papers.arxiv_2312_12020.isBoundedAbsVariation_iff`,
  `Papers.arxiv_2312_12020.isBoundedAbsVariation_const`,
  `Papers.arxiv_2312_12020.not_isBoundedAbsVariation_alternating`,
  `Papers.arxiv_2312_12020.isBoundedAbsVariation_of_boundedVariationOn`,
  `Papers.arxiv_2312_12020.boundedVariationOn_of_isBoundedAbsVariation`,
  `Papers.arxiv_2312_12020.isBoundedAbsVariation_iff_boundedVariationOn`.
- `Papers.arxiv_2312_12020.bv11Metric_eq_tsum_delta11`.
- `Papers.arxiv_2312_12020.toPairSeq`, `Papers.arxiv_2312_12020.toPairSeq_apply`,
  `Papers.arxiv_2312_12020.toPairSeq_injective`, `Papers.arxiv_2312_12020.toPairSeq_eq_iff`,
  `Papers.arxiv_2312_12020.range_toPairSeq`.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{nota}` (Table of notations) and real-valued double sequences:
  `Papers.arxiv_2312_12020.DoubleSeq`, `Papers.arxiv_2312_12020.PairSeq`.
- Interval partitions and absolutely summable bounded variation on `[c, d]`:
  `Papers.arxiv_2312_12020.Partition`, `Papers.arxiv_2312_12020.Partition.pos_k`,
  `Papers.arxiv_2312_12020.Partition.midpoint`, `Papers.arxiv_2312_12020.absTotalVariation`,
  `Papers.arxiv_2312_12020.IsBoundedAbsVariation`,
  `Papers.arxiv_2312_12020.isBoundedAbsVariation_iff_boundedVariationOn`.
- `\label{ab}` (metric space of double sequences of absolutely summable bounded variation):
  `DoubleSequenceBV.HasAbsSummableBV`, `DoubleSequenceBV.BV11`,
  `Papers.arxiv_2312_12020.bv11Metric_eq_tsum_delta11`.
- Atanassov intuitionistic fuzzy sets, two-dimensional AIFS sequences, and distance/similarity
  duality: `IntuitionisticFuzzy.AIFS`, `IntuitionisticFuzzy.AIFS.mem_add_nonMem_add_hesitancy`,
  `Papers.arxiv_2312_12020.toPairSeq`, `Papers.arxiv_2312_12020.toPairSeq_injective`,
  `Papers.arxiv_2312_12020.range_toPairSeq`, `IntuitionisticFuzzy.IsAIFSDistance`,
  `IntuitionisticFuzzy.IsAIFSSimilarity`, `IntuitionisticFuzzy.isAIFSSimilarity_one_sub_iff`.

## Formalization Notes

None in Section 2 (note only the standard formalization convention that indexing in Lean starts at
`0 : ℕ`, with zero-boundary padding handled by `DoubleSequenceBV.zeroPad`, and that AIFS distance
axioms use inclusion monotonicity rather than the triangle inequality; both predicates are kept
explicit via `IntuitionisticFuzzy.IsAIFSDistance` and `IntuitionisticFuzzy.IsBoundedMetric`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

/-! ### 1. Real Double Sequences and Two-Dimensional Sequences -/

/-- The type `Ω` of real-valued double sequences indexed by `ℕ × ℕ`. -/
abbrev DoubleSeq := ℕ × ℕ → ℝ

/-- The type `Ω̲` of two-dimensional real-valued sequences indexed by `ℕ`. -/
abbrev PairSeq := ℕ → ℝ × ℝ

/-! ### 2. Strict Interval Partitions -/

/-- A strict finite partition `c = y₀ < y₁ < ⋯ < yₖ = d` of the closed interval `[c, d]`. -/
@[ext]
structure Partition (c d : ℝ) where
  /-- The number `k` of subintervals (so the partition has `k + 1` points). -/
  k : ℕ
  /-- The `k + 1` partition points indexed by `Fin (k + 1)`. -/
  points : Fin (k + 1) → ℝ
  /-- Strict monotonicity `y₀ < y₁ < ⋯ < yₖ` of the partition points. -/
  strictMono : StrictMono points
  /-- The initial point `y₀` equals the left endpoint `c`. -/
  left_eq : points 0 = c
  /-- The terminal point `yₖ` equals the right endpoint `d`. -/
  right_eq : points (Fin.last k) = d

namespace Partition

/-- Any interval `[c, d]` admitting a `Partition c d` satisfies `c ≤ d`. -/
theorem le {c d : ℝ} (P : Partition c d) : c ≤ d :=
  calc
    c = P.points 0 := P.left_eq.symm
    _ ≤ P.points (Fin.last P.k) := P.strictMono.monotone (Fin.zero_le _)
    _ = d := P.right_eq

/-- Every point of a `Partition c d` lies in `Set.Icc c d`. -/
theorem points_mem_Icc {c d : ℝ} (P : Partition c d) (i : Fin (P.k + 1)) :
    P.points i ∈ Set.Icc c d :=
  ⟨P.left_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
    (P.strictMono.monotone (Fin.le_last i)).trans P.right_eq.le⟩

/-- Every partition of a non-degenerate interval `c < d` has at least one subinterval
(`0 < P.k`). -/
theorem pos_k {c d : ℝ} (hcd : c < d) (P : Partition c d) : 0 < P.k := by
  by_contra h
  have hk : P.k = 0 := Nat.eq_zero_of_not_pos h
  have h0 : (0 : Fin (P.k + 1)) = Fin.last P.k := by
    ext
    simp [hk]
  have hcd_eq : c = d :=
    P.left_eq.symm.trans ((congr_arg P.points h0).trans P.right_eq)
  exact hcd.ne hcd_eq

/-- Any partition of a singleton interval `[c, c]` has `k = 0`. -/
theorem k_eq_zero_of_eq {c : ℝ} (P : Partition c c) : P.k = 0 := by
  by_contra hk
  have hlt : (0 : Fin (P.k + 1)) < Fin.last P.k := by
    rw [Fin.lt_def]
    exact Nat.pos_of_ne_zero hk
  have hstrict := P.strictMono hlt
  have hcc : c < c := P.left_eq.symm.trans_lt (hstrict.trans_eq P.right_eq)
  exact lt_irrefl c hcc

/-- Canonical three-point partition `c < (c + d) / 2 < d` of `[c, d]` with `k = 2`. -/
noncomputable def midpoint (c d : ℝ) (hcd : c < d) : Partition c d where
  k := 2
  points
    | ⟨0, _⟩ => c
    | ⟨1, _⟩ => (c + d) / 2
    | ⟨_ + 2, _⟩ => d
  strictMono := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    match i, j with
    | 0, 1 => dsimp; linarith
    | 0, _ + 2 => dsimp; linarith
    | 1, _ + 2 => dsimp; linarith
    | _ + 2, _ + 2 => omega
  left_eq := rfl
  right_eq := rfl

/-- The canonical midpoint partition has `k = 2` subintervals. -/
@[simp, grind =]
lemma midpoint_k (c d : ℝ) (hcd : c < d) : (midpoint c d hcd).k = 2 := rfl

/-- The initial point of `Partition.midpoint` is `c`. -/
@[simp, grind =]
lemma midpoint_points_zero (c d : ℝ) (hcd : c < d) : (midpoint c d hcd).points 0 = c := rfl

/-- The middle point of `Partition.midpoint` is `(c + d) / 2`. -/
@[simp, grind =]
lemma midpoint_points_one (c d : ℝ) (hcd : c < d) :
    (midpoint c d hcd).points 1 = (c + d) / 2 := rfl

/-- The terminal point of `Partition.midpoint` is `d`. -/
@[simp, grind =]
lemma midpoint_points_two (c d : ℝ) (hcd : c < d) : (midpoint c d hcd).points 2 = d := rfl

end Partition

/-! ### 3. Absolutely Summable Total Variation and Bounded Variation on `[c, d]` -/

/-- The anchored total variation `V_abs(g)` of `g : ℝ → ℝ` over a partition `P` of `[c, d]`, equal
to `|g(y₁)| + ∑_{i=2}^k |g(yᵢ) - g(yᵢ₋₁)|` when `0 < P.k` (and `0` when `P.k = 0`). -/
noncomputable def absTotalVariation (g : ℝ → ℝ) {c d : ℝ} (P : Partition c d) : ℝ :=
  if h : P.k = 0 then 0
  else
    |g (P.points ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero h)⟩)| +
      ∑ i : Fin (P.k - 1),
        |g (P.points ⟨i.1 + 2, by omega⟩) - g (P.points ⟨i.1 + 1, by omega⟩)|

/-- Definitional unfolding of `absTotalVariation`. -/
lemma absTotalVariation_def (g : ℝ → ℝ) {c d : ℝ} (P : Partition c d) :
    absTotalVariation g P =
      if h : P.k = 0 then 0
      else
        |g (P.points ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero h)⟩)| +
          ∑ i : Fin (P.k - 1),
            |g (P.points ⟨i.1 + 2, by omega⟩) - g (P.points ⟨i.1 + 1, by omega⟩)| := rfl

/-- Explicit formula for `absTotalVariation g P` when `P.k = 0`. -/
lemma absTotalVariation_of_k_eq_zero (g : ℝ → ℝ) {c d : ℝ} (P : Partition c d) (hk : P.k = 0) :
    absTotalVariation g P = 0 := by
  simp [absTotalVariation_def, hk]

/-- Explicit formula for `absTotalVariation g P` when `0 < P.k`. -/
theorem absTotalVariation_of_k_pos (g : ℝ → ℝ) {c d : ℝ} (P : Partition c d) (hk : 0 < P.k) :
    absTotalVariation g P =
      |g (P.points ⟨1, Nat.succ_lt_succ hk⟩)| +
        ∑ i : Fin (P.k - 1),
          |g (P.points ⟨i.1 + 2, by omega⟩) - g (P.points ⟨i.1 + 1, by omega⟩)| := by
  simp [absTotalVariation_def, hk.ne']

/-- The anchored total variation of the identically zero function vanishes on any partition. -/
lemma absTotalVariation_zero_fun {c d : ℝ} (P : Partition c d) :
    absTotalVariation (fun _ ↦ (0 : ℝ)) P = 0 := by
  by_cases hk : P.k = 0
  · exact absTotalVariation_of_k_eq_zero _ P hk
  · rw [absTotalVariation_of_k_pos _ P (Nat.pos_of_ne_zero hk)]
    simp

/-- The anchored total variation `absTotalVariation g P` is always nonnegative. -/
theorem absTotalVariation_nonneg (g : ℝ → ℝ) {c d : ℝ} (P : Partition c d) :
    0 ≤ absTotalVariation g P := by
  by_cases hk : P.k = 0
  · rw [absTotalVariation_of_k_eq_zero g P hk]
  · rw [absTotalVariation_of_k_pos g P (Nat.pos_of_ne_zero hk)]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- A function `g : ℝ → ℝ` has absolutely summable bounded variation on `[c, d]` if the set of
partition variations `{absTotalVariation g P | P : Partition c d}` is bounded above in `ℝ`. -/
def IsBoundedAbsVariation (g : ℝ → ℝ) (c d : ℝ) : Prop :=
  BddAbove (Set.range (fun P : Partition c d ↦ absTotalVariation g P))

/-- Unfolding characterization of `IsBoundedAbsVariation`. -/
@[simp, grind =]
lemma isBoundedAbsVariation_iff (g : ℝ → ℝ) (c d : ℝ) :
    IsBoundedAbsVariation g c d ↔
      BddAbove (Set.range (fun P : Partition c d ↦ absTotalVariation g P)) := Iff.rfl

/-- Every constant function has bounded anchored total variation on `[c, d]`. -/
theorem isBoundedAbsVariation_const (r c d : ℝ) :
    IsBoundedAbsVariation (fun _ ↦ r) c d := by
  refine ⟨|r|, ?_⟩
  rintro _ ⟨P, rfl⟩
  dsimp only
  by_cases hk : P.k = 0
  · rw [absTotalVariation_of_k_eq_zero _ P hk]
    exact abs_nonneg r
  · rw [absTotalVariation_of_k_pos _ P (Nat.pos_of_ne_zero hk)]
    simp

private noncomputable def harmonicPartition {c d : ℝ} (hcd : c < d) (N : ℕ) : Partition c d where
  k := N + 2
  points i :=
    if i.1 = 0 then c
    else c + (d - c) / (((N + 2 - i.1 : ℕ) : ℝ) + 1)
  strictMono := by
    intro i j hij
    rw [Fin.lt_def] at hij
    have hcd_pos : 0 < d - c := sub_pos.mpr hcd
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, lt_add_iff_pos_right]
      positivity
    · have hj : j.1 ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, add_lt_add_iff_left]
      have hden_j : (0 : ℝ) < ((N + 2 - j.1 : ℕ) : ℝ) + 1 := by positivity
      have hden_lt : ((N + 2 - j.1 : ℕ) : ℝ) + 1 < ((N + 2 - i.1 : ℕ) : ℝ) + 1 := by
        have hnat : N + 2 - j.1 < N + 2 - i.1 := by omega
        exact_mod_cast Nat.succ_lt_succ hnat
      exact div_lt_div_of_pos_left hcd_pos hden_j hden_lt
  left_eq := by simp
  right_eq := by
    change (if N + 2 = 0 then c else c + (d - c) / (((N + 2 - (N + 2) : ℕ) : ℝ) + 1)) = d
    simp

private lemma alternating_eval_harmonic {c d : ℝ} (hcd : c < d) (N : ℕ)
    (i : Fin ((harmonicPartition hcd N).k + 1)) (hi : i.1 ≠ 0) :
    (-1 : ℝ) ^ ⌊(d - c) / ((harmonicPartition hcd N).points i - c)⌋₊ =
      (-1 : ℝ) ^ (N + 2 - i.1 + 1) := by
  have hcd_ne : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  have hpt : (harmonicPartition hcd N).points i - c =
      (d - c) / (((N + 2 - i.1 + 1 : ℕ) : ℝ)) := by
    simp [harmonicPartition, hi, Nat.cast_add, Nat.cast_one]
  rw [hpt, div_div_cancel₀ hcd_ne, Nat.floor_natCast]

/-- On any non-degenerate interval `c < d`, the alternating harmonic oscillation function
`x ↦ (-1) ^ ⌊(d - c) / (x - c)⌋₊` does not have bounded anchored total variation. -/
theorem not_isBoundedAbsVariation_alternating {c d : ℝ} (hcd : c < d) :
    ¬ IsBoundedAbsVariation (fun x ↦ (-1 : ℝ) ^ ⌊(d - c) / (x - c)⌋₊) c d := by
  let g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ ⌊(d - c) / (x - c)⌋₊
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hP_le : absTotalVariation g (harmonicPartition hcd N) ≤ B :=
    hB ⟨harmonicPartition hcd N, rfl⟩
  have hk : 0 < (harmonicPartition hcd N).k := Nat.succ_pos (N + 1)
  rw [absTotalVariation_of_k_pos g (harmonicPartition hcd N) hk] at hP_le
  have hfirst : |g ((harmonicPartition hcd N).points ⟨1, Nat.succ_lt_succ hk⟩)| = 1 := by
    dsimp only [g]
    rw [alternating_eval_harmonic hcd N ⟨1, Nat.succ_lt_succ hk⟩ (by simp),
      abs_pow, abs_neg, abs_one, one_pow]
  have hterm : ∀ r : Fin ((harmonicPartition hcd N).k - 1),
      |g ((harmonicPartition hcd N).points ⟨r.1 + 2, by omega⟩) -
        g ((harmonicPartition hcd N).points ⟨r.1 + 1, by omega⟩)| = 2 := by
    intro r
    have hr : r.1 < N + 1 := r.2
    dsimp only [g]
    rw [alternating_eval_harmonic hcd N ⟨r.1 + 2, by omega⟩ (by simp),
      alternating_eval_harmonic hcd N ⟨r.1 + 1, by omega⟩ (by simp)]
    dsimp only
    have hexp : N + 2 - (r.1 + 1) + 1 = (N + 2 - (r.1 + 2) + 1) + 1 := by omega
    rw [hexp, pow_succ (-1 : ℝ) (N + 2 - (r.1 + 2) + 1)]
    have hfac : (-1 : ℝ) ^ (N + 2 - (r.1 + 2) + 1) -
        (-1 : ℝ) ^ (N + 2 - (r.1 + 2) + 1) * (-1) =
        (-1 : ℝ) ^ (N + 2 - (r.1 + 2) + 1) * 2 := by ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num
  have hsum : (∑ r : Fin ((harmonicPartition hcd N).k - 1),
      |g ((harmonicPartition hcd N).points ⟨r.1 + 2, by omega⟩) -
        g ((harmonicPartition hcd N).points ⟨r.1 + 1, by omega⟩)|) = 2 * ((N : ℝ) + 1) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change (N + 1) • (2 : ℝ) = 2 * ((N : ℝ) + 1)
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hfirst, hsum] at hP_le
  linarith

private noncomputable def extendPartition {c d : ℝ} (P : Partition c d) (i : ℕ) : ℝ :=
  if hi : i < P.k + 1 then P.points ⟨i, hi⟩ else d

private lemma monotoneOn_extendPartition {c d : ℝ} (P : Partition c d) :
    MonotoneOn (extendPartition P) (Set.Iic P.k) := by
  intro i hi j hj hij
  rw [Set.mem_Iic] at hi hj
  have hi' : i < P.k + 1 := by omega
  have hj' : j < P.k + 1 := by omega
  simp only [extendPartition, hi', hj', ↓reduceDIte]
  exact P.strictMono.monotone hij

private lemma extendPartition_mem_Icc {c d : ℝ} (P : Partition c d) {i : ℕ} (hi : i ≤ P.k) :
    extendPartition P i ∈ Set.Icc c d := by
  have hi' : i < P.k + 1 := by omega
  simp only [extendPartition, hi', ↓reduceDIte]
  exact P.points_mem_Icc ⟨i, hi'⟩

private lemma sum_extendPartition_eq (g : ℝ → ℝ) {c d : ℝ} (P : Partition c d) (hk : 0 < P.k) :
    ∑ i ∈ Finset.range P.k, |g (extendPartition P (i + 1)) - g (extendPartition P i)| =
      |g (P.points ⟨1, Nat.succ_lt_succ hk⟩) - g c| +
        ∑ i : Fin (P.k - 1),
          |g (P.points ⟨i.1 + 2, by omega⟩) - g (P.points ⟨i.1 + 1, by omega⟩)| := by
  have hk_eq : P.k = (P.k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq, Finset.sum_range_succ']
  have h0 : extendPartition P 0 = c := by
    have h0' : 0 < P.k + 1 := by omega
    simp only [extendPartition, h0', ↓reduceDIte]
    exact P.left_eq
  have h1 : extendPartition P 1 = P.points ⟨1, Nat.succ_lt_succ hk⟩ := by
    have h1' : 1 < P.k + 1 := Nat.succ_lt_succ hk
    simp only [extendPartition, h1', ↓reduceDIte]
  rw [h0, h1, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi2 : i.1 + 2 < P.k + 1 := by omega
  have hi1 : i.1 + 1 < P.k + 1 := by omega
  simp only [extendPartition, hi2, hi1, ↓reduceDIte]

/-- Every function of Mathlib bounded variation on `Set.Icc c d` has bounded anchored total
variation in the sense of `IsBoundedAbsVariation`. -/
theorem isBoundedAbsVariation_of_boundedVariationOn {g : ℝ → ℝ} {c d : ℝ}
    (hBV : BoundedVariationOn g (Set.Icc c d)) : IsBoundedAbsVariation g c d := by
  refine ⟨|g c| + (eVariationOn g (Set.Icc c d)).toReal, ?_⟩
  rintro _ ⟨P, rfl⟩
  dsimp only
  by_cases hk : P.k = 0
  · rw [absTotalVariation_of_k_eq_zero g P hk]
    positivity
  · have hk_pos : 0 < P.k := Nat.pos_of_ne_zero hk
    have hed : ∑ i ∈ Finset.range P.k,
        edist (g (extendPartition P (i + 1))) (g (extendPartition P i)) ≤
        eVariationOn g (Set.Icc c d) :=
      eVariationOn.sum_le_of_monotoneOn_Iic (monotoneOn_extendPartition P)
        (fun i hi ↦ extendPartition_mem_Icc P hi)
    have hofReal : ENNReal.ofReal
        (∑ i ∈ Finset.range P.k, |g (extendPartition P (i + 1)) - g (extendPartition P i)|) ≤
        eVariationOn g (Set.Icc c d) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      simpa only [edist_dist, Real.dist_eq] using hed
    have htoReal :
        ∑ i ∈ Finset.range P.k, |g (extendPartition P (i + 1)) - g (extendPartition P i)| ≤
          (eVariationOn g (Set.Icc c d)).toReal := by
      have h0 : 0 ≤ ∑ i ∈ Finset.range P.k,
          |g (extendPartition P (i + 1)) - g (extendPartition P i)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [← ENNReal.toReal_ofReal h0]
      exact ENNReal.toReal_mono hBV hofReal
    rw [sum_extendPartition_eq g P hk_pos] at htoReal
    rw [absTotalVariation_of_k_pos g P hk_pos]
    have htri : |g (P.points ⟨1, Nat.succ_lt_succ hk_pos⟩)| ≤
        |g c| + |g (P.points ⟨1, Nat.succ_lt_succ hk_pos⟩) - g c| := by
      have h := abs_add_le (g c) (g (P.points ⟨1, Nat.succ_lt_succ hk_pos⟩) - g c)
      simpa using h
    linarith

private lemma exists_partition_sum_ge (g : ℝ → ℝ) {c d : ℝ} (hcd : c < d) {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMonoOn u (Set.Iic n)) (hus : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc c d) :
    ∃ P : Partition c d,
      ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ≤
        ∑ i ∈ Finset.range P.k, |g (extendPartition P (i + 1)) - g (extendPartition P i)| := by
  have step1 : ∃ (m : ℕ) (v : ℕ → ℝ),
      StrictMonoOn v (Set.Iic m) ∧ (∀ i ≤ m, c ≤ v i) ∧ v m = d ∧
        ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ≤
          ∑ i ∈ Finset.range m, |g (v (i + 1)) - g (v i)| := by
    have hun : u n ≤ d := (hus n (Set.mem_Iic.mpr le_rfl)).2
    rcases hun.eq_or_lt with heqd | hltd
    · exact ⟨n, u, hu, fun i hi ↦ (hus i hi).1, heqd, le_rfl⟩
    · let v : ℕ → ℝ := fun i ↦ if i ≤ n then u i else d
      refine ⟨n + 1, v, ?_, ?_, by simp [v], ?_⟩
      · intro i hi j hj hij
        rw [Set.mem_Iic] at hi hj
        by_cases hjn : j ≤ n
        · have hin : i ≤ n := hij.le.trans hjn
          simp only [v, hin, hjn, ↓reduceIte]
          exact hu hin hjn hij
        · have hin : i ≤ n := by omega
          simp only [v, hin, hjn, ↓reduceIte]
          exact (hu.monotoneOn hin (Set.mem_Iic.mpr le_rfl) hin).trans_lt hltd
      · intro i hi
        by_cases hin : i ≤ n
        · simp only [v, hin, ↓reduceIte]
          exact (hus i hin).1
        · simp only [v, hin, ↓reduceIte]
          exact hcd.le
      · rw [Finset.sum_range_succ]
        have hcongr : ∑ i ∈ Finset.range n, |g (v (i + 1)) - g (v i)| =
            ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hi1 : i + 1 ≤ n := by omega
          have hi0 : i ≤ n := by omega
          simp only [v, hi1, hi0, ↓reduceIte]
        rw [hcongr]
        exact le_add_of_nonneg_right (abs_nonneg _)
  rcases step1 with ⟨m, v, hv_mono, hv_ge, hvm, hsum_uv⟩
  have hv0 : c ≤ v 0 := hv_ge 0 (Nat.zero_le m)
  rcases hv0.eq_or_lt with heqc | hltc
  · let P : Partition c d :=
      ⟨m, fun i ↦ v i.1,
        fun i j hij ↦ hv_mono (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2) hij,
        heqc.symm, hvm⟩
    have hPk : P.k = m := rfl
    refine ⟨P, hsum_uv.trans (Finset.sum_congr (hPk.symm ▸ rfl) fun i hi ↦ ?_).le⟩
    rw [Finset.mem_range] at hi
    have hi1 : i + 1 < P.k + 1 := by rw [hPk]; omega
    have hi0 : i < P.k + 1 := by rw [hPk]; omega
    simp only [extendPartition, hi1, hi0, ↓reduceDIte, P]
  · let w : ℕ → ℝ | 0 => c | j + 1 => v j
    let P : Partition c d :=
      { k := m + 1
        points := fun i ↦ w i.1
        strictMono := by
          rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ hij
          · exact False.elim (lt_irrefl _ hij)
          · exact hltc.trans_le
              (hv_mono.monotoneOn (Nat.zero_le m) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le j))
          · change i + 1 < 0 at hij; omega
          · change i + 1 < j + 1 at hij
            exact hv_mono (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
        left_eq := rfl
        right_eq := hvm }
    have hPk : P.k = m + 1 := rfl
    refine ⟨P, hsum_uv.trans ?_⟩
    have hcongr :
        ∑ i ∈ Finset.range P.k, |g (extendPartition P (i + 1)) - g (extendPartition P i)| =
          ∑ i ∈ Finset.range (m + 1), |g (w (i + 1)) - g (w i)| := by
      rw [hPk]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hi1 : i + 1 < P.k + 1 := by rw [hPk]; omega
      have hi0 : i < P.k + 1 := by rw [hPk]; omega
      simp only [extendPartition, hi1, hi0, ↓reduceDIte, P]
    rw [hcongr, Finset.sum_range_succ']
    exact le_add_of_nonneg_right (abs_nonneg (g (v 0) - g c))

/-- Every function satisfying `IsBoundedAbsVariation g c d` has Mathlib bounded variation on
`Set.Icc c d`. -/
theorem boundedVariationOn_of_isBoundedAbsVariation {g : ℝ → ℝ} {c d : ℝ}
    (hBdd : IsBoundedAbsVariation g c d) : BoundedVariationOn g (Set.Icc c d) := by
  rcases lt_or_ge c d with hcd | hdc
  · obtain ⟨B, hB⟩ := hBdd
    have hle : eVariationOn g (Set.Icc c d) ≤ ENNReal.ofReal (|g c| + B) := by
      rw [eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le ?_
      rintro ⟨n, u, hu, hus⟩
      obtain ⟨P, hP_ge⟩ := exists_partition_sum_ge g hcd hu hus
      have hk_pos : 0 < P.k := P.pos_k hcd
      have hP_le : ∑ i ∈ Finset.range P.k,
          |g (extendPartition P (i + 1)) - g (extendPartition P i)| ≤ |g c| + B := by
        rw [sum_extendPartition_eq g P hk_pos]
        have hPB : absTotalVariation g P ≤ B := hB ⟨P, rfl⟩
        rw [absTotalVariation_of_k_pos g P hk_pos] at hPB
        have htri : |g (P.points ⟨1, Nat.succ_lt_succ hk_pos⟩) - g c| ≤
            |g c| + |g (P.points ⟨1, Nat.succ_lt_succ hk_pos⟩)| := by
          have h := abs_sub (g (P.points ⟨1, Nat.succ_lt_succ hk_pos⟩)) (g c)
          linarith
        linarith
      have hsum_le : ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ≤ |g c| + B :=
        hP_ge.trans hP_le
      calc
        ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
            = ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
          simp only [edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (|g c| + B) := ENNReal.ofReal_le_ofReal hsum_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  · have hsub : (Set.Icc c d).Subsingleton := by
      intro x hx y hy
      linarith [hx.1, hx.2, hy.1, hy.2]
    exact BoundedVariationOn.of_subsingleton hsub

/-- Anchored bounded variation `IsBoundedAbsVariation g c d` is equivalent to Mathlib's
`BoundedVariationOn g (Set.Icc c d)`. -/
theorem isBoundedAbsVariation_iff_boundedVariationOn (g : ℝ → ℝ) (c d : ℝ) :
    IsBoundedAbsVariation g c d ↔ BoundedVariationOn g (Set.Icc c d) :=
  ⟨boundedVariationOn_of_isBoundedAbsVariation, isBoundedAbsVariation_of_boundedVariationOn⟩

/-! ### 4. Double Sequences of Absolutely Summable Bounded Variation (`BV11`) -/

/-- Series representation of the `Δ₁₁` bounded-variation metric on `DoubleSequenceBV.BV11`:
`dist x y = ∑' p : ℕ × ℕ, |delta11 (fun q ↦ x q - y q) p|`. -/
theorem bv11Metric_eq_tsum_delta11 (x y : DoubleSequenceBV.BV11) :
    dist x y = ∑' p : ℕ × ℕ, |DoubleSequenceBV.delta11 (fun q ↦ x q - y q) p| :=
  DoubleSequenceBV.BV11.dist_eq_tsum x y

/-! ### 5. Two-Dimensional AIFS Sequences and Axiomatic Distance/Similarity Measures -/

/-- View an Atanassov intuitionistic fuzzy set `A : IntuitionisticFuzzy.AIFS ℕ` over `ℕ` as a
two-dimensional real-valued sequence `k ↦ (μ_A(k), ν_A(k))` in `PairSeq`. -/
def toPairSeq (A : IntuitionisticFuzzy.AIFS ℕ) : PairSeq :=
  fun k ↦ (A.mem k, A.nonMem k)

/-- Definitional unfolding of `toPairSeq`. -/
lemma toPairSeq_def (A : IntuitionisticFuzzy.AIFS ℕ) :
    toPairSeq A = fun k ↦ (A.mem k, A.nonMem k) := rfl

/-- Evaluation of `toPairSeq A` at index `k` yields `(A.mem k, A.nonMem k)`. -/
@[simp, grind =]
lemma toPairSeq_apply (A : IntuitionisticFuzzy.AIFS ℕ) (k : ℕ) :
    toPairSeq A k = (A.mem k, A.nonMem k) := rfl

/-- The two-dimensional sequence representation `toPairSeq : AIFS ℕ → PairSeq` is injective. -/
theorem toPairSeq_injective : Function.Injective toPairSeq := by
  intro A B h
  ext k
  · exact congr_arg Prod.fst (congr_fun h k)
  · exact congr_arg Prod.snd (congr_fun h k)

/-- Two AIFSs on `ℕ` have equal `PairSeq` representations if and only if they are equal. -/
@[simp, grind =]
lemma toPairSeq_eq_iff {A B : IntuitionisticFuzzy.AIFS ℕ} :
    toPairSeq A = toPairSeq B ↔ A = B :=
  toPairSeq_injective.eq_iff

/-- At every index `k : ℕ`, the membership coordinate, non-membership coordinate, and hesitancy
margin of `A : AIFS ℕ` sum to `1`. -/
theorem toPairSeq_fst_add_snd_add_hesitancy (A : IntuitionisticFuzzy.AIFS ℕ) (k : ℕ) :
    (toPairSeq A k).1 + (toPairSeq A k).2 + A.hesitancy k = 1 :=
  A.mem_add_nonMem_add_hesitancy k

/-- The image of `toPairSeq` inside `PairSeq` consists precisely of sequences taking values in the
two-dimensional Atanassov simplex `{(μ, ν) ∈ ℝ × ℝ | 0 ≤ μ ∧ 0 ≤ ν ∧ μ + ν ≤ 1}`. -/
theorem range_toPairSeq :
    Set.range toPairSeq =
      {y : PairSeq | ∀ k, 0 ≤ (y k).1 ∧ 0 ≤ (y k).2 ∧ (y k).1 + (y k).2 ≤ 1} := by
  ext y
  constructor
  · rintro ⟨A, rfl⟩ k
    exact ⟨A.mem_nonneg k, A.nonMem_nonneg k, A.mem_add_nonMem_le_one k⟩
  · intro hy
    refine ⟨⟨fun k ↦ (y k).1, fun k ↦ (y k).2, fun k ↦ (hy k).1, fun k ↦ (hy k).2.1,
      fun k ↦ (hy k).2.2⟩, ?_⟩
    funext k
    simp

end Papers.arxiv_2312_12020
