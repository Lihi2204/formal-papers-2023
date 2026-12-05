module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2303_11487.Defs

/-!
# Alternating-Block Full-Shift Construction and Symbol-Count Lower Bounds

Formalizes the one-sided binary full shift, the symbol-count lower bound on finite-horizon mean
orbital distance, the parameterized alternating-block sequences $x = U_0 U_1 \dots$ and
$y = V_0 V_1 \dots$ satisfying $\bar{E}(x, y) = 1$, and the inclusion
$\hat{\omega}_S(x) \subseteq K$ into the segment of convex combinations of the two fixed-point
Dirac measures, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11487.fullShiftMap`,
  `Papers.arxiv_2303_11487.continuous_fullShiftMap`,
  `Papers.arxiv_2303_11487.fullShiftMap_iterate_apply`: one-sided left shift on `ℕ → Bool`.
* `Papers.arxiv_2303_11487.piNat_dist_eq_one_of_apply_zero_ne`,
  `Papers.arxiv_2303_11487.sum_dist_fullShift_perm_ge_abs_sum_sub`,
  `Papers.arxiv_2303_11487.meanOrbitalDistN_fullShift_ge_abs_sum_sub`: symbol-count lower bound
  on finite-horizon mean orbital distance in the binary full shift.
* `Papers.arxiv_2303_11487.blockStart`, `Papers.arxiv_2303_11487.blockEnd`,
  `Papers.arxiv_2303_11487.blockIdx`, `Papers.arxiv_2303_11487.blockIdx_eq_iff`,
  `Papers.arxiv_2303_11487.shiftExampleX`, `Papers.arxiv_2303_11487.shiftExampleY`,
  `Papers.arxiv_2303_11487.meanOrbitalDistN_fullShift_shiftExample_ge`,
  `Papers.arxiv_2303_11487.meanOrbitalDist_fullShift_shiftExample_eq_one`: parameterized
  alternating-block construction with $\bar{E}(x, y) = 1$.
* `Papers.arxiv_2303_11487.shiftAlternatingMixtures`,
  `Papers.arxiv_2303_11487.distributionMeasures_fullShift_shiftExampleX_subset`: segment $K$ of
  fixed-point Dirac mixtures and the inclusion $\hat{\omega}_S(x) \subseteq K$.

## Source correspondence

* `arXiv:2303.11487v1`, Subsection 3.1:
  * `\eqref{ineq:fbar-symb-lower-bound}`:
    `Papers.arxiv_2303_11487.sum_dist_fullShift_perm_ge_abs_sum_sub`,
    `Papers.arxiv_2303_11487.meanOrbitalDistN_fullShift_ge_abs_sum_sub`.
  * `\eqref{eq:dominance}` and `\eqref{ineq:ones}`:
    `Papers.arxiv_2303_11487.meanOrbitalDistN_fullShift_shiftExample_ge`,
    `Papers.arxiv_2303_11487.meanOrbitalDist_fullShift_shiftExample_eq_one`.
  * Set $K$ and inclusion $\hat{\omega}_S(x) \subseteq K$:
    `Papers.arxiv_2303_11487.shiftAlternatingMixtures`,
    `Papers.arxiv_2303_11487.distributionMeasures_fullShift_shiftExampleX_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

/-! ### One-sided full shift on `ℕ → Bool` and symbol-count lower bound -/

section FullShift

/-- The one-sided left shift map on binary sequences `ℕ → Bool`, defined as
`SymbolicDynamics.FullShift.shift (1 : ℕ)`. -/
def fullShiftMap : (ℕ → Bool) → (ℕ → Bool) :=
  SymbolicDynamics.FullShift.shift (1 : ℕ)

theorem fullShiftMap_def :
    fullShiftMap = SymbolicDynamics.FullShift.shift (1 : ℕ) := by rfl

@[simp, grind =]
theorem fullShiftMap_apply (x : ℕ → Bool) (i : ℕ) :
    fullShiftMap x i = x (1 + i) := by rfl

/-- Continuity of `fullShiftMap` in the product topology on `ℕ → Bool`. -/
@[fun_prop]
theorem continuous_fullShiftMap : Continuous fullShiftMap := by
  exact SymbolicDynamics.FullShift.continuous_shift (A := Bool) (G := ℕ) 1

/-- Coordinatewise action of the `k`-th iterate of `fullShiftMap`. -/
@[simp, grind =]
theorem fullShiftMap_iterate_apply (k : ℕ) (x : ℕ → Bool) (i : ℕ) :
    fullShiftMap^[k] x i = x (k + i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', fullShiftMap_apply, ih]; congr 1; omega

/-- Under `PiNat.metricSpace` on `ℕ → Bool`, if two sequences differ at coordinate `0`, then
their distance equals `1`. -/
theorem piNat_dist_eq_one_of_apply_zero_ne {x y : ℕ → Bool} (h0 : x 0 ≠ y 0) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    dist x y = 1 := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  have hne : x ≠ y := fun h ↦ h0 (congrFun h 0)
  have hfd : PiNat.firstDiff x y = 0 := by
    by_contra hpos
    exact h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  change @dist (ℕ → Bool) PiNat.dist x y = 1
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- Symbolic lower bound for any permutation `σ : Equiv.Perm (Fin N)`: the permuted orbit sum
under `fullShiftMap` is at least the absolute difference in symbol counts on `Finset.range N`. -/
theorem sum_dist_fullShift_perm_ge_abs_sum_sub (N : ℕ) (x y : ℕ → Bool)
    (σ : Equiv.Perm (Fin N)) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    |(∑ k ∈ Finset.range N, if x k then (1 : ℝ) else 0) -
        ∑ k ∈ Finset.range N, if y k then (1 : ℝ) else 0| ≤
      ∑ k : Fin N, dist (fullShiftMap^[k.1] x) (fullShiftMap^[(σ k).1] y) := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hx : ∑ k ∈ Finset.range N, f (x k) = ∑ k : Fin N, f (x k.1) :=
    (Fin.sum_univ_eq_sum_range (fun k ↦ f (x k)) N).symm
  have hy : ∑ k ∈ Finset.range N, f (y k) = ∑ k : Fin N, f (y (σ k).1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (y k)) N]
    exact (Fintype.sum_equiv σ (fun k ↦ f (y (σ k).1)) (fun k ↦ f (y k.1)) fun _ ↦ rfl).symm
  change |∑ k ∈ Finset.range N, f (x k) - ∑ k ∈ Finset.range N, f (y k)| ≤ _
  rw [hx, hy, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hxy : x k.1 = y (σ k).1
  · simp [f, hxy, dist_nonneg]
  · have h0 : (fullShiftMap^[k.1] x) 0 ≠ (fullShiftMap^[(σ k).1] y) 0 := by
      simpa [fullShiftMap_iterate_apply] using hxy
    rw [piNat_dist_eq_one_of_apply_zero_ne h0]
    cases x k.1 <;> cases y (σ k).1 <;> simp_all [f]

/-- Finite-horizon mean orbital distance lower bound in the binary full shift:
`meanOrbitalDistN fullShiftMap N x y` is at least `|(∑ x_k) - (∑ y_k)| / N` for all `N : ℕ`
(both sides equal `0` when `N = 0`). -/
theorem meanOrbitalDistN_fullShift_ge_abs_sum_sub (N : ℕ) (x y : ℕ → Bool) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    |(∑ k ∈ Finset.range N, if x k then (1 : ℝ) else 0) -
        ∑ k ∈ Finset.range N, if y k then (1 : ℝ) else 0| / (N : ℝ) ≤
      meanOrbitalDistN fullShiftMap N x y := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · obtain ⟨σ, hσ⟩ := exists_perm_meanOrbitalDistN_eq fullShiftMap (Nat.pos_of_ne_zero hN) x y
    rw [hσ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (sum_dist_fullShift_perm_ge_abs_sum_sub N x y σ)
      (inv_nonneg.mpr (Nat.cast_nonneg N))

end FullShift

/-! ### Parameterized alternating-block construction -/

section BlockConstruction

/-- Starting index $b_{n-1} = \sum_{k < n} a_k$ of block `n` for block lengths `a : ℕ → ℕ`. -/
def blockStart (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, a k

theorem blockStart_def (a : ℕ → ℕ) :
    blockStart a = fun n ↦ ∑ k ∈ Finset.range n, a k := by rfl

@[simp, grind =]
theorem blockStart_apply (a : ℕ → ℕ) (n : ℕ) :
    blockStart a n = ∑ k ∈ Finset.range n, a k := by rfl

/-- Ending index $b_n = \sum_{k \le n} a_k$ of block `n` for block lengths `a : ℕ → ℕ`. -/
def blockEnd (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), a k

theorem blockEnd_def (a : ℕ → ℕ) :
    blockEnd a = fun n ↦ ∑ k ∈ Finset.range (n + 1), a k := by rfl

@[simp, grind =]
theorem blockEnd_apply (a : ℕ → ℕ) (n : ℕ) :
    blockEnd a n = ∑ k ∈ Finset.range (n + 1), a k := by rfl

/-- Index of the block containing coordinate `k : ℕ`, defined as
`sInf {n : ℕ | k < blockEnd a n}`. -/
noncomputable def blockIdx (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  sInf {n : ℕ | k < blockEnd a n}

theorem blockIdx_def (a : ℕ → ℕ) :
    blockIdx a = fun k ↦ sInf {n : ℕ | k < blockEnd a n} := by rfl

@[simp, grind =]
theorem blockIdx_apply (a : ℕ → ℕ) (k : ℕ) :
    blockIdx a k = sInf {n : ℕ | k < blockEnd a n} := by rfl

/-- The starting index of block `n + 1` equals the ending index of block `n`. -/
theorem blockStart_succ (a : ℕ → ℕ) (n : ℕ) :
    blockStart a (n + 1) = blockEnd a n := by rfl

/-- Decomposition of `blockEnd a n` as `blockStart a n + a n`. -/
theorem blockEnd_eq_blockStart_add (a : ℕ → ℕ) (n : ℕ) :
    blockEnd a n = blockStart a n + a n := by
  simp [blockEnd_apply, blockStart_apply, Finset.sum_range_succ]

/-- Step relation `blockEnd a (n + 1) = blockEnd a n + a (n + 1)`. -/
theorem blockEnd_succ (a : ℕ → ℕ) (n : ℕ) :
    blockEnd a (n + 1) = blockEnd a n + a (n + 1) :=
  blockEnd_eq_blockStart_add a (n + 1)

private theorem blockStart_mono (a : ℕ → ℕ) : Monotone (blockStart a) := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

private theorem le_blockStart {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n) (n : ℕ) :
    n ≤ blockStart a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [blockStart_succ, blockEnd_eq_blockStart_add]; have := ha_pos n; omega

/-- When all block lengths `a n` are positive, `n + 1 ≤ blockEnd a n`. -/
theorem succ_le_blockEnd {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n) (n : ℕ) :
    n + 1 ≤ blockEnd a n := by
  rw [blockEnd_eq_blockStart_add]; have h1 := le_blockStart ha_pos n; have h2 := ha_pos n; omega

/-- Positivity of `blockEnd a n` when all block lengths `a n` are positive. -/
theorem blockEnd_pos {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n) (n : ℕ) :
    0 < blockEnd a n :=
  lt_of_lt_of_le (Nat.succ_pos n) (succ_le_blockEnd ha_pos n)

/-- Strict monotonicity of `blockEnd a` when all block lengths `a n` are positive. -/
theorem blockEnd_strictMono {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n) :
    StrictMono (blockEnd a) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [blockEnd_succ]; exact lt_add_of_pos_right _ (ha_pos (n + 1))

private theorem blockIdx_eq_of_mem_Ico (a : ℕ → ℕ) {n k : ℕ}
    (hlo : blockStart a n ≤ k) (hhi : k < blockEnd a n) :
    blockIdx a k = n := by
  rw [blockIdx_apply]
  have hm_mem : k < blockEnd a (sInf {m : ℕ | k < blockEnd a m}) :=
    Nat.sInf_mem (s := {m : ℕ | k < blockEnd a m}) ⟨n, hhi⟩
  have hm_le : sInf {m : ℕ | k < blockEnd a m} ≤ n := Nat.sInf_le hhi
  by_contra hne_eq
  have hle_end : blockEnd a (sInf {m : ℕ | k < blockEnd a m}) ≤ blockStart a n := by
    rw [← blockStart_succ]; exact blockStart_mono a (lt_of_le_of_ne hm_le hne_eq)
  omega

private theorem blockStart_blockIdx_le (a : ℕ → ℕ) (k : ℕ) :
    blockStart a (blockIdx a k) ≤ k := by
  rw [blockIdx_apply]
  set m := sInf {n : ℕ | k < blockEnd a n}
  rcases eq_or_ne m 0 with hm0 | hm_pos
  · simp [hm0]
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
    rw [hp, blockStart_succ]
    by_contra hnot; push Not at hnot
    have hle : m ≤ p := Nat.sInf_le hnot
    omega

private theorem lt_blockEnd_blockIdx {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n) (k : ℕ) :
    k < blockEnd a (blockIdx a k) := by
  rw [blockIdx_apply]
  exact Nat.sInf_mem (s := {n : ℕ | k < blockEnd a n}) ⟨k, succ_le_blockEnd ha_pos k⟩

/-- Equivalence characterizing `blockIdx a k = n` when all block lengths `a` are positive. -/
theorem blockIdx_eq_iff {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n) {k n : ℕ} :
    blockIdx a k = n ↔ blockStart a n ≤ k ∧ k < blockEnd a n :=
  ⟨fun h ↦ h ▸ ⟨blockStart_blockIdx_le a k, lt_blockEnd_blockIdx ha_pos k⟩,
    fun h ↦ blockIdx_eq_of_mem_Ico a h.1 h.2⟩

/-- First alternating-block sequence $x = U_0 U_1 U_2 \dots \in \{0, 1\}^{\mathbb{N}}$, with
block `n` constant equal to `false` for even `n` and `true` for odd `n`. -/
noncomputable def shiftExampleX (a : ℕ → ℕ) (k : ℕ) : Bool :=
  decide (blockIdx a k % 2 = 1)

theorem shiftExampleX_def (a : ℕ → ℕ) :
    shiftExampleX a = fun k ↦ decide (blockIdx a k % 2 = 1) := by rfl

@[simp, grind =]
theorem shiftExampleX_apply (a : ℕ → ℕ) (k : ℕ) :
    shiftExampleX a k = decide (blockIdx a k % 2 = 1) := by rfl

/-- Bitwise complement alternating-block sequence $y = V_0 V_1 V_2 \dots$, defined by
`shiftExampleY a k = !(shiftExampleX a k)`. -/
noncomputable def shiftExampleY (a : ℕ → ℕ) (k : ℕ) : Bool :=
  !(shiftExampleX a k)

theorem shiftExampleY_def (a : ℕ → ℕ) :
    shiftExampleY a = fun k ↦ !(shiftExampleX a k) := by rfl

@[simp, grind =]
theorem shiftExampleY_apply (a : ℕ → ℕ) (k : ℕ) :
    shiftExampleY a k = !(shiftExampleX a k) := by rfl

/-- Value of `shiftExampleX a k` for `k` in block `n` (`blockStart a n ≤ k < blockEnd a n`). -/
theorem shiftExampleX_eq_of_mem_Ico (a : ℕ → ℕ) {n k : ℕ}
    (hlo : blockStart a n ≤ k) (hhi : k < blockEnd a n) :
    shiftExampleX a k = decide (n % 2 = 1) := by
  rw [shiftExampleX_apply, blockIdx_eq_of_mem_Ico a hlo hhi]

private theorem shiftExampleY_eq_of_mem_Ico (a : ℕ → ℕ) {n k : ℕ}
    (hlo : blockStart a n ≤ k) (hhi : k < blockEnd a n) :
    shiftExampleY a k = !decide (n % 2 = 1) := by
  rw [shiftExampleY_apply, shiftExampleX_eq_of_mem_Ico a hlo hhi]

/-- Finite-horizon mean orbital distance lower bound on `shiftExampleX a` and `shiftExampleY a` at
block end `blockEnd a n`. -/
theorem meanOrbitalDistN_fullShift_shiftExample_ge (a : ℕ → ℕ) (n : ℕ) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ((a n : ℝ) - (blockStart a n : ℝ)) / (blockEnd a n : ℝ) ≤
      meanOrbitalDistN fullShiftMap (blockEnd a n) (shiftExampleX a) (shiftExampleY a) := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Sx : ℝ := ∑ k ∈ Finset.range (blockEnd a n), f (shiftExampleX a k)
  let Sy : ℝ := ∑ k ∈ Finset.range (blockEnd a n), f (shiftExampleY a k)
  have hle : blockStart a n ≤ blockEnd a n := by rw [blockEnd_eq_blockStart_add]; omega
  have hhead_le : ∀ z : ℕ → Bool, ∑ k ∈ Finset.range (blockStart a n), f (z k) ≤
      (blockStart a n : ℝ) := fun z ↦
    calc ∑ k ∈ Finset.range (blockStart a n), f (z k)
        ≤ ∑ _k ∈ Finset.range (blockStart a n), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by cases z k <;> norm_num [f]
      _ = (blockStart a n : ℝ) := by simp
  have hhead_nn : ∀ z : ℕ → Bool, 0 ≤ ∑ k ∈ Finset.range (blockStart a n), f (z k) := fun z ↦
    Finset.sum_nonneg fun k _ ↦ by cases z k <;> norm_num [f]
  have hcard : (Finset.Ico (blockStart a n) (blockEnd a n)).card = a n := by
    rw [Nat.card_Ico, blockEnd_eq_blockStart_add, add_tsub_cancel_left]
  have hsplit : ∀ z : ℕ → Bool, (∑ k ∈ Finset.range (blockEnd a n), f (z k)) =
      (∑ k ∈ Finset.range (blockStart a n), f (z k)) +
      ∑ k ∈ Finset.Ico (blockStart a n) (blockEnd a n), f (z k) :=
    fun z ↦ (Finset.sum_range_add_sum_Ico _ hle).symm
  have hIco_const : ∀ (z : ℕ → Bool) (b : Bool),
      (∀ k ∈ Finset.Ico (blockStart a n) (blockEnd a n), z k = b) →
      ∑ k ∈ Finset.Ico (blockStart a n) (blockEnd a n), f (z k) = if b then (a n : ℝ) else 0 := by
    intro z b hzb
    calc ∑ k ∈ Finset.Ico (blockStart a n) (blockEnd a n), f (z k)
        = ∑ _k ∈ Finset.Ico (blockStart a n) (blockEnd a n), f b :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hzb k hk]
      _ = if b then (a n : ℝ) else 0 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; cases b <;> simp [f]
  have habs : (a n : ℝ) - (blockStart a n : ℝ) ≤ |Sx - Sy| := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hIx := hIco_const (shiftExampleX a) false fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        rw [shiftExampleX_eq_of_mem_Ico a hk'.1 hk'.2, hn]; simp
      have hIy := hIco_const (shiftExampleY a) true fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        rw [shiftExampleY_eq_of_mem_Ico a hk'.1 hk'.2, hn]; simp
      have hSx_le : Sx ≤ (blockStart a n : ℝ) := by
        change (∑ k ∈ Finset.range (blockEnd a n), f (shiftExampleX a k)) ≤ _
        rw [hsplit, hIx]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hhead_le _
      have hSy_ge : (a n : ℝ) ≤ Sy := by
        change _ ≤ (∑ k ∈ Finset.range (blockEnd a n), f (shiftExampleY a k))
        rw [hsplit, hIy]; simp only [↓reduceIte]; linarith [hhead_nn (shiftExampleY a)]
      exact (by linarith : (a n : ℝ) - (blockStart a n : ℝ) ≤ -(Sx - Sy)).trans (neg_le_abs _)
    · have hIx := hIco_const (shiftExampleX a) true fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        rw [shiftExampleX_eq_of_mem_Ico a hk'.1 hk'.2, hn]; simp
      have hIy := hIco_const (shiftExampleY a) false fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        rw [shiftExampleY_eq_of_mem_Ico a hk'.1 hk'.2, hn]; simp
      have hSx_ge : (a n : ℝ) ≤ Sx := by
        change _ ≤ (∑ k ∈ Finset.range (blockEnd a n), f (shiftExampleX a k))
        rw [hsplit, hIx]; simp only [↓reduceIte]; linarith [hhead_nn (shiftExampleX a)]
      have hSy_le : Sy ≤ (blockStart a n : ℝ) := by
        change (∑ k ∈ Finset.range (blockEnd a n), f (shiftExampleY a k)) ≤ _
        rw [hsplit, hIy]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hhead_le _
      exact (by linarith : (a n : ℝ) - (blockStart a n : ℝ) ≤ Sx - Sy).trans (le_abs_self _)
  exact (div_le_div_of_nonneg_right habs (Nat.cast_nonneg _)).trans
    (meanOrbitalDistN_fullShift_ge_abs_sum_sub (blockEnd a n) (shiftExampleX a) (shiftExampleY a))

/-- When block lengths are positive and `blockEnd a n / a (n + 1) → 0`, the mean orbital distance
between `shiftExampleX a` and `shiftExampleY a` equals `1`. -/
theorem meanOrbitalDist_fullShift_shiftExample_eq_one {a : ℕ → ℕ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    meanOrbitalDist fullShiftMap (shiftExampleX a) (shiftExampleY a) = 1 := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  have hle_one : ∀ N : ℕ,
      meanOrbitalDistN fullShiftMap N (shiftExampleX a) (shiftExampleY a) ≤ 1 := fun N ↦ by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · refine (meanOrbitalDistN_le_perm fullShiftMap N
        (shiftExampleX a) (shiftExampleY a) 1).trans ?_
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      calc (N : ℝ)⁻¹ * ∑ k : Fin N, dist (fullShiftMap^[k.1] (shiftExampleX a))
            (fullShiftMap^[((1 : Equiv.Perm (Fin N)) k).1] (shiftExampleY a))
          ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun _ _ ↦ PiNat.dist_le_one _ _) (inv_nonneg.mpr hN_pos.le)
        _ = 1 := by simp [Finset.sum_const, inv_mul_cancel₀ hN_pos.ne']
  have hupper : meanOrbitalDist fullShiftMap (shiftExampleX a) (shiftExampleY a) ≤ 1 := by
    rw [meanOrbitalDist_def]
    exact limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le atTop
        (Filter.Eventually.of_forall fun N ↦ meanOrbitalDistN_nonneg _ _ _ _))
      (Filter.Eventually.of_forall hle_one)
  have hsub_lim : Tendsto (fun n ↦
      ((a (n + 1) : ℝ) - (blockStart a (n + 1) : ℝ)) / (blockEnd a (n + 1) : ℝ))
      atTop (𝓝 1) := by
    have heq : (fun n ↦ ((a (n + 1) : ℝ) - (blockStart a (n + 1) : ℝ)) /
          (blockEnd a (n + 1) : ℝ)) =
        fun n ↦ (1 - (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) /
          ((blockEnd a n : ℝ) / (a (n + 1) : ℝ) + 1) := funext fun n ↦ by
      have ha_ne : (a (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha_pos (n + 1)).ne'
      rw [blockStart_succ, blockEnd_succ, Nat.cast_add]; field_simp [ha_ne]
    rw [heq]
    have hlim : Tendsto (fun n ↦ (1 - (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) /
          ((blockEnd a n : ℝ) / (a (n + 1) : ℝ) + 1))
        atTop (𝓝 ((1 - 0) / (0 + 1))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ha_dom).div
        (ha_dom.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    rw [show (1 - 0 : ℝ) / (0 + 1) = 1 by norm_num] at hlim
    exact hlim
  have hlower : 1 ≤ meanOrbitalDist fullShiftMap (shiftExampleX a) (shiftExampleY a) := by
    rw [meanOrbitalDist_def]
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    refine le_limsup_of_frequently_le ?_ (isBoundedUnder_of ⟨1, hle_one⟩)
    rw [Filter.frequently_atTop]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsub_lim.eventually (lt_mem_nhds hb))
    intro M
    refine ⟨blockEnd a (max N₀ M + 1),
      (by omega : M ≤ max N₀ M + 1 + 1).trans (succ_le_blockEnd ha_pos (max N₀ M + 1)), ?_⟩
    exact (hN₀ (max N₀ M) (le_max_left N₀ M)).le.trans
      (meanOrbitalDistN_fullShift_shiftExample_ge a (max N₀ M + 1))
  exact le_antisymm hupper hlower

end BlockConstruction

/-! ### Fixed-point Dirac mixtures and the inclusion $\hat{\omega}_S(x) \subseteq K$ -/

section ShiftAlternatingMixtures

/-- The compact segment of convex combinations of the two fixed-point Dirac measures on
`ℕ → Bool`:
$K = \{ \alpha \delta_{\bar{0}} + (1 - \alpha) \delta_{\bar{1}} \mid \alpha \in [0, 1] \}$. -/
noncomputable def shiftAlternatingMixtures : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {μ | ∃ α ∈ Set.Icc (0 : ℝ) 1,
    (μ : Measure (ℕ → Bool)) =
      ENNReal.ofReal α • Measure.dirac (fun _ : ℕ ↦ false) +
        ENNReal.ofReal (1 - α) • Measure.dirac (fun _ : ℕ ↦ true)}

theorem shiftAlternatingMixtures_def :
    shiftAlternatingMixtures =
      {μ : ProbabilityMeasure (ℕ → Bool) | ∃ α ∈ Set.Icc (0 : ℝ) 1,
        (μ : Measure (ℕ → Bool)) =
          ENNReal.ofReal α • Measure.dirac (fun _ : ℕ ↦ false) +
            ENNReal.ofReal (1 - α) • Measure.dirac (fun _ : ℕ ↦ true)} := by rfl

@[simp, grind =]
theorem mem_shiftAlternatingMixtures_iff {μ : ProbabilityMeasure (ℕ → Bool)} :
    μ ∈ shiftAlternatingMixtures ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        (μ : Measure (ℕ → Bool)) =
          ENNReal.ofReal α • Measure.dirac (fun _ : ℕ ↦ false) +
            ENNReal.ofReal (1 - α) • Measure.dirac (fun _ : ℕ ↦ true) := by rfl

private theorem tendsto_inv_a_succ_zero {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_dom
    (fun _ ↦ by positivity) fun n ↦ by gcongr; exact_mod_cast blockEnd_pos ha_pos n

/-- Under positive block lengths and `blockEnd a n / a (n + 1) → 0`, the real block lengths
`(a n : ℝ)` diverge to `atTop`. -/
theorem tendsto_blockLen_atTop {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (a n : ℝ)) atTop atTop := by
  have h_inv := tendsto_inv_a_succ_zero ha_pos ha_dom
  have hsucc : Tendsto (fun n ↦ (a (n + 1) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    rcases le_or_gt C 0 with hC | hC
    · exact ⟨0, fun n _ ↦ hC.trans (Nat.cast_nonneg _)⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (h_inv.eventually (gt_mem_nhds (one_div_pos.mpr hC)))
      exact ⟨N, fun n hn ↦ (one_div_lt_one_div (Nat.cast_pos.mpr (ha_pos (n + 1))) hC).mp
        (hN n hn) |>.le⟩
  rw [tendsto_atTop_atTop] at hsucc ⊢
  intro C; obtain ⟨N, hN⟩ := hsucc C
  exact ⟨N + 1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    exact hN m (by omega)⟩

private theorem tendsto_natAdd_div_a_succ_zero {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) / (a (n + 1) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (a (n + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_dom
      (fun _ ↦ by positivity) fun n ↦ by gcongr; exact_mod_cast succ_le_blockEnd ha_pos n
  have hc : Tendsto (fun n : ℕ ↦ (c - 1) * ((1 : ℝ) / (a (n + 1) : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_a_succ_zero ha_pos ha_dom).const_mul (c - 1)
  have heq : (fun n : ℕ ↦ ((n : ℝ) + c) / (a (n + 1) : ℝ)) =
      fun n : ℕ ↦ ((n : ℝ) + 1) / (a (n + 1) : ℝ) + (c - 1) * ((1 : ℝ) / (a (n + 1) : ℝ)) :=
    funext fun _ ↦ by ring
  rw [heq]; simpa using h1.add hc

private theorem tendsto_blockIdx_add_div {a : ℕ → ℕ} (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (blockIdx a (N + k) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_natAdd_div_a_succ_zero ha_pos ha_dom 3).eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((K₀ : ℝ) + 2) / ε)
  refine ⟨max (max N₁ k) 1, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left N₁ k).trans ((le_max_left _ 1).trans hN)
  have hkN : k ≤ N := (le_max_right N₁ k).trans ((le_max_left _ 1).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ 1).trans hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
  set M := blockIdx a (N + k)
  rcases le_or_gt M (K₀ + 2) with hM_le | hM_gt
  · have hlt' : ((K₀ : ℝ) + 2) < (N : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (hN₁.trans_le (Nat.cast_le.mpr hN1))
    rw [div_lt_iff₀ hNpos]
    have hM_real : (M : ℝ) ≤ (K₀ : ℝ) + 2 := by exact_mod_cast hM_le
    linarith
  · set n := M - 2
    have hM_eq : M = n + 2 := by omega
    have hstart_le : a (n + 1) ≤ N + k := by
      have h1 : blockStart a M ≤ N + k := blockStart_blockIdx_le a (N + k)
      have h2 : a (n + 1) ≤ blockStart a M := by
        rw [hM_eq, blockStart_succ, blockEnd_succ]; omega
      exact h2.trans h1
    have ha_le : (a (n + 1) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast hstart_le.trans (by omega : N + k ≤ 2 * N)
    have ha_pos_n : (0 : ℝ) < a (n + 1) := Nat.cast_pos.mpr (ha_pos (n + 1))
    have hdiv_lt : ((n : ℝ) + 3) / (a (n + 1) : ℝ) < ε / 2 := hK₀ n (by omega)
    calc (M : ℝ) / (N : ℝ)
        = ((n : ℝ) + 2) / (N : ℝ) := by rw [hM_eq]; push_cast; rfl
      _ ≤ 2 * (((n : ℝ) + 3) / (a (n + 1) : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hNpos ha_pos_n]; nlinarith
      _ < ε := by linarith

private theorem card_adjDiff_le_blockIdx (a : ℕ → ℕ) (ha_pos : ∀ n, 0 < a n) (k N : ℕ) :
    ((Finset.range N).filter (fun j ↦
      shiftExampleX a (j + k) ≠ shiftExampleX a (j + k + 1))).card ≤ blockIdx a (N + k) := by
  let S := (Finset.range N).filter (fun j ↦ shiftExampleX a (j + k) ≠ shiftExampleX a (j + k + 1))
  change S.card ≤ blockIdx a (N + k)
  have hstep : ∀ j, shiftExampleX a (j + k) ≠ shiftExampleX a (j + k + 1) →
      j + k + 1 = blockEnd a (blockIdx a (j + k)) := fun j hne ↦ by
    have hm_lo : blockStart a (blockIdx a (j + k)) ≤ j + k := blockStart_blockIdx_le a (j + k)
    have hm_hi : j + k < blockEnd a (blockIdx a (j + k)) := lt_blockEnd_blockIdx ha_pos (j + k)
    by_contra hnot
    have hidx : blockIdx a (j + k + 1) = blockIdx a (j + k) :=
      blockIdx_eq_of_mem_Ico a (by omega) (by omega)
    exact hne (by rw [shiftExampleX_apply, shiftExampleX_apply, hidx])
  refine (Finset.card_le_card_of_injOn (fun j ↦ blockIdx a (j + k)) ?_ ?_).trans
    (Finset.card_range _).le
  · intro j hj
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    have hjk1 := hstep j hj.2
    have hNk : N + k < blockEnd a (blockIdx a (N + k)) := lt_blockEnd_blockIdx ha_pos (N + k)
    rw [Finset.mem_coe, Finset.mem_range]
    exact (blockEnd_strictMono ha_pos).lt_iff_lt.mp (by omega : blockEnd a (blockIdx a (j + k)) < _)
  · intro j₁ hj₁ j₂ hj₂ hij
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    dsimp only at hij
    have he1 := hstep j₁ hj₁.2
    have he2 := hstep j₂ hj₂.2
    rw [hij] at he1; omega

private theorem mem_shiftAlternatingMixtures_of_null_compl
    {μ : ProbabilityMeasure (ℕ → Bool)}
    (hnull : (μ : Measure (ℕ → Bool))
      ({fun _ : ℕ ↦ false, fun _ : ℕ ↦ true}ᶜ) = 0) :
    μ ∈ shiftAlternatingMixtures := by
  rw [mem_shiftAlternatingMixtures_iff]
  let z0 : ℕ → Bool := fun _ ↦ false
  let z1 : ℕ → Bool := fun _ ↦ true
  have hne : z0 ≠ z1 := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have hmeas0 : MeasurableSet ({z0} : Set (ℕ → Bool)) := measurableSet_singleton z0
  have hmeas1 : MeasurableSet ({z1} : Set (ℕ → Bool)) := measurableSet_singleton z1
  have hmeas01 : MeasurableSet ({z0, z1} : Set (ℕ → Bool)) := hmeas1.insert z0
  let α : ℝ := (μ : Measure (ℕ → Bool)).real {z0}
  have hsum : (μ : Measure (ℕ → Bool)) {z0} + (μ : Measure (ℕ → Bool)) {z1} = 1 := by
    have huniv : (μ : Measure (ℕ → Bool)) {z0, z1} = 1 := by
      have h1 := measure_add_measure_compl hmeas01 (μ := (μ : Measure (ℕ → Bool)))
      rwa [hnull, add_zero, measure_univ] at h1
    have hpair : ({z0, z1} : Set (ℕ → Bool)) = {z0} ∪ {z1} := by ext w; simp [or_comm]
    rw [← huniv, hpair, measure_union (Set.disjoint_singleton.mpr hne) hmeas1]
  have hμ0_ne_top : (μ : Measure (ℕ → Bool)) {z0} ≠ ⊤ := measure_ne_top _ _
  have hμ1_ne_top : (μ : Measure (ℕ → Bool)) {z1} ≠ ⊤ := measure_ne_top _ _
  have hreal_sum : α + (μ : Measure (ℕ → Bool)).real {z1} = 1 := by
    dsimp [α]; rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hμ0_ne_top hμ1_ne_top, hsum, ENNReal.toReal_one]
  have hμ0_eq : (μ : Measure (ℕ → Bool)) {z0} = ENNReal.ofReal α := by
    dsimp [α]; rw [measureReal_def, ENNReal.ofReal_toReal hμ0_ne_top]
  have hμ1_eq : (μ : Measure (ℕ → Bool)) {z1} = ENNReal.ofReal (1 - α) := by
    rw [show 1 - α = (μ : Measure (ℕ → Bool)).real {z1} by linarith,
      measureReal_def, ENNReal.ofReal_toReal hμ1_ne_top]
  refine ⟨α, ⟨measureReal_nonneg, measureReal_le_one⟩, ?_⟩
  ext s hs
  have hs_inter : s ∩ {z0, z1} = (s ∩ {z0}) ∪ (s ∩ {z1}) := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hdisj : Disjoint (s ∩ {z0}) (s ∩ {z1}) :=
    (Set.disjoint_singleton.mpr hne).mono Set.inter_subset_right Set.inter_subset_right
  have hpt : ∀ z : ℕ → Bool,
      (μ : Measure (ℕ → Bool)) (s ∩ {z}) = s.indicator (fun _ ↦ (μ : Measure (ℕ → Bool)) {z}) z :=
    fun z ↦ by
      by_cases hz : z ∈ s
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.inter_singleton_eq_empty.mpr hz, measure_empty, Set.indicator_of_notMem hz]
  have hs_diff : (μ : Measure (ℕ → Bool)) (s \ {z0, z1}) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) hnull
  rw [← measure_inter_add_sdiff s hmeas01, hs_diff, add_zero, hs_inter,
    measure_union hdisj (hs.inter hmeas1), hpt z0, hpt z1, hμ0_eq, hμ1_eq,
    add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    smul_eq_mul, smul_eq_mul]
  by_cases h0 : z0 ∈ s <;> by_cases h1 : z1 ∈ s <;>
    simp [z0, z1, h0, h1, Set.indicator_of_mem, Set.indicator_of_notMem]

/-- Every distribution measure of `shiftExampleX a` under `fullShiftMap` belongs to
`shiftAlternatingMixtures`:
`distributionMeasures fullShiftMap (shiftExampleX a) ⊆ shiftAlternatingMixtures`. -/
theorem distributionMeasures_fullShift_shiftExampleX_subset {a : ℕ → ℕ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_dom : Tendsto (fun n ↦ (blockEnd a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 0)) :
    distributionMeasures fullShiftMap (shiftExampleX a) ⊆ shiftAlternatingMixtures := by
  intro μ hμ
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := mem_distributionMeasures_iff_exists_strictMono.mp hμ
  refine mem_shiftAlternatingMixtures_of_null_compl ?_
  have hcompl_eq : ({fun _ : ℕ ↦ false, fun _ : ℕ ↦ true}ᶜ : Set (ℕ → Bool)) =
      ⋃ k : ℕ, {z : ℕ → Bool | z k ≠ z (k + 1)} := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_or]
    refine ⟨fun ⟨hf, ht⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨fun h ↦ hk (by simp [h]), fun h ↦ hk (by simp [h])⟩⟩
    by_contra hconst; push Not at hconst
    have heq0 : ∀ n, z n = z 0 := fun n ↦ by
      induction n with | zero => rfl | succ n ih => exact (hconst n).symm.trans ih
    cases hz0 : z 0
    · exact hf (funext fun n ↦ (heq0 n).trans hz0)
    · exact ht (funext fun n ↦ (heq0 n).trans hz0)
  rw [hcompl_eq]
  refine measure_iUnion_null fun k ↦ ?_
  let Uk : Set (ℕ → Bool) := {z : ℕ → Bool | z k ≠ z (k + 1)}
  have hUk_open : IsOpen Uk := by
    change IsOpen ((fun z : ℕ → Bool ↦ (z k, z (k + 1))) ⁻¹' {p : Bool × Bool | p.1 ≠ p.2})
    exact IsOpen.preimage ((continuous_apply k).prodMk (continuous_apply (k + 1)))
      (isOpen_discrete _)
  let gcont : C(ℕ → Bool, ℝ) :=
    ⟨(fun p : Bool × Bool ↦ if p.1 ≠ p.2 then (1 : ℝ) else 0) ∘ fun z ↦ (z k, z (k + 1)),
      continuous_of_discreteTopology.comp ((continuous_apply k).prodMk (continuous_apply (k + 1)))⟩
  let fk : (ℕ → Bool) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact gcont
  have hfk_ind : (fk : (ℕ → Bool) → ℝ) = Uk.indicator 1 := by
    ext z; change (if z k ≠ z (k + 1) then (1 : ℝ) else 0) = _
    by_cases hz : z ∈ Uk
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
    · rw [Set.indicator_of_notMem hz]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
  have hint_lim : Tendsto (fun m ↦
      ∫ z, fk z ∂(occupationProbMeasure (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) (φ m) :
        Measure (ℕ → Bool))) atTop (𝓝 ((μ : Measure (ℕ → Bool)).real Uk)) := by
    rw [← integral_indicator_one hUk_open.measurableSet, ← hfk_ind]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim fk
  have hint_zero : Tendsto (fun m ↦
      ∫ z, fk z ∂(occupationProbMeasure (fun j ↦ fullShiftMap^[j] (shiftExampleX a)) (φ m) :
        Measure (ℕ → Bool))) atTop (𝓝 0) := by
    let ratio : ℕ → ℝ := fun N ↦ (((Finset.range N).filter (fun j ↦
      shiftExampleX a (j + k) ≠ shiftExampleX a (j + k + 1))).card : ℝ) / (N : ℝ)
    have hratio_zero : Tendsto ratio atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_blockIdx_add_div ha_pos ha_dom k)
        (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun N ↦ div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (card_adjDiff_le_blockIdx a ha_pos k N)) (Nat.cast_nonneg _))
    have hphi_top : Tendsto (fun m ↦ φ m + 1) atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
      let ⟨M, hM⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop B
      ⟨M, fun m hm ↦ by have := hM m hm; omega⟩
    refine (hratio_zero.comp hphi_top).congr fun m ↦ ?_
    rw [coe_occupationProbMeasure,
      integral_occupationMeasure_real_of_stronglyMeasurable _ _ fk.continuous.stronglyMeasurable]
    have hsum_eq : ∑ j ∈ Finset.range (φ m + 1), fk (fullShiftMap^[j] (shiftExampleX a)) =
        (((Finset.range (φ m + 1)).filter (fun j ↦
          shiftExampleX a (j + k) ≠ shiftExampleX a (j + k + 1))).card : ℝ) := by
      have hterm : ∀ j, fk (fullShiftMap^[j] (shiftExampleX a)) =
          if shiftExampleX a (j + k) ≠ shiftExampleX a (j + k + 1) then (1 : ℝ) else 0 := fun j ↦ by
        change (if fullShiftMap^[j] (shiftExampleX a) k ≠
            fullShiftMap^[j] (shiftExampleX a) (k + 1) then (1 : ℝ) else 0) = _
        rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply, add_assoc]
      simp_rw [hterm, Finset.sum_boole]
    change ratio (φ m + 1) = _
    dsimp only [ratio]; rw [hsum_eq, div_eq_inv_mul]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (tendsto_nhds_unique hint_lim hint_zero)

end ShiftAlternatingMixtures

end Papers.arxiv_2303_11487

end
