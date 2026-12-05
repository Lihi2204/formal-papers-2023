module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuuho Tanaka, "On the average hitting times
   of Cay($Z_N,\{+1,+2\}$)", arXiv:2304.02526v2, https://arxiv.org/abs/2304.02526v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.RandomWalk.DigraphWalk
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Papers.arxiv_2304_02526.MatrixInverse

import PaperLib.Combinatorics.Digraph.Circulant
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Average Hitting Times on Undirected and Directed Cayley Graphs (`arXiv:2304.02526`, Sec. 1 & 3)

Formalization of:
1. Theorem 1.1 (`\label{main}`, Doi et al., 2022) on the undirected simple-graph random walk
   $\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$ ($N \ge 5$) using `SimpleGraph.circulantGraph`
   (identified with `SimpleGraph.addCayley`) and `SimpleGraph.randomWalkKernel`.
2. The directed simple random walk Markov kernel `cayley12Kernel` on
   $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ realized directly as
   `(cayley12Digraph N).randomWalkKernel` (`Digraph.randomWalkKernel`), its translation symmetry via
   `Digraph.Iso.meanHittingTime_randomWalkKernel` and `Digraph.circulantLeftAddIso`, the Poisson
   equation $H_N \vec{h} = 2 \vec{1}$ via
   `Digraph.meanHittingTime_randomWalkKernel_eq_one_add_inv_mul_sum`, and the corrected Theorem 3.2
   formula in both paper-parallel and simplified closed forms.

## Main declarations

* `Papers.«arxiv-2304.02526».undirCayley12`, `undirCayley12_def`, `undirCayley12_eq_addCayley`,
  `undirCayley12_eq_circulantGraph`: undirected Cayley graph
  $\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$.
* `Papers.«arxiv-2304.02526».doiTime`, `doi_undirCayley12_meanHittingTime`,
  `doi_undirCayley12_meanHittingTime_toReal`: Theorem 1.1 (Doi et al., 2022) on
  `(undirCayley12 N).randomWalkKernel`.
* `Papers.«arxiv-2304.02526».cayley12Dist`, `cayley12Kernel`: one-step uniform weights and
  canonical digraph random-walk Markov kernel on $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$.
* `Papers.«arxiv-2304.02526».cayley12Kernel_meanHittingTime_add`,
  `cayley12Kernel_meanHittingTime_eq_zero_sub`, `cayley12Kernel_meanHittingTime_symm`: translation
  invariance of mean hitting times.
* `Papers.«arxiv-2304.02526».hVec`, `HMat_mulVec_hVec`, `hVec_eq_two_mul_sum_SMat`: Poisson linear
  system $H_N \vec{h} = 2 \vec{1}$ and inversion $\vec{h} = 2 S_N \vec{1}$.
* `Papers.«arxiv-2304.02526».two_mul_sum_SMat_eq_corrected`,
  `two_mul_sum_SMat_eq_simplified`: exact row sums of $2 S_N$.
* `Papers.«arxiv-2304.02526».cayley12Kernel_meanHittingTime_toReal`,
  `cayley12Kernel_meanHittingTime`, `cayley12Kernel_meanHittingTime_simplified_toReal`,
  `cayley12Kernel_meanHittingTime_simplified`: corrected Theorem 3.2 in paper-parallel and
  simplified closed forms.

## Source correspondence

* `main.tex` (`arXiv:2304.02526`):
  * Theorem 1.1, `\label{main}` (lines 134-140): `doi_undirCayley12_meanHittingTime`,
    `doi_undirCayley12_meanHittingTime_toReal`.
  * Lines 223-233: `cayley12Dist`, `cayley12Kernel`, `cayley12Kernel_meanHittingTime_symm`,
    `HMat_mulVec_hVec`, `hVec_eq_two_mul_sum_SMat`.
  * Theorem 3.2 (lines 414-420): `cayley12Kernel_meanHittingTime_toReal`,
    `cayley12Kernel_meanHittingTime`, `cayley12Kernel_meanHittingTime_simplified_toReal`,
    `cayley12Kernel_meanHittingTime_simplified`.

## Formalization Notes

* In `main.tex` lines 417-418 (Theorem 3.2), the paper states
  $h(0, l) = \frac{1}{3 J_N}(2 J_{l-1}(3 l J_{N-l-1} + 2 l J_{N-l}) +
  J_l((N + l + 3) J_{N-l-1} + (N + 3l + 1) J_{N-l}))$, which fails for all $N \ge 3$ and
  $1 \le l \le N - 2$ because lines 433-434 substituted the false identity `\ref{lj3}` and dropped
  a factor of $2$ on the third sum; the true identity is
  $\frac{1}{3 J_N}(4 l J_{l-1} J_{N-l} + 2 J_l((N + 2l) J_{N-l-1} + (N + l) J_{N-l}))
  = \frac{2}{3}(l + N \cdot 2^{N - l - 1} \frac{J_l}{J_N})$.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_02526

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators ENNReal Pointwise

/-! ### Common reachability helper along $+1$ steps on $\mathbb{Z}_N$ -/

private lemma pos_pow_apply_singleton_of_step_one {N : ℕ} [NeZero N]
    {κ : Kernel (ZMod N) (ZMod N)} (hstep : ∀ z : ZMod N, 0 < κ z {z + 1}) :
    ∀ (m : ℕ) (x : ZMod N), 0 < (κ ^ m) x {x + (m : ZMod N)}
  | 0, x => by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Nat.cast_zero, add_zero,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _)]
    exact zero_lt_one
  | m + 1, x => by
    have ih := pos_pow_apply_singleton_of_step_one hstep m x
    have h1 : 0 < (κ ^ 1) (x + (m : ZMod N)) {x + ((m + 1 : ℕ) : ZMod N)} := by
      rw [pow_one, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact hstep (x + (m : ZMod N))
    exact Kernel.pow_add_apply_pos ih h1

private lemma reachable_of_step_one {N : ℕ} [NeZero N]
    {κ : Kernel (ZMod N) (ZMod N)} (hstep : ∀ z : ZMod N, 0 < κ z {z + 1}) (q x : ZMod N) :
    ∃ n : ℕ, 0 < (κ ^ n) x {q} := by
  refine ⟨(q - x).val, ?_⟩
  have h := pos_pow_apply_singleton_of_step_one hstep (q - x).val x
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

/-! ### Theorem 1.1 (Doi et al., 2022) on $\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$ -/

/-- The undirected Cayley graph $\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$, realized as the
canonical circulant graph `SimpleGraph.circulantGraph {(1 : ZMod N), 2}`. -/
abbrev undirCayley12 (N : ℕ) : SimpleGraph (ZMod N) :=
  SimpleGraph.circulantGraph {(1 : ZMod N), 2}

/-- Identification of `undirCayley12 N` with `SimpleGraph.addCayley {(1 : ZMod N), -1, 2, -2}`. -/
lemma undirCayley12_def (N : ℕ) :
    undirCayley12 N = SimpleGraph.addCayley {(1 : ZMod N), -1, 2, -2} := by
  have hset : ({(1 : ZMod N), 2} ∪ -{(1 : ZMod N), 2} : Set (ZMod N)) = {1, -1, 2, -2} := by
    ext z
    simp only [Set.mem_union, Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff,
      neg_eq_iff_eq_neg]
    tauto
  rw [undirCayley12, SimpleGraph.circulantGraph_eq_symm, hset]
  ext u v
  rw [SimpleGraph.circulantGraph_adj, SimpleGraph.addCayley_adj, neg_add_eq_sub, neg_add_eq_sub,
    or_comm]

/-- Identification of `undirCayley12 N` with `SimpleGraph.addCayley {1, -1, 2, -2}`. -/
theorem undirCayley12_eq_addCayley (N : ℕ) :
    undirCayley12 N = SimpleGraph.addCayley {(1 : ZMod N), -1, 2, -2} :=
  undirCayley12_def N

/-- Identification of `undirCayley12 N` with `SimpleGraph.circulantGraph {1, 2}`. -/
theorem undirCayley12_eq_circulantGraph (N : ℕ) :
    undirCayley12 N = SimpleGraph.circulantGraph {(1 : ZMod N), 2} :=
  rfl

private lemma zmod_nat_ne_zero {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) : (k : ZMod N) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hle : N ≤ k := Nat.le_of_dvd (by omega) h
  omega

private lemma undirCayley12_adj_iff {N : ℕ} (hN : 5 ≤ N) (x y : ZMod N) :
    (undirCayley12 N).Adj x y ↔ y = x + 1 ∨ y = x - 1 ∨ y = x + 2 ∨ y = x - 2 := by
  rw [undirCayley12, SimpleGraph.circulantGraph_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : (1 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := N) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := N) (k := 2) (by omega) (by omega)
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · right; left; linear_combination -h
    · right; right; right; linear_combination -h
    · left; linear_combination h
    · right; right; left; linear_combination h
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨fun h ↦ h1 (by linear_combination -h), Or.inr (Or.inl (by ring))⟩
    · exact ⟨fun h ↦ h1 (by linear_combination h), Or.inl (Or.inl (by ring))⟩
    · exact ⟨fun h ↦ h2 (by linear_combination -h), Or.inr (Or.inr (by ring))⟩
    · exact ⟨fun h ↦ h2 (by linear_combination h), Or.inl (Or.inr (by ring))⟩

private lemma undirCayley12_neighbors_pairwise_ne {N : ℕ} (hN : 5 ≤ N) (x : ZMod N) :
    x + 1 ≠ x - 1 ∧ x + 1 ≠ x + 2 ∧ x + 1 ≠ x - 2 ∧
      x - 1 ≠ x + 2 ∧ x - 1 ≠ x - 2 ∧ x + 2 ≠ x - 2 := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := N) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := N) (k := 2) (by omega) (by omega)
  have h3 : (3 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := N) (k := 3) (by omega) (by omega)
  have h4 : (4 : ZMod N) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := N) (k := 4) (by omega) (by omega)
  refine ⟨fun h ↦ h2 (by linear_combination h), fun h ↦ h1 (by linear_combination -h),
    fun h ↦ h3 (by linear_combination h), fun h ↦ h3 (by linear_combination -h),
    fun h ↦ h1 (by linear_combination h), fun h ↦ h4 (by linear_combination h)⟩

private lemma undirCayley12_vertexConductance {N : ℕ} [NeZero N] (hN : 5 ≤ N) (x : ZMod N) :
    vertexConductance (undirCayley12 N).unitConductance x = 4 := by
  rw [SimpleGraph.vertexConductance_unitConductance]
  have hset : (undirCayley12 N).neighborSet x = {x + 1, x - 1, x + 2, x - 2} := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, undirCayley12_adj_iff hN, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rcases undirCayley12_neighbors_pairwise_ne hN x with ⟨h12, h13, h14, h23, h24, h34⟩
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · norm_num
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma undirCayley12_randomWalkKernel_singleton {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    (x y : ZMod N) :
    (undirCayley12 N).randomWalkKernel x {y} =
      if y = x + 1 ∨ y = x - 1 ∨ y = x + 2 ∨ y = x - 2 then (4⁻¹ : ℝ≥0∞) else 0 := by
  rw [SimpleGraph.randomWalkKernel_def,
    ProbabilityTheory.conductanceKernel_apply_singleton_of_pos
      (by rw [undirCayley12_vertexConductance hN]; norm_num),
    undirCayley12_vertexConductance hN]
  by_cases hy : y = x + 1 ∨ y = x - 1 ∨ y = x + 2 ∨ y = x - 2
  · have hadj : (undirCayley12 N).Adj x y := (undirCayley12_adj_iff hN x y).mpr hy
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, SimpleGraph.unitConductance_of_adj hadj,
      NNReal.coe_one, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  · have hnadj : ¬ (undirCayley12 N).Adj x y := by rwa [undirCayley12_adj_iff hN]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, SimpleGraph.unitConductance_of_not_adj hnadj]
    simp

private lemma lintegral_undirCayley12_randomWalkKernel {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    (x : ZMod N) (f : ZMod N → ℝ≥0∞) :
    ∫⁻ y, f y ∂((undirCayley12 N).randomWalkKernel x) =
      (4⁻¹ : ℝ≥0∞) * (f (x + 1) + f (x - 1) + f (x + 2) + f (x - 2)) := by
  rw [lintegral_fintype]
  simp_rw [undirCayley12_randomWalkKernel_singleton hN, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt :
      Finset.univ.filter (fun y : ZMod N ↦ y = x + 1 ∨ y = x - 1 ∨ y = x + 2 ∨ y = x - 2) =
        {x + 1, x - 1, x + 2, x - 2} := by
    ext y
    simp
  rcases undirCayley12_neighbors_pairwise_ne hN x with ⟨h12, h13, h14, h23, h24, h34⟩
  rw [hfilt, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
    Finset.sum_singleton]
  ring

/-- Closed-form hitting-time profile of Doi et al. (2022) on
$\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$:
$\frac{2}{5}\left(l(N - l) + 2 N \frac{F_l F_{N-l}}{F_N}\right)$. -/
noncomputable def doiTime (N l : ℕ) : ℝ :=
  (2 / 5 : ℝ) *
    ((l : ℝ) * ((N : ℝ) - (l : ℝ)) +
      2 * (N : ℝ) * ((Nat.fib l : ℝ) * (Nat.fib (N - l) : ℝ) / (Nat.fib N : ℝ)))

/-- Definitional unfolding of `doiTime`. -/
lemma doiTime_def (N l : ℕ) :
    doiTime N l = (2 / 5 : ℝ) *
      ((l : ℝ) * ((N : ℝ) - (l : ℝ)) +
        2 * (N : ℝ) * ((Nat.fib l : ℝ) * (Nat.fib (N - l) : ℝ) / (Nat.fib N : ℝ))) := by rfl

private lemma doiTime_zero (N : ℕ) : doiTime N 0 = 0 := by simp [doiTime_def]

private lemma doiTime_self (N : ℕ) : doiTime N N = 0 := by simp [doiTime_def]

private lemma doiTime_nonneg {N l : ℕ} (hl : l ≤ N) : 0 ≤ doiTime N l := by
  rw [doiTime_def]
  have hNl : (0 : ℝ) ≤ (N : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hl)
  positivity

private lemma doiTime_symm {N k : ℕ} (hk : k ≤ N) : doiTime N (N - k) = doiTime N k := by
  rw [doiTime_def, doiTime_def, Nat.sub_sub_self hk, Nat.cast_sub hk]
  ring

private lemma doiTime_interior_step {N k : ℕ} (hN : 5 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N - 2) :
    doiTime N k =
      1 + (doiTime N (k - 1) + doiTime N (k + 1) +
        doiTime N (k - 2) + doiTime N (k + 2)) / 4 := by
  have hFN : (Nat.fib N : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have hfib := fib_four_neighbor_identity (R := ℝ) hk2 (by omega : 2 ≤ N - k)
  rw [show N - k + 1 = N - (k - 1) by omega, show N - k - 1 = N - (k + 1) by omega,
    show N - k + 2 = N - (k - 2) by omega, show N - k - 2 = N - (k + 2) by omega] at hfib
  rw [doiTime_def, doiTime_def, doiTime_def, doiTime_def, doiTime_def,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_add,
    Nat.cast_add]
  push_cast
  field_simp [hFN]
  linear_combination -4 * (N : ℝ) * hfib

private lemma doiTime_one_step {N : ℕ} (hN : 5 ≤ N) :
    doiTime N 1 =
      1 + (doiTime N 0 + doiTime N 2 + doiTime N (N - 1) + doiTime N 3) / 4 := by
  have hFN : (Nat.fib N : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  rw [doiTime_symm (by omega : 1 ≤ N), doiTime_zero, doiTime_def, doiTime_def, doiTime_def]
  have hb := fib_boundary_identity (R := ℝ) (by omega : 3 ≤ N)
  have hf1 : (Nat.fib 1 : ℝ) = 1 := by norm_num
  have hf2 : (Nat.fib 2 : ℝ) = 1 := by norm_num
  have hf3 : (Nat.fib 3 : ℝ) = 2 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.fib_add_two, Nat.fib_one, Nat.fib_two]
    norm_num
  rw [hf1, hf2, hf3]
  push_cast
  field_simp [hFN]
  linear_combination 4 * (N : ℝ) * hb

private lemma zmod_val_sub_one_of_pos {N : ℕ} [NeZero N] {z : ZMod N} (hz : z ≠ 0) :
    (z - 1).val = z.val - 1 := by
  have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
  have hlt : z.val < N := ZMod.val_lt z
  have hcast : z - 1 = ((z.val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_val_add_one {N : ℕ} [NeZero N] (z : ZMod N) :
    (z + 1).val = if z.val + 1 = N then 0 else z.val + 1 := by
  have hlt : z.val < N := ZMod.val_lt z
  have hcast : z + 1 = ((z.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast]
  split_ifs with h
  · rw [h, ZMod.natCast_self, ZMod.val_zero]
  · exact ZMod.val_natCast_of_lt (by omega)

private lemma zmod_val_sub_two_of_pos {N : ℕ} (hN : 5 ≤ N) {z : ZMod N} (hz : z ≠ 0) :
    (z - 2).val = if z.val = 1 then N - 1 else z.val - 2 := by
  have : NeZero N := ⟨by omega⟩
  have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
  have hlt : z.val < N := ZMod.val_lt z
  split_ifs with hz1
  · have hcast : z - 2 = ((N - 1 : ℕ) : ZMod N) := by
      rw [← ZMod.natCast_zmod_val z, hz1, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ N),
        ZMod.natCast_self]
      ring
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  · have hcast : z - 2 = ((z.val - 2 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub (by omega : 2 ≤ z.val), ZMod.natCast_zmod_val]
      norm_num
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_val_add_two {N : ℕ} (hN : 5 ≤ N) (z : ZMod N) :
    (z + 2).val =
      if z.val + 2 = N then 0
      else if z.val + 1 = N then 1
      else z.val + 2 := by
  have : NeZero N := ⟨by omega⟩
  have hlt : z.val < N := ZMod.val_lt z
  have hcast : z + 2 = ((z.val + 2 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    norm_num
  rw [hcast]
  split_ifs with h2 h1
  · rw [h2, ZMod.natCast_self, ZMod.val_zero]
  · have h1' : ((z.val + 2 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
      rw [show z.val + 2 = (z.val + 1) + 1 by omega, h1, Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [h1', ZMod.val_natCast_of_lt (by omega)]
  · exact ZMod.val_natCast_of_lt (by omega)

/-- Exact `ℝ≥0∞`-valued mean hitting time of Doi et al. (2022) from `0` to `(l : ZMod N)` on
$\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$ for $N \ge 5$ and $l \le N$. -/
theorem doi_undirCayley12_meanHittingTime {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    {l : ℕ} (hl : l ≤ N) :
    (undirCayley12 N).randomWalkKernel.meanHittingTime 0 (l : ZMod N) =
      ENNReal.ofReal (doiTime N l) := by
  rw [ProbabilityTheory.Kernel.meanHittingTime_def]
  set q : ZMod N := (l : ZMod N)
  let g : ZMod N → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (doiTime N (q - x).val)
  have hreach : ∀ x : ZMod N, ∃ n : ℕ, 0 < ((undirCayley12 N).randomWalkKernel ^ n) x {q} :=
    reachable_of_step_one (fun z ↦ by
      rw [undirCayley12_randomWalkKernel_singleton hN,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
      norm_num) q
  have hpoisson : ∀ x ∉ ({q} : Set (ZMod N)),
      g x = 1 + ∫⁻ y, g y ∂((undirCayley12 N).randomWalkKernel x) := fun x hx ↦ by
    have hxq : x ≠ q := Set.mem_singleton_iff.not.mp hx
    have hqz : q - x ≠ 0 := sub_ne_zero.mpr hxq.symm
    set k : ℕ := (q - x).val
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ hqz ((ZMod.val_eq_zero _).mp h)
    have hk_lt : k < N := ZMod.val_lt _
    have hs1 : (q - (x + 1)).val = k - 1 := by
      rw [show q - (x + 1) = (q - x) - 1 by ring, zmod_val_sub_one_of_pos hqz]
    have hs2 : (q - (x - 1)).val = if k + 1 = N then 0 else k + 1 := by
      rw [show q - (x - 1) = (q - x) + 1 by ring, zmod_val_add_one]
    have hs3 : (q - (x + 2)).val = if k = 1 then N - 1 else k - 2 := by
      rw [show q - (x + 2) = (q - x) - 2 by ring, zmod_val_sub_two_of_pos hN hqz]
    have hs4 : (q - (x - 2)).val =
        if k + 2 = N then 0 else if k + 1 = N then 1 else k + 2 := by
      rw [show q - (x - 2) = (q - x) + 2 by ring, zmod_val_add_two hN]
    rw [lintegral_undirCayley12_randomWalkKernel hN]
    dsimp only [g]
    rw [hs1, hs2, hs3, hs4]
    have hnn : ∀ m ≤ N, 0 ≤ doiTime N m := fun _ hm ↦ doiTime_nonneg hm
    have heq_real :
        doiTime N k =
          1 + (doiTime N (k - 1) +
            doiTime N (if k + 1 = N then 0 else k + 1) +
            doiTime N (if k = 1 then N - 1 else k - 2) +
            doiTime N (if k + 2 = N then 0 else if k + 1 = N then 1 else k + 2)) / 4 := by
      by_cases hk1 : k = 1
      · rw [hk1]
        have h1N : ¬ (1 + 1 = N) := by omega
        have h2N : ¬ (1 + 2 = N) := by omega
        simp only [h1N, h2N, ↓reduceIte, Nat.sub_self]
        exact doiTime_one_step hN
      · by_cases hkN1 : k + 1 = N
        · have h2N : ¬ (k + 2 = N) := by omega
          simp only [hk1, hkN1, h2N, ↓reduceIte]
          have h0 : k = N - 1 := by omega
          rw [h0, show N - 1 - 1 = N - 2 by omega, show N - 1 - 2 = N - 3 by omega,
            doiTime_symm (by omega : 1 ≤ N), doiTime_symm (by omega : 2 ≤ N),
            doiTime_symm (by omega : 3 ≤ N)]
          have hone := doiTime_one_step hN
          rw [doiTime_symm (by omega : 1 ≤ N)] at hone
          linarith [hone]
        · simp only [hk1, hkN1, ↓reduceIte]
          have hb4 : doiTime N (if k + 2 = N then 0 else k + 2) = doiTime N (k + 2) := by
            split_ifs with h2
            · rw [h2, doiTime_zero, doiTime_self]
            · rfl
          rw [hb4]
          exact doiTime_interior_step hN (by omega) (by omega)
    have hle1 : k - 1 ≤ N := by omega
    have hle2 : (if k + 1 = N then 0 else k + 1) ≤ N := by split_ifs <;> omega
    have hle3 : (if k = 1 then N - 1 else k - 2) ≤ N := by split_ifs <;> omega
    have hle4 : (if k + 2 = N then 0 else if k + 1 = N then 1 else k + 2) ≤ N := by
      split_ifs <;> omega
    rw [heq_real, ENNReal.ofReal_add zero_le_one
        (div_nonneg (add_nonneg (add_nonneg (add_nonneg (hnn _ hle1) (hnn _ hle2)) (hnn _ hle3))
          (hnn _ hle4)) (by norm_num)),
      ENNReal.ofReal_one, div_eq_inv_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num), show ENNReal.ofReal (4 : ℝ) = 4 by norm_num,
      ENNReal.ofReal_add (add_nonneg (add_nonneg (hnn _ hle1) (hnn _ hle2)) (hnn _ hle3))
        (hnn _ hle4),
      ENNReal.ofReal_add (add_nonneg (hnn _ hle1) (hnn _ hle2)) (hnn _ hle3),
      ENNReal.ofReal_add (hnn _ hle1) (hnn _ hle2)]
  have hmain := ProbabilityTheory.Kernel.eq_meanSetHittingTime_of_finite
    (undirCayley12 N).randomWalkKernel (measurableSet_singleton q)
    (measurable_of_countable g) (fun x ↦ ENNReal.ofReal_ne_top)
    (fun x hx ↦ by
      dsimp only [g]
      rw [Set.mem_singleton_iff.mp hx, sub_self, ZMod.val_zero, doiTime_zero, ENNReal.ofReal_zero])
    hpoisson hreach 0
  have h0 : g 0 = ENNReal.ofReal (doiTime N l) := by
    dsimp only [g]
    rw [sub_zero]
    rcases eq_or_lt_of_le hl with rfl | hlt
    · simp only [q, ZMod.natCast_self, ZMod.val_zero, doiTime_zero, doiTime_self]
    · simp only [q, ZMod.val_natCast_of_lt hlt]
  exact hmain.symm.trans h0

/-- Real-valued mean hitting time of Doi et al. (2022) from `0` to `(l : ZMod N)` on
$\mathrm{Cay}(\mathbb{Z}_N, \{\pm 1, \pm 2\})$ for $N \ge 5$ and $l \le N$. -/
theorem doi_undirCayley12_meanHittingTime_toReal {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    {l : ℕ} (hl : l ≤ N) :
    ((undirCayley12 N).randomWalkKernel.meanHittingTime 0 (l : ZMod N)).toReal =
      (2 / 5 : ℝ) *
        ((l : ℝ) * ((N : ℝ) - (l : ℝ)) +
          2 * (N : ℝ) * ((Nat.fib l : ℝ) * (Nat.fib (N - l) : ℝ) / (Nat.fib N : ℝ))) := by
  have h := doi_undirCayley12_meanHittingTime hN hl
  rw [h, ENNReal.toReal_ofReal (doiTime_nonneg hl), doiTime_def]

/-! ### Directed simple random walk kernel on $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ -/

/-- One-step uniform transition weights from `x` to `{x + 1, x + 2}` on `ZMod N`. -/
noncomputable def cayley12Dist (N : ℕ) (x y : ZMod N) : ℝ :=
  (if y = x + 1 then (1 / 2 : ℝ) else 0) + (if y = x + 2 then (1 / 2 : ℝ) else 0)

/-- Definitional unfolding of `cayley12Dist`. -/
lemma cayley12Dist_def (N : ℕ) (x y : ZMod N) :
    cayley12Dist N x y =
      (if y = x + 1 then (1 / 2 : ℝ) else 0) + (if y = x + 2 then (1 / 2 : ℝ) else 0) := by rfl

/-- For every `N ≥ 1` and `x : ZMod N`, `cayley12Dist N x` is a probability distribution via
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_cayley12Dist (N : ℕ) [NeZero N] (x : ZMod N) :
    IsProbDist (cayley12Dist N x) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [cayley12Dist_def]
    split_ifs <;> norm_num
  · simp only [cayley12Dist_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num

/-- The simple random walk Markov kernel on the directed Cayley graph
$\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$, realized via `Digraph.randomWalkKernel`. -/
noncomputable abbrev cayley12Kernel (N : ℕ) [NeZero N] : Kernel (ZMod N) (ZMod N) :=
  (cayley12Digraph N).randomWalkKernel

private lemma cayley12Digraph_filter_adj {N : ℕ} [NeZero N]
    [DecidableRel (cayley12Digraph N).Adj] (x : ZMod N) :
    Finset.univ.filter ((cayley12Digraph N).Adj x) = {x + 1, x + 2} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact cayley12Digraph_adj N x y

/-- Singleton transition probability for `cayley12Kernel N`. -/
theorem cayley12Kernel_apply_singleton (N : ℕ) [NeZero N] (x y : ZMod N) :
    cayley12Kernel N x {y} = ENNReal.ofReal (cayley12Dist N x y) := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rcases eq_or_lt_of_le hN1 with rfl | hN2
  · have hx1 : x + 1 = x := Subsingleton.elim _ _
    have hx2 : x + 2 = x := Subsingleton.elim _ _
    have hyx : y = x := Subsingleton.elim _ _
    have hdeg : (cayley12Digraph 1).outDegree x = 1 := by
      rw [Digraph.outDegree_eq_ncard, cayley12Digraph_outNeighborSet, hx1, hx2,
        Set.pair_eq_singleton, Set.ncard_singleton]
    have hadj : (cayley12Digraph 1).Adj x y := by rw [cayley12Digraph_adj]; left; rw [hyx, hx1]
    rw [cayley12Kernel, Digraph.randomWalkKernel_apply_singleton_of_adj hadj, hdeg,
      cayley12Dist_def, hyx, hx1, hx2]
    norm_num
  · have hN : 2 ≤ N := hN2
    have hdeg : (cayley12Digraph N).outDegree x = 2 := cayley12Digraph_outDegree hN x
    have hne : x + 1 ≠ x + 2 := add_one_ne_add_two hN x
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    by_cases h1 : y = x + 1
    · subst h1
      have hadj : (cayley12Digraph N).Adj x (x + 1) :=
        (cayley12Digraph_adj N x (x + 1)).mpr (.inl rfl)
      rw [cayley12Kernel, Digraph.randomWalkKernel_apply_singleton_of_adj hadj, hdeg,
        cayley12Dist_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero, hhalf, Nat.cast_ofNat]
    · by_cases h2 : y = x + 2
      · subst h2
        have hadj : (cayley12Digraph N).Adj x (x + 2) :=
          (cayley12Digraph_adj N x (x + 2)).mpr (.inr rfl)
        rw [cayley12Kernel, Digraph.randomWalkKernel_apply_singleton_of_adj hadj, hdeg,
          cayley12Dist_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add, hhalf, Nat.cast_ofNat]
      · have hnadj : ¬ (cayley12Digraph N).Adj x y := by
          rw [cayley12Digraph_adj]
          exact not_or.mpr ⟨h1, h2⟩
        rw [cayley12Kernel, Digraph.randomWalkKernel_apply_singleton_of_not_adj (by omega) hnadj,
          cayley12Dist_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero, ENNReal.ofReal_zero]

/-- Characterization of `cayley12Kernel` via `isProbDist_cayley12Dist`. -/
lemma cayley12Kernel_def (N : ℕ) [NeZero N] :
    cayley12Kernel N =
      Kernel.ofFunOfCountable fun x ↦ (isProbDist_cayley12Dist N x).toPMF.toMeasure := by
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
  rw [cayley12Kernel_apply_singleton]
  change ENNReal.ofReal (cayley12Dist N x y) =
    (isProbDist_cayley12Dist N x).toPMF.toMeasure {y}
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply]

/-- One-step Lebesgue expectation against `cayley12Kernel N x`. -/
theorem lintegral_cayley12Kernel (N : ℕ) [NeZero N] (x : ZMod N) (f : ZMod N → ℝ≥0∞) :
    ∫⁻ y, f y ∂(cayley12Kernel N x) = (2⁻¹ : ℝ≥0∞) * f (x + 1) + (2⁻¹ : ℝ≥0∞) * f (x + 2) := by
  classical
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rcases eq_or_lt_of_le hN1 with rfl | hN2
  · have hx1 : x + 1 = x := Subsingleton.elim _ _
    have hx2 : x + 2 = x := Subsingleton.elim _ _
    have hdeg : (cayley12Digraph 1).outDegree x = 1 := by
      rw [Digraph.outDegree_eq_ncard, cayley12Digraph_outNeighborSet, hx1, hx2,
        Set.pair_eq_singleton, Set.ncard_singleton]
    rw [cayley12Kernel, Digraph.lintegral_randomWalkKernel_of_outDegree_pos (by omega), hdeg,
      cayley12Digraph_filter_adj, hx1, hx2, Finset.pair_eq_singleton, Finset.sum_singleton]
    simp only [Nat.cast_one, inv_one, one_mul, ← add_mul, ENNReal.inv_two_add_inv_two]
  · have hN : 2 ≤ N := hN2
    have hdeg : (cayley12Digraph N).outDegree x = 2 := cayley12Digraph_outDegree hN x
    rw [cayley12Kernel, Digraph.lintegral_randomWalkKernel_of_outDegree_pos (by omega), hdeg,
      cayley12Digraph_filter_adj, Finset.sum_pair (add_one_ne_add_two hN x), Nat.cast_ofNat,
      mul_add]

/-! ### Reachability, finiteness, and translation symmetry -/

/-- Every state `y` is reachable from `x` with finite mean hitting time under `cayley12Kernel N`. -/
theorem cayley12Kernel_meanHittingTime_ne_top (N : ℕ) [NeZero N] (x y : ZMod N) :
    (cayley12Kernel N).meanHittingTime x y ≠ ⊤ := by
  have hreach : ∀ z : ZMod N, ∃ n : ℕ, 0 < ((cayley12Kernel N) ^ n) z {y} :=
    reachable_of_step_one (fun z ↦ by
      rw [cayley12Kernel,
        Digraph.randomWalkKernel_apply_singleton_of_adj
          ((cayley12Digraph_adj N z (z + 1)).mpr (.inl rfl))]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) y
  rw [Kernel.meanHittingTime_def]
  exact (cayley12Kernel N).meanSetHittingTime_ne_top_of_finite (measurableSet_singleton y) hreach x

/-- Shift-invariance `(x + d, y + d) ↦ (x, y)` of mean hitting times on `cayley12Kernel N`,
obtained from `Digraph.Iso.meanHittingTime_randomWalkKernel` applied to
`Digraph.circulantLeftAddIso`. -/
theorem cayley12Kernel_meanHittingTime_add (N : ℕ) [NeZero N] (x y d : ZMod N) :
    (cayley12Kernel N).meanHittingTime (x + d) (y + d) =
      (cayley12Kernel N).meanHittingTime x y := by
  have hcirc : cayley12Digraph N = Digraph.circulant {(1 : ZMod N), (2 : ZMod N)} := by
    ext u v
    simp only [cayley12Digraph_adj, Digraph.circulant_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · left; ring
      · right; ring
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
  have h :=
    (Digraph.circulantLeftAddIso {(1 : ZMod N), (2 : ZMod N)} d).meanHittingTime_randomWalkKernel
      x y
  dsimp only [cayley12Kernel]
  rw [hcirc]
  simpa [add_comm] using h

/-- Translation reduction `h(x, y) = h(0, y - x)`. -/
theorem cayley12Kernel_meanHittingTime_eq_zero_sub (N : ℕ) [NeZero N] (x y : ZMod N) :
    (cayley12Kernel N).meanHittingTime x y =
      (cayley12Kernel N).meanHittingTime 0 (y - x) := by
  have h := cayley12Kernel_meanHittingTime_add N x y (-x)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h
  exact h.symm

/-- Translation symmetry identities:
$h(0, l) = h(k, k + l) = h(k + N - l, k)$ for all $k, l \in \mathbb{Z}_N$. -/
theorem cayley12Kernel_meanHittingTime_symm (N : ℕ) [NeZero N] (k l : ZMod N) :
    (cayley12Kernel N).meanHittingTime 0 l = (cayley12Kernel N).meanHittingTime k (k + l) ∧
      (cayley12Kernel N).meanHittingTime 0 l =
        (cayley12Kernel N).meanHittingTime (k + (N : ZMod N) - l) k := by
  constructor
  · rw [cayley12Kernel_meanHittingTime_eq_zero_sub N k (k + l), add_sub_cancel_left]
  · rw [cayley12Kernel_meanHittingTime_eq_zero_sub N (k + (N : ZMod N) - l) k,
      ZMod.natCast_self, add_zero, sub_sub_cancel]

/-! ### Linear Poisson system $H_N \vec{h} = 2 \vec{1}$ and matrix inversion -/

/-- Column vector $\vec{h}$ with entries $h_i = h(\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\}); 0, i+1)$
for $i \in \mathrm{Fin}(N - 1)$. -/
noncomputable def hVec (N : ℕ) [NeZero N] (i : Fin (N - 1)) : ℝ :=
  ((cayley12Kernel N).meanHittingTime 0 (submatrixIdx N i)).toReal

/-- Definitional unfolding of `hVec`. -/
lemma hVec_def (N : ℕ) [NeZero N] (i : Fin (N - 1)) :
    hVec N i = ((cayley12Kernel N).meanHittingTime 0 (submatrixIdx N i)).toReal := by rfl

/-- First-step Poisson matrix equation $H_N \vec{h} = 2 \vec{1}$ for $N \ge 2$. -/
theorem HMat_mulVec_hVec {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    HMat N *ᵥ hVec N = fun _ ↦ 2 := by
  classical
  ext i
  rw [HMat_mulVec_apply hN]
  set l : ZMod N := submatrixIdx N i
  have hl0 : l ≠ 0 := submatrixIdx_ne_zero hN i
  have hstep :
      (cayley12Kernel N).meanHittingTime 0 l =
        1 + (2⁻¹ : ℝ≥0∞) * (cayley12Kernel N).meanHittingTime 0 (l - 1) +
          (2⁻¹ : ℝ≥0∞) * (cayley12Kernel N).meanHittingTime 0 (l - 2) := by
    have hdeg : (cayley12Digraph N).outDegree 0 = 2 := cayley12Digraph_outDegree hN 0
    have hpois := (cayley12Digraph N).meanHittingTime_randomWalkKernel_eq_one_add_inv_mul_sum
      hl0.symm (by omega)
    rw [hdeg, Nat.cast_ofNat, ← Finset.sum_filter, cayley12Digraph_filter_adj,
      Finset.sum_pair (add_one_ne_add_two hN 0), zero_add, zero_add, mul_add, ← add_assoc]
      at hpois
    dsimp only [cayley12Kernel]
    rw [hpois,
      cayley12Kernel_meanHittingTime_eq_zero_sub N 1 l,
      cayley12Kernel_meanHittingTime_eq_zero_sub N 2 l]
  have ht1 : (2⁻¹ : ℝ≥0∞) * (cayley12Kernel N).meanHittingTime 0 (l - 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      (cayley12Kernel_meanHittingTime_ne_top N 0 (l - 1))
  have ht2 : (2⁻¹ : ℝ≥0∞) * (cayley12Kernel N).meanHittingTime 0 (l - 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      (cayley12Kernel_meanHittingTime_ne_top N 0 (l - 2))
  have hreal :
      ((cayley12Kernel N).meanHittingTime 0 l).toReal =
        1 + (2 : ℝ)⁻¹ * ((cayley12Kernel N).meanHittingTime 0 (l - 1)).toReal +
          (2 : ℝ)⁻¹ * ((cayley12Kernel N).meanHittingTime 0 (l - 2)).toReal := by
    have hto := congrArg ENNReal.toReal hstep
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ht1⟩) ht2,
      ENNReal.toReal_add ENNReal.one_ne_top ht1, ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hto
    exact hto
  have hb1 : (if i.val = 0 then 0 else hVec N ⟨i.val - 1, by omega⟩) =
      ((cayley12Kernel N).meanHittingTime 0 (l - 1)).toReal := by
    split_ifs with hi0
    · have hl1 : l = 1 := by simp [l, submatrixIdx_apply, hi0]
      rw [hl1, sub_self, Kernel.meanHittingTime_self, ENNReal.toReal_zero]
    · rw [hVec_def]
      congr 2
      simp only [l, submatrixIdx_apply]
      rw [show i.val - 1 + 1 = i.val by omega, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hb2 :
      (if i.val = 0 then hVec N ⟨N - 2, by omega⟩
        else if i.val = 1 then 0
        else hVec N ⟨i.val - 2, by omega⟩) =
      ((cayley12Kernel N).meanHittingTime 0 (l - 2)).toReal := by
    split_ifs with hi0 hi1
    · rw [hVec_def]
      congr 2
      simp only [l, submatrixIdx_apply, hi0, zero_add, Nat.cast_one]
      rw [show N - 2 + 1 = N - 1 by omega, Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self]
      ring
    · have hl2 : l = 2 := by simp [l, submatrixIdx_apply, hi1]
      rw [hl2, sub_self, Kernel.meanHittingTime_self, ENNReal.toReal_zero]
    · rw [hVec_def]
      congr 2
      simp only [l, submatrixIdx_apply]
      rw [show i.val - 2 + 1 = i.val - 1 by omega,
        Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_add, Nat.cast_one]
      ring
  rw [hb1, hb2, hVec_def]
  change 2 * ((cayley12Kernel N).meanHittingTime 0 l).toReal -
      ((cayley12Kernel N).meanHittingTime 0 (l - 1)).toReal -
      ((cayley12Kernel N).meanHittingTime 0 (l - 2)).toReal = 2
  linarith

/-- Inversion formula $\vec{h} = 2 S_N \vec{1}$ for $N \ge 2$. -/
theorem hVec_eq_two_mul_sum_SMat {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin (N - 1)) :
    hVec N i = 2 * ∑ j : Fin (N - 1), SMat N i j := by
  have hmul : hVec N = SMat N *ᵥ (fun _ ↦ 2) := by
    calc hVec N = (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) *ᵥ hVec N :=
          (Matrix.one_mulVec (hVec N)).symm
      _ = (SMat N * HMat N) *ᵥ hVec N := by rw [SMat_mul_HMat_of_two_le hN]
      _ = SMat N *ᵥ (HMat N *ᵥ hVec N) := (Matrix.mulVec_mulVec (hVec N) (SMat N) (HMat N)).symm
      _ = SMat N *ᵥ (fun _ ↦ 2) := by rw [HMat_mulVec_hVec hN]
  have hi := congrFun hmul i
  rw [Matrix.mulVec, dotProduct] at hi
  simpa [Finset.mul_sum, mul_comm] using hi

/-! ### Row-sum evaluation of $2 S_N$ and Theorem 3.2 (corrected) -/

private lemma SMat_two_cases_nat {N l k : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hlN : l ≤ N - 1)
    (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    SMat N ⟨l - 1, by omega⟩ ⟨k - 1, by omega⟩ =
      if k ≤ l then
        ((jacobsthal (l - k + 1) : ℝ) * (2 : ℝ) ^ (N - l + k - 2) -
          (-1 : ℝ) ^ (l + k) * (jacobsthal (k - 1) : ℝ) * (jacobsthal (N - l - 1) : ℝ)) /
          (jacobsthal N : ℝ)
      else
        ((jacobsthal l : ℝ) * (jacobsthal (N - k) : ℝ) * (2 : ℝ) ^ (k - l - 1)) /
          (jacobsthal N : ℝ) := by
  rw [SMat_eq_twoCases hN]
  dsimp only
  rw [show l - 1 + 1 = l by omega, show k - 1 + 1 = k by omega]

private lemma sum_Icc_piecewise_split {N l : ℕ} (hl1 : 1 ≤ l) (hl_lt : l < N - 1)
    (g1 g2 : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (N - 1), (if k ≤ l then g1 k else g2 k) =
      (∑ k ∈ Finset.Icc 1 l, g1 k) + g2 (l + 1) + ∑ k ∈ Finset.Icc (l + 2) (N - 1), g2 k := by
  have hpart : Finset.Icc 1 (N - 1) = Finset.Icc 1 l ∪ Finset.Icc (l + 1) (N - 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) (N - 1)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hins : Finset.Icc (l + 1) (N - 1) = insert (l + 1) (Finset.Icc (l + 2) (N - 1)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hpart, Finset.sum_union hdisj, hins,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hL : ∑ k ∈ Finset.Icc 1 l, (if k ≤ l then g1 k else g2 k) = ∑ k ∈ Finset.Icc 1 l, g1 k :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).2 h
  have hR : ∑ k ∈ Finset.Icc (l + 2) (N - 1), (if k ≤ l then g1 k else g2 k) =
      ∑ k ∈ Finset.Icc (l + 2) (N - 1), g2 k :=
    Finset.sum_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [hL, hR, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  ring

/-- Simplified row-sum identity
$2 \sum_{j=1}^{N-1} S_N(l, j) =
  \frac{2}{3} \left( l + N \cdot 2^{N - l - 1} \frac{J_l}{J_N} \right)$
for all $N \ge 2$ and $1 \le l \le N - 1$. -/
theorem two_mul_sum_SMat_eq_simplified {N l : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hlN : l ≤ N - 1) :
    2 * ∑ j : Fin (N - 1), SMat N ⟨l - 1, by omega⟩ j =
      (2 / 3 : ℝ) * ((l : ℝ) +
        (N : ℝ) * (2 : ℝ) ^ (N - l - 1) * (jacobsthal l : ℝ) / (jacobsthal N : ℝ)) := by
  have hJN : (jacobsthal N : ℝ) ≠ 0 := by
    exact_mod_cast (jacobsthal_pos (by omega : 1 ≤ N)).ne'
  let g1 : ℕ → ℝ := fun k ↦
    ((jacobsthal (l - k + 1) : ℝ) * (2 : ℝ) ^ (N - l + k - 2) -
      (-1 : ℝ) ^ (l + k) * (jacobsthal (k - 1) : ℝ) * (jacobsthal (N - l - 1) : ℝ)) /
      (jacobsthal N : ℝ)
  let g2 : ℕ → ℝ := fun k ↦
    ((jacobsthal l : ℝ) * (jacobsthal (N - k) : ℝ) * (2 : ℝ) ^ (k - l - 1)) /
      (jacobsthal N : ℝ)
  have hcong :
      ∑ j : Fin (N - 1), SMat N ⟨l - 1, by omega⟩ j =
        ∑ k ∈ Finset.Icc 1 (N - 1), (if k ≤ l then g1 k else g2 k) := by
    refine Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ by simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
      (fun j _ ↦ ?_)
    have hj_eq : j = ⟨j.val + 1 - 1, by omega⟩ := Fin.ext (by simp)
    conv_lhs => rw [hj_eq]
    exact SMat_two_cases_nat hN hl1 hlN (by omega) (by omega)
  rw [hcong]
  rcases eq_or_lt_of_le hlN with rfl | hl_lt
  · have hterm :
        ∑ k ∈ Finset.Icc 1 (N - 1), (if k ≤ N - 1 then g1 k else g2 k) =
          ∑ k ∈ Finset.Icc 1 (N - 1),
            ((2 : ℝ) ^ k * (jacobsthal (N - k) : ℝ)) / (2 * (jacobsthal N : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := Finset.mem_Icc.mp hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm.2 h]
      dsimp only [g1]
      rw [show N - (N - 1) - 1 = 0 by omega, jacobsthal_zero, Nat.cast_zero, mul_zero,
        sub_zero, show N - 1 - k + 1 = N - k by omega,
        show N - (N - 1) + k - 2 = k - 1 by omega]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hkm.1
      rw [hm, Nat.add_sub_cancel, pow_succ']
      field_simp [hJN]
    have hsum_top :
        ∑ k ∈ Finset.Icc 1 (N - 1), (if k ≤ N - 1 then g1 k else g2 k) =
          (∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ k * (jacobsthal (N - k) : ℝ)) /
            (2 * (jacobsthal N : ℝ)) := by
      rw [hterm, ← Finset.sum_div, show N = (N - 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ N - 1 + 1)]
      simp only [show N - 1 + 1 = N by omega, Nat.sub_self, jacobsthal_zero, Nat.cast_zero,
        mul_zero, add_zero]
    rw [hsum_top, sum_two_pow_mul_jacobsthal (K := ℝ) N,
      show N - (N - 1) - 1 = 0 by omega, pow_zero, mul_one,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp [hJN]
    ring
  · have hsum1 :
        ∑ k ∈ Finset.Icc 1 l, (jacobsthal (l - k + 1) : ℝ) * (2 : ℝ) ^ (N - l + k - 2) =
          (2 : ℝ) ^ (N - l - 2) *
            ∑ k ∈ Finset.Icc 1 (l + 1), (2 : ℝ) ^ k * (jacobsthal (l + 1 - k) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ l + 1), Nat.sub_self, jacobsthal_zero,
        Nat.cast_zero, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := Finset.mem_Icc.mp hk
      rw [show l - k + 1 = l + 1 - k by omega,
        show N - l + k - 2 = (N - l - 2) + k by omega, pow_add]
      ring
    have hsum2 :
        (jacobsthal l : ℝ) * (jacobsthal (N - l - 1) : ℝ) -
            ∑ k ∈ Finset.Icc 1 l,
              (-1 : ℝ) ^ (l + k) * (jacobsthal (k - 1) : ℝ) * (jacobsthal (N - l - 1) : ℝ) =
          (jacobsthal (N - l - 1) : ℝ) *
            ∑ k ∈ Finset.Icc 1 l, (-1 : ℝ) ^ (l + k) * (jacobsthal k : ℝ) := by
      have htop :
          ∑ k ∈ Finset.Icc 1 l, (-1 : ℝ) ^ (l + k) * (jacobsthal k : ℝ) =
            (∑ k ∈ Finset.Icc 1 (l - 1), (-1 : ℝ) ^ (l + k) * (jacobsthal k : ℝ)) +
              (-1 : ℝ) ^ (l + l) * (jacobsthal l : ℝ) := by
        have hl' : l = (l - 1) + 1 := by omega
        conv_lhs => rw [hl']
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ l - 1 + 1), ← hl']
      rw [htop, show l + l = 2 * l by omega, pow_mul, neg_one_sq, one_pow, one_mul, mul_add]
      have hs :
          ∑ k ∈ Finset.Icc 1 l,
              (-1 : ℝ) ^ (l + k) * (jacobsthal (k - 1) : ℝ) * (jacobsthal (N - l - 1) : ℝ) =
            -(jacobsthal (N - l - 1) : ℝ) *
              ∑ k ∈ Finset.Icc 1 (l - 1), (-1 : ℝ) ^ (l + k) * (jacobsthal k : ℝ) := by
        have h_ins : Finset.Icc 1 l = insert 1 (Finset.Icc 2 l) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h_ins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self,
          jacobsthal_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by have := Finset.mem_Icc.mp hk; simp only [Finset.mem_Icc]; omega)
          (fun a ha b hb h ↦ by
            have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
            by have := Finset.mem_Icc.mp hm; omega⟩, by omega⟩)
          (fun k hk ↦ by
            have := Finset.mem_Icc.mp hk
            rw [show l + k = (l + (k - 1)) + 1 by omega, pow_succ]
            ring)
      rw [hs]
      ring
    have hsum3 :
        ∑ k ∈ Finset.Icc (l + 2) (N - 1),
            (jacobsthal (N - k) : ℝ) * (2 : ℝ) ^ (k - l - 1) =
          ∑ m ∈ Finset.Icc 1 (N - l - 1),
            (2 : ℝ) ^ m * (jacobsthal (N - l - 1 - m) : ℝ) := by
      have hnl : N - l - 1 = (N - l - 2) + 1 := by omega
      have htop3 :
          ∑ m ∈ Finset.Icc 1 (N - l - 1), (2 : ℝ) ^ m * (jacobsthal (N - l - 1 - m) : ℝ) =
            (∑ m ∈ Finset.Icc 1 (N - l - 2), (2 : ℝ) ^ m * (jacobsthal (N - l - 1 - m) : ℝ)) +
              (2 : ℝ) ^ (N - l - 1) * (jacobsthal 0 : ℝ) := by
        conv_lhs => rw [hnl]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N - l - 2 + 1), ← hnl, Nat.sub_self]
      rw [htop3, jacobsthal_zero, Nat.cast_zero, mul_zero, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k - l - 1)
        (fun k hk ↦ by have := Finset.mem_Icc.mp hk; simp only [Finset.mem_Icc]; omega)
        (fun a ha b hb h ↦ by
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
        (fun m hm ↦ ⟨m + l + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
          by have := Finset.mem_Icc.mp hm; omega⟩, by omega⟩)
        (fun k hk ↦ by
          have := Finset.mem_Icc.mp hk
          rw [show N - l - 1 - (k - l - 1) = N - k by omega]
          ring)
    have hcombine :
        (∑ k ∈ Finset.Icc 1 l, g1 k) + g2 (l + 1) + ∑ k ∈ Finset.Icc (l + 2) (N - 1), g2 k =
          ((2 : ℝ) ^ (N - l - 2) *
              ∑ k ∈ Finset.Icc 1 (l + 1), (2 : ℝ) ^ k * (jacobsthal (l + 1 - k) : ℝ) +
            (jacobsthal (N - l - 1) : ℝ) *
              ∑ k ∈ Finset.Icc 1 l, (-1 : ℝ) ^ (l + k) * (jacobsthal k : ℝ) +
            (jacobsthal l : ℝ) *
              ∑ m ∈ Finset.Icc 1 (N - l - 1), (2 : ℝ) ^ m * (jacobsthal (N - l - 1 - m) : ℝ)) /
            (jacobsthal N : ℝ) := by
      dsimp only [g1, g2]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
        show N - (l + 1) = N - l - 1 by omega, show l + 1 - l - 1 = 0 by omega, pow_zero, mul_one,
        ← hsum1, ← hsum2, ← hsum3, Finset.mul_sum]
      have hmul3 :
          ∑ k ∈ Finset.Icc (l + 2) (N - 1),
              (jacobsthal l : ℝ) * (jacobsthal (N - k) : ℝ) * (2 : ℝ) ^ (k - l - 1) =
            ∑ k ∈ Finset.Icc (l + 2) (N - 1),
              (jacobsthal l : ℝ) * ((jacobsthal (N - k) : ℝ) * (2 : ℝ) ^ (k - l - 1)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul3]
      ring
    rw [sum_Icc_piecewise_split hl1 hl_lt g1 g2, hcombine,
      sum_two_pow_mul_jacobsthal (K := ℝ) (l + 1),
      sum_neg_one_pow_mul_jacobsthal (K := ℝ) l,
      sum_two_pow_mul_jacobsthal (K := ℝ) (N - l - 1)]
    have hpow2 : (2 : ℝ) ^ (N - l - 1) = 2 * (2 : ℝ) ^ (N - l - 2) := by
      rw [show N - l - 1 = (N - l - 2) + 1 by omega, pow_succ']
    have hpow_J : (2 : ℝ) ^ (N - l - 1) =
        (jacobsthal (N - l) : ℝ) + (jacobsthal (N - l - 1) : ℝ) := by
      have h := jacobsthal_add_one_add_ring (R := ℝ) (N - l - 1)
      rw [show N - l - 1 + 1 = N - l by omega] at h
      exact h.symm
    have hJ_l : (jacobsthal (l + 1) : ℝ) =
        (jacobsthal l : ℝ) + 2 * (jacobsthal (l - 1) : ℝ) := by
      have h := jacobsthal_add_two (l - 1)
      rw [show l - 1 + 2 = l + 1 by omega, show l - 1 + 1 = l by omega] at h
      exact_mod_cast h
    have hJ_Nl : (jacobsthal (N - l) : ℝ) =
        (jacobsthal (N - l - 1) : ℝ) + 2 * (jacobsthal (N - l - 2) : ℝ) := by
      have h := jacobsthal_add_two (N - l - 2)
      rw [show N - l - 2 + 2 = N - l by omega, show N - l - 2 + 1 = N - l - 1 by omega] at h
      exact_mod_cast h
    have hsplit_N := jacobsthal_split_ring (R := ℝ) (j := l + 1) (n := N + 1) (by omega) (by omega)
    rw [show N + 1 - 1 = N by omega, show N + 1 - (l + 1) = N - l by omega,
      show l + 1 - 1 = l by omega] at hsplit_N
    have hpow2' : (2 : ℝ) ^ (N - l - 2) = (2 : ℝ) ^ (N - l - 1) / 2 := by linarith [hpow2]
    have h2J_Nl : (jacobsthal (N - l - 2) : ℝ) =
        ((jacobsthal (N - l) : ℝ) - (jacobsthal (N - l - 1) : ℝ)) / 2 := by linarith [hJ_Nl]
    rw [show (l + 1 - 1 : ℕ) = l by omega, show (N - l - 1 - 1 : ℕ) = N - l - 2 by omega,
      hpow2', h2J_Nl, show ((N - l - 1 : ℕ) : ℝ) = (N : ℝ) - (l : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ N - l), Nat.cast_sub (by omega : l ≤ N), Nat.cast_one]]
    push_cast
    field_simp [hJN]
    rw [hpow_J, hsplit_N, hJ_l]
    ring

/-- Paper-parallel corrected row-sum identity for $2 \sum_{j=1}^{N-1} S_N(l, j)$ for all
$N \ge 2$ and $1 \le l \le N - 1$. -/
theorem two_mul_sum_SMat_eq_corrected {N l : ℕ} (hN : 2 ≤ N) (hl1 : 1 ≤ l) (hlN : l ≤ N - 1) :
    2 * ∑ j : Fin (N - 1), SMat N ⟨l - 1, by omega⟩ j =
      (4 * (l : ℝ) * (jacobsthal (l - 1) : ℝ) * (jacobsthal (N - l) : ℝ) +
        2 * (jacobsthal l : ℝ) *
          (((N : ℝ) + 2 * (l : ℝ)) * (jacobsthal (N - l - 1) : ℝ) +
            ((N : ℝ) + (l : ℝ)) * (jacobsthal (N - l) : ℝ))) /
        (3 * (jacobsthal N : ℝ)) := by
  have hJN : (jacobsthal N : ℝ) ≠ 0 := by
    exact_mod_cast (jacobsthal_pos (by omega : 1 ≤ N)).ne'
  rw [two_mul_sum_SMat_eq_simplified hN hl1 hlN]
  have hpow := jacobsthal_add_one_add_ring (R := ℝ) (N - l - 1)
  rw [show N - l - 1 + 1 = N - l by omega] at hpow
  have hsplit := jacobsthal_split_ring (R := ℝ) (j := l + 1) (n := N + 1) (by omega) (by omega)
  rw [show N + 1 - 1 = N by omega, show N + 1 - (l + 1) = N - l by omega,
    show l + 1 - 1 = l by omega] at hsplit
  have hrec := jacobsthal_add_two (l - 1)
  rw [show l - 1 + 2 = l + 1 by omega, show l - 1 + 1 = l by omega] at hrec
  have hrecR : (jacobsthal (l + 1) : ℝ) =
      (jacobsthal l : ℝ) + 2 * (jacobsthal (l - 1) : ℝ) := by
    exact_mod_cast hrec
  field_simp [hJN]
  rw [← hpow, hsplit, hrecR]
  ring

/-- Corrected paper-parallel real-valued average hitting time from $0$ to $(l : \mathbb{Z}_N)$ on
$\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ for all $N \ge 2$ and $1 \le l \le N - 1$. -/
theorem cayley12Kernel_meanHittingTime_toReal {N l : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hl1 : 1 ≤ l) (hlN : l ≤ N - 1) :
    ((cayley12Kernel N).meanHittingTime 0 (l : ZMod N)).toReal =
      (4 * (l : ℝ) * (jacobsthal (l - 1) : ℝ) * (jacobsthal (N - l) : ℝ) +
        2 * (jacobsthal l : ℝ) *
          (((N : ℝ) + 2 * (l : ℝ)) * (jacobsthal (N - l - 1) : ℝ) +
            ((N : ℝ) + (l : ℝ)) * (jacobsthal (N - l) : ℝ))) /
        (3 * (jacobsthal N : ℝ)) := by
  have hsub : submatrixIdx N ⟨l - 1, by omega⟩ = (l : ZMod N) := by
    simp only [submatrixIdx_apply, show l - 1 + 1 = l by omega]
  rw [← hsub, ← hVec_def, hVec_eq_two_mul_sum_SMat hN ⟨l - 1, by omega⟩,
    two_mul_sum_SMat_eq_corrected hN hl1 hlN]

/-- Corrected paper-parallel `ℝ≥0∞`-valued average hitting time from $0$ to $(l : \mathbb{Z}_N)$ on
$\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ for all $N \ge 2$ and $1 \le l \le N - 1$. -/
theorem cayley12Kernel_meanHittingTime {N l : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hl1 : 1 ≤ l) (hlN : l ≤ N - 1) :
    (cayley12Kernel N).meanHittingTime 0 (l : ZMod N) =
      ENNReal.ofReal
        ((4 * (l : ℝ) * (jacobsthal (l - 1) : ℝ) * (jacobsthal (N - l) : ℝ) +
          2 * (jacobsthal l : ℝ) *
            (((N : ℝ) + 2 * (l : ℝ)) * (jacobsthal (N - l - 1) : ℝ) +
              ((N : ℝ) + (l : ℝ)) * (jacobsthal (N - l) : ℝ))) /
          (3 * (jacobsthal N : ℝ))) := by
  rw [← cayley12Kernel_meanHittingTime_toReal hN hl1 hlN,
    ENNReal.ofReal_toReal (cayley12Kernel_meanHittingTime_ne_top N 0 (l : ZMod N))]

/-- Simplified closed form for the real-valued average hitting time from $0$ to
$(l : \mathbb{Z}_N)$ on $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ for all $N \ge 2$ and
$1 \le l \le N - 1$. -/
theorem cayley12Kernel_meanHittingTime_simplified_toReal {N l : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hl1 : 1 ≤ l) (hlN : l ≤ N - 1) :
    ((cayley12Kernel N).meanHittingTime 0 (l : ZMod N)).toReal =
      (2 / 3 : ℝ) * ((l : ℝ) +
        (N : ℝ) * (2 : ℝ) ^ (N - l - 1) * (jacobsthal l : ℝ) / (jacobsthal N : ℝ)) := by
  have hsub : submatrixIdx N ⟨l - 1, by omega⟩ = (l : ZMod N) := by
    simp only [submatrixIdx_apply, show l - 1 + 1 = l by omega]
  rw [← hsub, ← hVec_def, hVec_eq_two_mul_sum_SMat hN ⟨l - 1, by omega⟩,
    two_mul_sum_SMat_eq_simplified hN hl1 hlN]

/-- Simplified closed form for the `ℝ≥0∞`-valued average hitting time from `k` to `k + l` on
$\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$ for all $N \ge 2$ and $1 \le l \le N - 1$. -/
theorem cayley12Kernel_meanHittingTime_simplified {N l : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hl1 : 1 ≤ l) (hlN : l ≤ N - 1) (k : ZMod N) :
    (cayley12Kernel N).meanHittingTime k (k + (l : ZMod N)) =
      ENNReal.ofReal
        ((2 / 3 : ℝ) * ((l : ℝ) +
          (N : ℝ) * (2 : ℝ) ^ (N - l - 1) * (jacobsthal l : ℝ) / (jacobsthal N : ℝ))) := by
  rw [← (cayley12Kernel_meanHittingTime_symm N k (l : ZMod N)).1,
    ← cayley12Kernel_meanHittingTime_simplified_toReal hN hl1 hlN,
    ENNReal.ofReal_toReal (cayley12Kernel_meanHittingTime_ne_top N 0 (l : ZMod N))]

end Papers.arxiv_2304_02526
