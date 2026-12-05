module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import Papers.arxiv_2303_18079.DispersionEntropy
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.Probability.BrownianMotion.LevyCiesielski
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Small-World Networks, Watts–Strogatz Rewiring, Logistic, Sine, and Wiener Signals

Formalization of regular ring lattices, Watts–Strogatz random edge rewiring, logistic-map graph
signals across fixed-point, periodic, oscillatory, and chaotic regimes, periodic sine signals, and
Wiener process trajectories for $\mathrm{DE}_G$, adapted from Fabila-Carrasco, Tan, and Escudero,
*Dispersion entropy: A Measure of Irregularity for Graph Signals* (`arXiv:2303.18079`), declared
inside `namespace Papers.arxiv_2303_18079`.

## Main declarations

- **Regular ring lattices**: `ringLatticeGraph`, `ringLatticeGraph_def`,
  `ringLatticeGraph_eq_circulantGraph`, `ringLatticeGraph_adj`, `ringLatticeGraph_zero`,
  `ringLatticeGraph_one_eq_cycleGraph`, `ringLatticeGraph_mono`,
  `not_isIsolated_ringLatticeGraph`, `ringLatticeGraph_degree`,
  `ringLatticeGraph_isRegularOfDegree`.
- **Watts–Strogatz random rewiring**: `WattsStrogatzSlot`, `wattsStrogatzSlotAdj`,
  `wattsStrogatzGraph`, `wattsStrogatzGraph_def`, `wattsStrogatzGraph_adj`,
  `wattsStrogatzGraph_of_rewire_false`, `wattsStrogatzMeasure`, `wattsStrogatzMeasure_def`,
  `isProbabilityMeasure_wattsStrogatzMeasure`, `ae_wattsStrogatz_rewire_false_of_zero`,
  `ae_wattsStrogatzGraph_eq_ringLattice_of_zero`, `ae_wattsStrogatzGraph_eq_cycleGraph_of_zero`,
  `wattsStrogatzTargetMeasure`, `wattsStrogatzTargetMeasure_eq_uniformOn_univ`,
  `wattsStrogatzTargetMeasure_real_eval_eq`, `integral_eval_wattsStrogatzTargetMeasure`,
  `wattsStrogatzFullMeasure`, `wattsStrogatzFullMeasure_map_fst`,
  `wattsStrogatzFullMeasure_map_snd`, `wattsStrogatzFullMeasure_real_rewire_and_target`,
  `integral_target_eval_wattsStrogatzFullMeasure`,
  `ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero`,
  `ae_wattsStrogatzFullMeasure_eq_cycleGraph_of_zero`,
  `integral_graphDispersionEntropy_wattsStrogatzFullMeasure_zero`.
- **Logistic-map signals**: `logisticSeq`, `logisticSeq_eq_iterate_logisticMap`,
  `logisticSeq_mem_Icc`, `logisticSignal`, `logisticSignal_const_of_fixedPoint`,
  `graphDispersionEntropy_ringLattice_logistic_fixedPoint`,
  `exists_ringLattice_logistic_periodTwo_pos_entropy`,
  `exists_ringLattice_logistic_oscillatory_pos_entropy`,
  `exists_ringLattice_logistic_chaotic_pos_entropy`,
  `exists_ringLattice_fullLogistic_chaotic_pos_entropy`,
  `exists_ringLattice_k_lt_logistic_entropy_ne`.
- **Sine and Wiener process signals**: `sineSignal`, `sineSignal_zero_freq`,
  `graphDispersionEntropy_cycleGraph_sineSignal_zero_freq`,
  `exists_wattsStrogatz_rewire_sineSignal_entropy_lt`, `wienerSampleTime`, `wienerSignal`,
  `ae_wienerSignal_zero_coord`, `ae_graphDispersionEntropy_cycleGraph_wienerMeasure_zero`,
  `exists_wattsStrogatz_rewire_wienerMeasure_pos`,
  `exists_wattsStrogatz_rewire_wienerSignal_entropy_lt`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 266–288 (small-world Watts–Strogatz networks, logistic map, sine, and Wiener signals).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_18079

open Matrix MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Shared Finite-Graph and Pattern Helpers -/

section Helpers

private lemma graphDispersionEntropy_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G₁ X m L c = graphDispersionEntropy G₂ X m L c := by
  let e : G₁ ≃g G₂ := ⟨Equiv.refl V, fun {u v} ↦ by rw [h]; rfl⟩
  exact (Iso.graphDispersionEntropy_eq e X m L c).symm

private lemma fin2_pair_eq (π : Fin 2 → Fin 2) : ∃ a b : Fin 2, π = ![a, b] :=
  ⟨π 0, π 1, funext fun k ↦ by fin_cases k <;> rfl⟩

private lemma neg_sum_fin2_de {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : V → ℝ) (p : (Fin 2 → Fin 2) → ℝ)
    (hp : ∀ π, patternFreq (matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1)
      Finset.univ π = p π) :
    graphDispersionEntropy G X 2 1 2 =
      -(p ![0, 0] * Real.log (p ![0, 0]) + p ![0, 1] * Real.log (p ![0, 1]) +
        p ![1, 0] * Real.log (p ![1, 0]) + p ![1, 1] * Real.log (p ![1, 1])) /
        (2 * Real.log 2) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext π; obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> decide
  have hcard : Real.log (Fintype.card (Fin 2 → Fin 2)) = 2 * Real.log 2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [graphDispersionEntropy_def, graphDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_neg_sum, huniv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hcard]
  simp only [hp]; ring

private lemma patternFreq_fin4_fin2_of_eq (r t : Fin 4 → Fin 2 → Fin 2)
    (hr : ∀ v : Fin 4, r v = t v) (c : Fin 2 → Fin 2 → ℕ)
    (hc : ∀ a b : Fin 2, (Finset.univ.filter fun v : Fin 4 ↦ t v = ![a, b]).card = c a b)
    (p : (Fin 2 → Fin 2) → ℝ) (hp : ∀ a b : Fin 2, (c a b : ℝ) / 4 = p ![a, b])
    (π : Fin 2 → Fin 2) :
    patternFreq r Finset.univ π = p π := by
  have hcard : (Finset.univ.filter fun v : Fin 4 ↦ r v = π).card =
      (Finset.univ.filter fun v : Fin 4 ↦ t v = π).card := by
    congr 1; ext v; simp [hr v]
  rw [patternFreq_def, hcard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, b, rfl⟩ := fin2_pair_eq π
  rw [hc a b]
  simpa using hp a b

private lemma de_eq_three_quarters_of_half_quarter {a b c d : ℝ}
    (hsum : a * Real.log a + b * Real.log b + c * Real.log c + d * Real.log d =
      (1 / 4 : ℝ) * Real.log (1 / 4) + (1 / 2 : ℝ) * Real.log (1 / 2) +
        (1 / 4 : ℝ) * Real.log (1 / 4)) :
    -(a * Real.log a + b * Real.log b + c * Real.log c + d * Real.log d) / (2 * Real.log 2) =
      3 / 4 := by
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hsum, hlog4, hlog2]
  have hne2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hne2]; ring

private lemma matrixPatternRow_two_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → ℝ} (hstd : 0 < signalStd X) (v : V) :
    matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v =
      ![if X v < signalMean X then 0 else 1,
        if embeddingCol (G.adjMatrix ℝ) X 1 1 v < signalMean X then 0 else 1] := by
  funext k; fin_cases k
  · simp only [matrixPatternRow_apply, embeddingRow_apply, embeddingCol_zero]
    change signalNcdfMap X 2 (X v) = if X v < signalMean X then 0 else 1
    split_ifs with h
    · exact signalNcdfMap_two_lt_mean hstd (X v) h
    · exact signalNcdfMap_two_ge_mean hstd (X v) (not_lt.mp h)
  · simp only [matrixPatternRow_apply, embeddingRow_apply]
    change signalNcdfMap X 2 (embeddingCol (G.adjMatrix ℝ) X 1 1 v) =
      if embeddingCol (G.adjMatrix ℝ) X 1 1 v < signalMean X then 0 else 1
    split_ifs with h
    · exact signalNcdfMap_two_lt_mean hstd (embeddingCol (G.adjMatrix ℝ) X 1 1 v) h
    · exact signalNcdfMap_two_ge_mean hstd (embeddingCol (G.adjMatrix ℝ) X 1 1 v) (not_lt.mp h)

private lemma pos_de_of_lt_ge_mean {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → ℝ} (hstd : 0 < signalStd X) (u v : V)
    (hu : X u < signalMean X) (hv : signalMean X ≤ X v) :
    0 < graphDispersionEntropy G X 2 1 2 := by
  refine lt_of_le_of_ne (graphDispersionEntropy_nonneg _ _ _ _ _) ?_; symm
  rw [ne_eq, graphDispersionEntropy_def,
    graphDispersionEntropyWith_eq_zero_iff _ _ _ (by norm_num) (by norm_num) 1]
  rintro ⟨π, hπ⟩
  have hu0 : matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 u 0 = 0 := by
    rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_zero, embeddingCol_zero]
    exact signalNcdfMap_two_lt_mean hstd (X u) hu
  have hv0 : matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v 0 = 1 := by
    rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_zero, embeddingCol_zero]
    exact signalNcdfMap_two_ge_mean hstd (X v) hv
  exact Fin.zero_ne_one (hu0.symm.trans ((congrFun (hπ u) 0).trans ((congrFun (hπ v) 0).symm.trans
    hv0)))

private lemma pos_de_of_signalStd_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → ℝ} (hstd : 0 < signalStd X) :
    0 < graphDispersionEntropy G X 2 1 2 := by
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image (Finset.univ : Finset V) X Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) X Finset.univ_nonempty
  obtain ⟨a, b, hab⟩ := (signalStd_pos_iff X).mp hstd
  have huv : X u < X v := by
    have hua : X u ≤ X a := hu a (Finset.mem_univ a)
    have hub : X u ≤ X b := hu b (Finset.mem_univ b)
    have hav : X a ≤ X v := hv a (Finset.mem_univ a)
    have hbv : X b ≤ X v := hv b (Finset.mem_univ b)
    by_cases h : X u < X v
    · exact h
    · exfalso; apply hab; linarith
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lt : (Fintype.card V : ℝ) * X u < ∑ w : V, X w := by
    have hlt : ∑ _w : V, X u < ∑ w : V, X w :=
      Finset.sum_lt_sum (fun w _ ↦ hu w (Finset.mem_univ w)) ⟨v, Finset.mem_univ v, huv⟩
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hsum_le : ∑ w : V, X w ≤ (Fintype.card V : ℝ) * X v := by
    have hle : ∑ w : V, X w ≤ ∑ _w : V, X v :=
      Finset.sum_le_sum fun w _ ↦ hv w (Finset.mem_univ w)
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  refine pos_de_of_lt_ge_mean G hstd u v ?_ ?_
  · rw [signalMean_def, lt_div_iff₀ hcard]; linarith
  · rw [signalMean_def, div_le_iff₀ hcard]; linarith

private lemma cycleFour_adj_iff (i j : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
        (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleFour_walkRowSum_one (i : Fin 4) :
    walkRowSum ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) 1 i = 2 := by
  rw [walkRowSum_one, Fin.sum_univ_four]
  fin_cases i <;> simp [SimpleGraph.adjMatrix_apply, cycleFour_adj_iff] <;> norm_num

private lemma cycleFour_embeddingCol_one (X : Fin 4 → ℝ) (i : Fin 4) :
    embeddingCol ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X 1 1 i =
      (X (i - 1) + X (i + 1)) / 2 := by
  rw [embeddingCol_apply, one_mul, pow_one, cycleFour_walkRowSum_one, Fin.sum_univ_four]
  fin_cases i <;>
    (simp only [SimpleGraph.adjMatrix_apply, cycleFour_adj_iff]; norm_num)
  · rw [show (-1 : Fin 4) = 3 from rfl]; ring
  · ring
  · ring
  · ring

end Helpers

/-! ### 1. Regular Ring Lattices -/

section RingLattice

private lemma fin_sub_val_ne_zero {N : ℕ} {u v : Fin N} (h : u ≠ v) : (u - v).val ≠ 0 := by
  cases N with
  | zero => exact u.elim0
  | succ m => exact fun h0 ↦ h (sub_eq_zero.mp (Fin.ext h0))

/-- Regular ring lattice graph on `Fin N` with half-degree parameter `k`, defined via Mathlib's
canonical `SimpleGraph.circulantGraph` with jumps `{d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}` for
`N ≥ 1` (and `⊥` for `N = 0`). -/
def ringLatticeGraph (N k : ℕ) : SimpleGraph (Fin N) :=
  match N with
  | 0 => ⊥
  | m + 1 => SimpleGraph.circulantGraph {d : Fin (m + 1) | 1 ≤ d.val ∧ d.val ≤ k}

/-- Definitional expansion of `Papers.arxiv_2303_18079.ringLatticeGraph`. -/
lemma ringLatticeGraph_def (N k : ℕ) :
    ringLatticeGraph N k =
      match N with
      | 0 => ⊥
      | m + 1 => SimpleGraph.circulantGraph {d : Fin (m + 1) | 1 ≤ d.val ∧ d.val ≤ k} := by rfl

/-- For `NeZero N`, `Papers.arxiv_2303_18079.ringLatticeGraph N k` coincides with Mathlib's
canonical `SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k}`. -/
theorem ringLatticeGraph_eq_circulantGraph (N k : ℕ) [NeZero N] :
    ringLatticeGraph N k = SimpleGraph.circulantGraph {d : Fin N | 1 ≤ d.val ∧ d.val ≤ k} := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

/-- Adjacency characterization for `Papers.arxiv_2303_18079.ringLatticeGraph`. -/
@[simp, grind =] theorem ringLatticeGraph_adj (N k : ℕ) (u v : Fin N) :
    (ringLatticeGraph N k).Adj u v ↔ u ≠ v ∧ ((u - v).val ≤ k ∨ (v - u).val ≤ k) := by
  cases N with
  | zero => exact u.elim0
  | succ m =>
    simp only [ringLatticeGraph, SimpleGraph.circulantGraph_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huv, h1 | h2⟩
      · exact ⟨huv, Or.inl h1.2⟩
      · exact ⟨huv, Or.inr h2.2⟩
    · rintro ⟨huv, h1 | h2⟩
      · exact ⟨huv, Or.inl ⟨Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero huv), h1⟩⟩
      · exact ⟨huv, Or.inr ⟨Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero huv.symm), h2⟩⟩

/-- Decidability of adjacency in `Papers.arxiv_2303_18079.ringLatticeGraph`. -/
instance instDecidableRelRingLatticeGraphAdj (N k : ℕ) :
    DecidableRel (ringLatticeGraph N k).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ((u - v).val ≤ k ∨ (v - u).val ≤ k))
    (ringLatticeGraph_adj N k u v).symm

/-- At `k = 0`, `Papers.arxiv_2303_18079.ringLatticeGraph N 0` is the edgeless graph `⊥`. -/
@[simp] theorem ringLatticeGraph_zero (N : ℕ) : ringLatticeGraph N 0 = ⊥ := by
  ext u v; simp only [ringLatticeGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro huv _; have h1 := fin_sub_val_ne_zero huv; have h2 := fin_sub_val_ne_zero huv.symm; omega

/-- At `k = 1` (for `2 ≤ N`), `Papers.arxiv_2303_18079.ringLatticeGraph N 1` equals `cycleGraph
N`. -/
theorem ringLatticeGraph_one_eq_cycleGraph {N : ℕ} (hN : 2 ≤ N) :
    ringLatticeGraph N 1 = SimpleGraph.cycleGraph N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  ext u v; rw [ringLatticeGraph_adj, SimpleGraph.cycleGraph_adj']
  constructor
  · rintro ⟨huv, _⟩; have h1 := fin_sub_val_ne_zero huv; have h2 := fin_sub_val_ne_zero huv.symm
    omega
  · rintro (h | h) <;> [exact ⟨fun heq ↦ by subst heq; simp at h, Or.inl (by omega)⟩;
      exact ⟨fun heq ↦ by subst heq; simp at h, Or.inr (by omega)⟩]

/-- `Papers.arxiv_2303_18079.ringLatticeGraph N` is monotone in the degree parameter `k`. -/
theorem ringLatticeGraph_mono (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ringLatticeGraph N k₁ ≤ ringLatticeGraph N k₂ := fun u v h ↦ by
  rw [ringLatticeGraph_adj] at h ⊢
  exact ⟨h.1, h.2.imp (fun h1 ↦ h1.trans hk) (fun h2 ↦ h2.trans hk)⟩

/-- For `2 ≤ N` and `1 ≤ k`, `Papers.arxiv_2303_18079.ringLatticeGraph N k` has no isolated
vertices. -/
theorem not_isIsolated_ringLatticeGraph {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (v : Fin N) :
    ¬ (ringLatticeGraph N k).IsIsolated v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
  refine ⟨v + 1, ringLatticeGraph_mono (m + 2) hk ?_⟩
  rw [ringLatticeGraph_one_eq_cycleGraph hN, SimpleGraph.cycleGraph_adj']; right
  rw [add_sub_cancel_left]; exact Fin.val_one m

/-- For `2 * k < N`, every vertex of `ringLatticeGraph N k` has exact degree `2 * k`. -/
theorem ringLatticeGraph_degree {N k : ℕ} (hNk : 2 * k < N) (v : Fin N) :
    (ringLatticeGraph N k).degree v = 2 * k := by
  cases N with
  | zero => omega
  | succ m =>
    let P : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun x : Fin (m + 1) ↦ 1 ≤ x.val ∧ x.val ≤ k
    let Q : Finset (Fin (m + 1)) := P.image fun x : Fin (m + 1) ↦ -x
    have hmemP : ∀ x : Fin (m + 1), x ∈ P ↔ 1 ≤ x.val ∧ x.val ≤ k := fun x ↦ by simp [P]
    have hmemQ : ∀ x : Fin (m + 1), x ∈ Q ↔ 1 ≤ (-x).val ∧ (-x).val ≤ k := fun x ↦ by
      simp only [Q, Finset.mem_image, hmemP]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, neg_neg]; exact hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
    have hdeg : (ringLatticeGraph (m + 1) k).degree v = (P ∪ Q).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w - v) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset, ringLatticeGraph_adj] at hw
        rw [Finset.mem_union, hmemP, hmemQ, neg_sub]
        have h1 : 1 ≤ (v - w).val := Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero hw.1)
        have h2 : 1 ≤ (w - v).val := Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero hw.1.symm)
        exact hw.2.elim (fun hvw ↦ Or.inr ⟨h1, hvw⟩) (fun hwv ↦ Or.inl ⟨h2, hwv⟩)
      · intro x hx
        refine ⟨v + x, ?_, add_sub_cancel_left v x⟩
        rw [SimpleGraph.mem_neighborFinset, ringLatticeGraph_adj]
        rw [Finset.mem_union, hmemP, hmemQ] at hx
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx
        refine ⟨fun h ↦ hx0 (by simpa using h.symm), ?_⟩
        rw [sub_add_cancel_left, add_sub_cancel_left]
        exact hx.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
    have hPcard : P.card = k := by
      have hcard : P.card = (Finset.Icc 1 k).card :=
        Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ Finset.mem_Icc.mpr ((hmemP x).mp hx))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, by rw [Finset.mem_Icc] at ha; omega⟩,
            (hmemP _).mpr (Finset.mem_Icc.mp ha), rfl⟩)
      rw [hcard, Nat.card_Icc]; omega
    have hQcard : Q.card = k := by rw [Finset.card_image_of_injective _ neg_injective, hPcard]
    have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ ↦ by
      rw [hmemP] at hxP; rw [hmemQ] at hxQ
      have hx0 : x ≠ 0 := fun h ↦ by subst h; simp at hxP
      have hneg : (-x).val = m + 1 - x.val := by simp [Fin.val_neg, hx0]
      omega
    rw [hdeg, Finset.card_union_of_disjoint hdisj, hPcard, hQcard]; omega

/-- For `2 * k < N`, `ringLatticeGraph N k` is `2 * k`-regular. -/
theorem ringLatticeGraph_isRegularOfDegree {N k : ℕ} (hNk : 2 * k < N) :
    (ringLatticeGraph N k).IsRegularOfDegree (2 * k) :=
  fun v ↦ ringLatticeGraph_degree hNk v

end RingLattice

/-! ### 2. Watts–Strogatz Random Rewiring -/

section WattsStrogatz

/-- Canonical clockwise edge slot `(u, step)` in `ringLatticeGraph N k` with `1 ≤ step.val ≤ k`. -/
@[ext] structure WattsStrogatzSlot (N k : ℕ) : Type where
  /-- Source vertex of the ring-lattice edge slot. -/
  u : Fin N
  /-- Clockwise step offset `step` with `1 ≤ step.val ≤ k`. -/
  step : Fin N
  /-- Lower bound `1 ≤ step.val`. -/
  step_ge_one : 1 ≤ step.val
  /-- Upper bound `step.val ≤ k`. -/
  step_le_k : step.val ≤ k

instance instFintypeWattsStrogatzSlot (N k : ℕ) : Fintype (WattsStrogatzSlot N k) :=
  Fintype.ofEquiv {e : Fin N × Fin N // 1 ≤ e.2.val ∧ e.2.val ≤ k}
    { toFun := fun e ↦ ⟨e.1.1, e.1.2, e.2.1, e.2.2⟩
      invFun := fun s ↦ ⟨(s.u, s.step), s.step_ge_one, s.step_le_k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instDecidableEqWattsStrogatzSlot (N k : ℕ) : DecidableEq (WattsStrogatzSlot N k) :=
  fun a b ↦ decidable_of_iff (a.u = b.u ∧ a.step = b.step)
    ⟨fun h ↦ WattsStrogatzSlot.ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Directed edge contribution of slot `s` under Bernoulli rewiring flags `rewire` and target map
`target`. -/
@[expose] def wattsStrogatzSlotAdj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (s : WattsStrogatzSlot N k) (v : Fin N) : Prop :=
  (ringLatticeGraph N k).Adj s.u (s.u + s.step) ∧
    if rewire s then s.u ≠ target s ∧ v = target s else v = s.u + s.step

/-- Decidability of `Papers.arxiv_2303_18079.wattsStrogatzSlotAdj`. -/
instance instDecidableWattsStrogatzSlotAdj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (s : WattsStrogatzSlot N k) (v : Fin N) :
    Decidable (wattsStrogatzSlotAdj N k rewire target s v) := by
  unfold wattsStrogatzSlotAdj
  infer_instance

/-- Watts–Strogatz small-world graph obtained from `ringLatticeGraph N k` by rewiring each slot
flagged by `rewire` to `target`. -/
def wattsStrogatzGraph (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧
    ((∃ s : WattsStrogatzSlot N k, s.u = u ∧ wattsStrogatzSlotAdj N k rewire target s v) ∨
     (∃ s : WattsStrogatzSlot N k, s.u = v ∧ wattsStrogatzSlotAdj N k rewire target s u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzGraph`. -/
lemma wattsStrogatzGraph_def (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) :
    wattsStrogatzGraph N k rewire target =
      { Adj := fun u v ↦ u ≠ v ∧
          ((∃ s : WattsStrogatzSlot N k, s.u = u ∧ wattsStrogatzSlotAdj N k rewire target s v) ∨
           (∃ s : WattsStrogatzSlot N k, s.u = v ∧ wattsStrogatzSlotAdj N k rewire target s u))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `Papers.arxiv_2303_18079.wattsStrogatzGraph`. -/
@[simp, grind =] theorem wattsStrogatzGraph_adj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) (u v : Fin N) :
    (wattsStrogatzGraph N k rewire target).Adj u v ↔
      u ≠ v ∧
        ((∃ s : WattsStrogatzSlot N k, s.u = u ∧ wattsStrogatzSlotAdj N k rewire target s v) ∨
         (∃ s : WattsStrogatzSlot N k, s.u = v ∧ wattsStrogatzSlotAdj N k rewire target s u)) := by
  rfl

/-- Decidability of adjacency in `Papers.arxiv_2303_18079.wattsStrogatzGraph`. -/
instance instDecidableRelWattsStrogatzGraphAdj (N k : ℕ) (rewire : WattsStrogatzSlot N k → Bool)
    (target : WattsStrogatzSlot N k → Fin N) :
    DecidableRel (wattsStrogatzGraph N k rewire target).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧
      ((∃ s : WattsStrogatzSlot N k, s.u = u ∧ wattsStrogatzSlotAdj N k rewire target s v) ∨
       (∃ s : WattsStrogatzSlot N k, s.u = v ∧ wattsStrogatzSlotAdj N k rewire target s u)))
    (wattsStrogatzGraph_adj N k rewire target u v).symm

/-- With all rewiring flags set to `false`, `wattsStrogatzGraph` recovers `ringLatticeGraph N k`. -/
theorem wattsStrogatzGraph_of_rewire_false (N k : ℕ) (target : WattsStrogatzSlot N k → Fin N) :
    wattsStrogatzGraph N k (fun _ ↦ false) target = ringLatticeGraph N k := by
  ext u v
  cases N with
  | zero => exact u.elim0
  | succ m =>
    rw [wattsStrogatzGraph_adj, ringLatticeGraph_adj]
    constructor
    · rintro ⟨huv, ⟨s, rfl, hadj, hv⟩ | ⟨s, rfl, hadj, hu⟩⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv
        subst hv; exact (ringLatticeGraph_adj (m + 1) k _ _).mp hadj
      · simp only [Bool.false_eq_true, ↓reduceIte] at hu
        subst hu; exact (ringLatticeGraph_adj (m + 1) k _ _).mp hadj.symm
    · rintro ⟨huv, h1 | h2⟩
      · refine ⟨huv, Or.inr ?_⟩
        have hpos : 1 ≤ (u - v).val := Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero huv)
        let s : WattsStrogatzSlot (m + 1) k := ⟨v, u - v, hpos, h1⟩
        have hv : v + (u - v) = u := add_sub_cancel v u
        refine ⟨s, rfl, ?_, hv.symm⟩
        rw [hv]; exact ((ringLatticeGraph_adj (m + 1) k u v).mpr ⟨huv, Or.inl h1⟩).symm
      · refine ⟨huv, Or.inl ?_⟩
        have hpos : 1 ≤ (v - u).val := Nat.one_le_iff_ne_zero.mpr (fin_sub_val_ne_zero huv.symm)
        let s : WattsStrogatzSlot (m + 1) k := ⟨u, v - u, hpos, h2⟩
        have hu : u + (v - u) = v := add_sub_cancel u v
        refine ⟨s, rfl, ?_, hu.symm⟩
        rw [hu]; exact (ringLatticeGraph_adj (m + 1) k u v).mpr ⟨huv, Or.inr h2⟩

/-- Product Bernoulli measure on Watts–Strogatz rewiring flags with probability `p : I`. -/
@[expose] noncomputable def wattsStrogatzMeasure (N k : ℕ) (p : I) :
    Measure (WattsStrogatzSlot N k → Bool) :=
  Measure.pi fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false p

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzMeasure`. -/
lemma wattsStrogatzMeasure_def (N k : ℕ) (p : I) :
    wattsStrogatzMeasure N k p =
      Measure.pi fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false p := rfl

/-- `Papers.arxiv_2303_18079.wattsStrogatzMeasure N k p` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzMeasure (N k : ℕ) (p : I) :
    IsProbabilityMeasure (wattsStrogatzMeasure N k p) := by
  rw [wattsStrogatzMeasure_def]; infer_instance

/-- At `p = 0`, almost surely under `wattsStrogatzMeasure N k 0`, no slot is rewired. -/
theorem ae_wattsStrogatz_rewire_false_of_zero (N k : ℕ) :
    ∀ᵐ rewire ∂wattsStrogatzMeasure N k 0, ∀ s : WattsStrogatzSlot N k, rewire s = false := by
  rw [wattsStrogatzMeasure_def, ae_all_iff]
  intro s
  refine (measurePreserving_eval
    (fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false 0) s).quasiMeasurePreserving.ae
    (p := fun b ↦ b = false) ?_
  rw [bernoulliMeasure_zero true false, ae_dirac_iff (measurableSet_singleton false)]

/-- At `p = 0`, `wattsStrogatzGraph` almost surely coincides with `ringLatticeGraph N k`. -/
theorem ae_wattsStrogatzGraph_eq_ringLattice_of_zero (N k : ℕ)
    (target : WattsStrogatzSlot N k → Fin N) :
    ∀ᵐ rewire ∂wattsStrogatzMeasure N k 0,
      wattsStrogatzGraph N k rewire target = ringLatticeGraph N k := by
  filter_upwards [ae_wattsStrogatz_rewire_false_of_zero N k] with rewire hrewire
  have hfun : rewire = fun _ ↦ false := funext hrewire
  rw [hfun, wattsStrogatzGraph_of_rewire_false]

/-- At `p = 0` and `k = 1` (`2 ≤ N`), `wattsStrogatzGraph` almost surely recovers
`SimpleGraph.cycleGraph N`. -/
theorem ae_wattsStrogatzGraph_eq_cycleGraph_of_zero {N : ℕ} (hN : 2 ≤ N)
    (target : WattsStrogatzSlot N 1 → Fin N) :
    ∀ᵐ rewire ∂wattsStrogatzMeasure N 1 0,
      wattsStrogatzGraph N 1 rewire target = SimpleGraph.cycleGraph N := by
  filter_upwards [ae_wattsStrogatzGraph_eq_ringLattice_of_zero N 1 target] with rewire hrewire
  rw [hrewire, ringLatticeGraph_one_eq_cycleGraph hN]

/-- Product uniform probability measure on Watts–Strogatz rewiring target assignments
`WattsStrogatzSlot N k → Fin N`: each slot independently draws a uniformly chosen vertex in
`Fin N`. -/
noncomputable def wattsStrogatzTargetMeasure (N k : ℕ) :
    Measure (WattsStrogatzSlot N k → Fin N) :=
  Measure.pi fun _ : WattsStrogatzSlot N k ↦ uniformOn (Set.univ : Set (Fin N))

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzTargetMeasure`. -/
lemma wattsStrogatzTargetMeasure_def (N k : ℕ) :
    wattsStrogatzTargetMeasure N k =
      Measure.pi fun _ : WattsStrogatzSlot N k ↦ uniformOn (Set.univ : Set (Fin N)) := by rfl

/-- `wattsStrogatzTargetMeasure N k` coincides with the uniform measure on all target assignments
`WattsStrogatzSlot N k → Fin N`. -/
theorem wattsStrogatzTargetMeasure_eq_uniformOn_univ (N k : ℕ) :
    wattsStrogatzTargetMeasure N k =
      uniformOn (Set.univ : Set (WattsStrogatzSlot N k → Fin N)) := by
  rw [wattsStrogatzTargetMeasure_def, ← uniformOn_pi]; simp

/-- For `NeZero N`, `wattsStrogatzTargetMeasure N k` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzTargetMeasure (N k : ℕ) [NeZero N] :
    IsProbabilityMeasure (wattsStrogatzTargetMeasure N k) := by
  rw [wattsStrogatzTargetMeasure_def]; infer_instance

/-- Evaluating a random target assignment at slot `s` preserves the uniform measure on `Fin N`. -/
theorem measurePreserving_eval_wattsStrogatzTargetMeasure (N k : ℕ) [NeZero N]
    (s : WattsStrogatzSlot N k) :
    MeasurePreserving (fun target : WattsStrogatzSlot N k → Fin N ↦ target s)
      (wattsStrogatzTargetMeasure N k) (uniformOn (Set.univ : Set (Fin N))) := by
  rw [wattsStrogatzTargetMeasure_def]
  exact measurePreserving_eval
    (fun _ : WattsStrogatzSlot N k ↦ uniformOn (Set.univ : Set (Fin N))) s

/-- Under `wattsStrogatzTargetMeasure N k` (`NeZero N`), each slot `s` selects any vertex
`v : Fin N` with uniform probability `1 / N`. -/
theorem wattsStrogatzTargetMeasure_real_eval_eq (N k : ℕ) [NeZero N]
    (s : WattsStrogatzSlot N k) (v : Fin N) :
    (wattsStrogatzTargetMeasure N k).real {target | target s = v} = 1 / (N : ℝ) := by
  have hmp := measurePreserving_eval_wattsStrogatzTargetMeasure N k s
  have hpre : {target : WattsStrogatzSlot N k → Fin N | target s = v} =
      (fun target : WattsStrogatzSlot N k → Fin N ↦ target s) ⁻¹' {v} := rfl
  rw [hpre, Measure.real, hmp.measure_preimage (measurableSet_singleton v).nullMeasurableSet,
    uniformOn_univ, Measure.count_singleton v, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- Uniform-target expectation under `wattsStrogatzTargetMeasure N k` (`NeZero N`): for any
slot `s` and vertex observable `f : Fin N → ℝ`, `𝔼[f (target s)] = (∑ v, f v) / N`. -/
theorem integral_eval_wattsStrogatzTargetMeasure (N k : ℕ) [NeZero N]
    (s : WattsStrogatzSlot N k) (f : Fin N → ℝ) :
    ∫ target, f (target s) ∂wattsStrogatzTargetMeasure N k = (∑ v : Fin N, f v) / (N : ℝ) := by
  have hmp := measurePreserving_eval_wattsStrogatzTargetMeasure N k s
  have hint : ∫ target, f (target s) ∂wattsStrogatzTargetMeasure N k =
      ∫ v, f v ∂uniformOn (Set.univ : Set (Fin N)) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply s).aemeasurable
      (measurable_of_finite f).stronglyMeasurable.aestronglyMeasurable]
  rw [hint, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    div_eq_inv_mul]

/-- Joint Watts–Strogatz random rewiring law coupling the independent Bernoulli(`p`) rewiring
flags `wattsStrogatzMeasure N k p` with the independent uniform target-vertex law
`wattsStrogatzTargetMeasure N k`. -/
noncomputable def wattsStrogatzFullMeasure (N k : ℕ) (p : I) :
    Measure ((WattsStrogatzSlot N k → Bool) × (WattsStrogatzSlot N k → Fin N)) :=
  (wattsStrogatzMeasure N k p).prod (wattsStrogatzTargetMeasure N k)

/-- Definitional expansion of `Papers.arxiv_2303_18079.wattsStrogatzFullMeasure`. -/
lemma wattsStrogatzFullMeasure_def (N k : ℕ) (p : I) :
    wattsStrogatzFullMeasure N k p =
      (wattsStrogatzMeasure N k p).prod (wattsStrogatzTargetMeasure N k) := by rfl

/-- For `NeZero N`, `wattsStrogatzFullMeasure N k p` is a probability measure. -/
instance isProbabilityMeasure_wattsStrogatzFullMeasure (N k : ℕ) [NeZero N] (p : I) :
    IsProbabilityMeasure (wattsStrogatzFullMeasure N k p) := by
  rw [wattsStrogatzFullMeasure_def]; infer_instance

/-- The first marginal of `wattsStrogatzFullMeasure N k p` recovers `wattsStrogatzMeasure`. -/
theorem wattsStrogatzFullMeasure_map_fst (N k : ℕ) [NeZero N] (p : I) :
    (wattsStrogatzFullMeasure N k p).map Prod.fst = wattsStrogatzMeasure N k p := by
  rw [wattsStrogatzFullMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second marginal of `wattsStrogatzFullMeasure N k p` recovers
`wattsStrogatzTargetMeasure`. -/
theorem wattsStrogatzFullMeasure_map_snd (N k : ℕ) (p : I) :
    (wattsStrogatzFullMeasure N k p).map Prod.snd = wattsStrogatzTargetMeasure N k := by
  rw [wattsStrogatzFullMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `wattsStrogatzFullMeasure N k p` (`NeZero N`), slot `s` is rewired to vertex `v` with
exact probability `p / N`. -/
theorem wattsStrogatzFullMeasure_real_rewire_and_target (N k : ℕ) [NeZero N] (p : I)
    (s : WattsStrogatzSlot N k) (v : Fin N) :
    (wattsStrogatzFullMeasure N k p).real {ω | ω.1 s = true ∧ ω.2 s = v} =
      (p : ℝ) / (N : ℝ) := by
  have hset : {ω : (WattsStrogatzSlot N k → Bool) × (WattsStrogatzSlot N k → Fin N) |
      ω.1 s = true ∧ ω.2 s = v} =
      {r : WattsStrogatzSlot N k → Bool | r s = true} ×ˢ
        {t : WattsStrogatzSlot N k → Fin N | t s = v} := rfl
  have hrew : (wattsStrogatzMeasure N k p).real {r | r s = true} = (p : ℝ) := by
    have hmp := measurePreserving_eval
      (fun _ : WattsStrogatzSlot N k ↦ bernoulliMeasure true false p) s
    have hpre : {r : WattsStrogatzSlot N k → Bool | r s = true} =
        (fun r : WattsStrogatzSlot N k → Bool ↦ r s) ⁻¹' {true} := rfl
    rw [wattsStrogatzMeasure_def, hpre, Measure.real,
      hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by decide)
  rw [hset, wattsStrogatzFullMeasure_def, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, hrew, wattsStrogatzTargetMeasure_real_eval_eq]; ring

/-- Uniform-target expectation under the joint Watts–Strogatz law `wattsStrogatzFullMeasure N k p`
(`NeZero N`): `𝔼[f (ω.2 s)] = (∑ v, f v) / N`. -/
theorem integral_target_eval_wattsStrogatzFullMeasure (N k : ℕ) [NeZero N] (p : I)
    (s : WattsStrogatzSlot N k) (f : Fin N → ℝ) :
    ∫ ω, f (ω.2 s) ∂wattsStrogatzFullMeasure N k p = (∑ v : Fin N, f v) / (N : ℝ) := by
  let g : (WattsStrogatzSlot N k → Fin N) → ℝ := fun target ↦ f (target s)
  have hint : ∫ ω, g ω.2 ∂wattsStrogatzFullMeasure N k p =
      ∫ target, g target ∂wattsStrogatzTargetMeasure N k := by
    rw [← wattsStrogatzFullMeasure_map_snd N k p,
      integral_map measurable_snd.aemeasurable
        (measurable_of_finite g).stronglyMeasurable.aestronglyMeasurable]
  exact hint.trans (integral_eval_wattsStrogatzTargetMeasure N k s f)

/-- At `p = 0`, almost surely under `wattsStrogatzFullMeasure N k 0`, the random Watts–Strogatz
graph coincides with `ringLatticeGraph N k`. -/
theorem ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero (N k : ℕ) [NeZero N] :
    ∀ᵐ ω ∂wattsStrogatzFullMeasure N k 0,
      wattsStrogatzGraph N k ω.1 ω.2 = ringLatticeGraph N k := by
  have hmp : MeasurePreserving Prod.fst (wattsStrogatzFullMeasure N k 0)
      (wattsStrogatzMeasure N k 0) := by
    rw [wattsStrogatzFullMeasure_def]; exact measurePreserving_fst
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (ae_wattsStrogatz_rewire_false_of_zero N k)] with ω hω
  rw [show ω.1 = fun _ ↦ false from funext hω, wattsStrogatzGraph_of_rewire_false]

/-- At `p = 0` and `k = 1` (`2 ≤ N`), almost surely under `wattsStrogatzFullMeasure N 1 0`,
the random Watts–Strogatz graph recovers `SimpleGraph.cycleGraph N`. -/
theorem ae_wattsStrogatzFullMeasure_eq_cycleGraph_of_zero {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ ω ∂wattsStrogatzFullMeasure N 1 0,
      wattsStrogatzGraph N 1 ω.1 ω.2 = SimpleGraph.cycleGraph N := by
  have : NeZero N := ⟨by omega⟩
  filter_upwards [ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero N 1] with ω hω
  rw [hω, ringLatticeGraph_one_eq_cycleGraph hN]

/-- At `p = 0`, the expected graph dispersion entropy under `wattsStrogatzFullMeasure N k 0`
equals the dispersion entropy on the deterministic ring lattice `ringLatticeGraph N k`. -/
theorem integral_graphDispersionEntropy_wattsStrogatzFullMeasure_zero (N k : ℕ) [NeZero N]
    (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    ∫ ω, graphDispersionEntropy (wattsStrogatzGraph N k ω.1 ω.2) X m L c
        ∂wattsStrogatzFullMeasure N k 0 =
      graphDispersionEntropy (ringLatticeGraph N k) X m L c := by
  have hcongr : (fun ω : (WattsStrogatzSlot N k → Bool) × (WattsStrogatzSlot N k → Fin N) ↦
      graphDispersionEntropy (wattsStrogatzGraph N k ω.1 ω.2) X m L c) =ᵐ[
        wattsStrogatzFullMeasure N k 0]
      fun _ ↦ graphDispersionEntropy (ringLatticeGraph N k) X m L c := by
    filter_upwards [ae_wattsStrogatzFullMeasure_eq_ringLattice_of_zero N k] with ω hω
    exact graphDispersionEntropy_congr_eq hω X m L c
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

end WattsStrogatz

/-! ### 3. Logistic Map Signals on Ring Lattices -/

section LogisticSignals

/-- Logistic map sequence $x_{n+1} = r x_n (1 - x_n)$ starting at `x₀`. -/
@[expose] def logisticSeq (r x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => r * logisticSeq r x₀ n * (1 - logisticSeq r x₀ n)

/-- Base term of `Papers.arxiv_2303_18079.logisticSeq`. -/
@[simp, grind =] theorem logisticSeq_zero (r x₀ : ℝ) : logisticSeq r x₀ 0 = x₀ := rfl

/-- Recurrence step of `Papers.arxiv_2303_18079.logisticSeq`. -/
@[simp, grind =] theorem logisticSeq_succ (r x₀ : ℝ) (n : ℕ) :
    logisticSeq r x₀ (n + 1) = r * logisticSeq r x₀ n * (1 - logisticSeq r x₀ n) := rfl

/-- Bridge identifying `logisticSeq r x₀ n` with the `n`-th iterate of `Dynamics.logisticMap r`. -/
theorem logisticSeq_eq_iterate_logisticMap (r x₀ : ℝ) (n : ℕ) :
    logisticSeq r x₀ n = ((Dynamics.logisticMap r)^[n]) x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [logisticSeq_succ, Function.iterate_succ_apply', ih, Dynamics.logisticMap_apply]

/-- Graph signal on `Fin N` obtained by indexing `Papers.arxiv_2303_18079.logisticSeq r x₀`. -/
@[expose] def logisticSignal (r x₀ : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun i : Fin N ↦ logisticSeq r x₀ i.val

/-- Definitional expansion of `Papers.arxiv_2303_18079.logisticSignal`. -/
lemma logisticSignal_def (r x₀ : ℝ) (N : ℕ) :
    logisticSignal r x₀ N = fun i : Fin N ↦ logisticSeq r x₀ i.val := rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_18079.logisticSignal`. -/
@[simp, grind =] theorem logisticSignal_apply (r x₀ : ℝ) (N : ℕ) (i : Fin N) :
    logisticSignal r x₀ N i = logisticSeq r x₀ i.val := rfl

/-- Invariance of `[0, 1]` under `Papers.arxiv_2303_18079.logisticSeq` when `0 ≤ r ≤ 4`. -/
theorem logisticSeq_mem_Icc {r x₀ : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (hx₀ : x₀ ∈ Set.Icc 0 1)
    (n : ℕ) : logisticSeq r x₀ n ∈ Set.Icc 0 1 := by
  rw [logisticSeq_eq_iterate_logisticMap]
  exact (Dynamics.mapsTo_logisticMap_unitInterval hr0 hr4).iterate n hx₀

/-- At the nontrivial fixed point `x₀ = 1 - 1 / r` (`1 ≤ r`), `logisticSignal r x₀ N` is
constant. -/
theorem logisticSignal_const_of_fixedPoint {r x₀ : ℝ} (hr : 1 ≤ r) (hx : x₀ = 1 - 1 / r)
    (N : ℕ) : logisticSignal r x₀ N = Function.const (Fin N) x₀ := by
  have hr_ne : r ≠ 0 := by linarith
  have hseq : ∀ n : ℕ, logisticSeq r x₀ n = x₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [logisticSeq_succ, ih, hx]; field_simp [hr_ne]; ring
  funext i; exact hseq i.val

/-- On any ring lattice (`2 ≤ N`, `1 ≤ k`), the dispersion entropy of a fixed-point logistic signal
vanishes. -/
theorem graphDispersionEntropy_ringLattice_logistic_fixedPoint {N k : ℕ} (hN : 2 ≤ N)
    (hk : 1 ≤ k) {r x₀ : ℝ} (hr : 1 ≤ r) (hx : x₀ = 1 - 1 / r) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy (ringLatticeGraph N k) (logisticSignal r x₀ N) m L c = 0 := by
  rw [logisticSignal_const_of_fixedPoint hr hx N]
  exact graphDispersionEntropy_const_of_not_isIsolated (not_isIsolated_ringLatticeGraph hN hk)
    x₀ m L c

/-- Period-2 logistic witness (`r = 49 / 15`, `x₀ = 24 / 49`) on `ringLatticeGraph 4 1` with
`0 < DE_G`. -/
theorem exists_ringLattice_logistic_periodTwo_pos_entropy :
    ∃ (r x₀ : ℝ),
      1 < r ∧ r < 4 ∧
      x₀ ∈ Set.Icc 0 1 ∧
      logisticSeq r x₀ 2 = x₀ ∧
      0 < graphDispersionEntropy (ringLatticeGraph 4 1) (logisticSignal r x₀ 4) 2 1 2 := by
  let r : ℝ := 49 / 15
  let x₀ : ℝ := 24 / 49
  have h1 : logisticSeq r x₀ 1 = 40 / 49 := by
    rw [logisticSeq_succ, logisticSeq_zero]; norm_num [r, x₀]
  have h2 : logisticSeq r x₀ 2 = x₀ := by rw [logisticSeq_succ, h1]; norm_num [r, x₀]
  let X := logisticSignal r x₀ 4
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by
    change logisticSeq r x₀ 0 ≠ logisticSeq r x₀ 1; rw [logisticSeq_zero, h1]; norm_num [x₀]⟩
  exact ⟨r, x₀, by norm_num [r], by norm_num [r], ⟨by norm_num [x₀], by norm_num [x₀]⟩, h2,
    pos_de_of_signalStd_pos (ringLatticeGraph 4 1) hstd⟩

/-- Oscillatory logistic witness (`r = 33 / 10 = 3.3`) on `ringLatticeGraph 4 1` with `0 < DE_G`. -/
theorem exists_ringLattice_logistic_oscillatory_pos_entropy :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1,
      0 < graphDispersionEntropy (ringLatticeGraph 4 1)
        (logisticSignal (33 / 10) x₀ 4) 2 1 2 := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  let X := logisticSignal (33 / 10) (1 / 2) 4
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by
    change logisticSeq (33 / 10) (1 / 2) 0 ≠ logisticSeq (33 / 10) (1 / 2) 1
    rw [logisticSeq_succ, logisticSeq_zero]; norm_num⟩
  exact pos_de_of_signalStd_pos (ringLatticeGraph 4 1) hstd

/-- Chaotic logistic witness (`r = 37 / 10 = 3.7`) on `ringLatticeGraph 4 1` with `0 < DE_G`. -/
theorem exists_ringLattice_logistic_chaotic_pos_entropy :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1,
      0 < graphDispersionEntropy (ringLatticeGraph 4 1)
        (logisticSignal (37 / 10) x₀ 4) 2 1 2 := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  let X := logisticSignal (37 / 10) (1 / 2) 4
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by
    change logisticSeq (37 / 10) (1 / 2) 0 ≠ logisticSeq (37 / 10) (1 / 2) 1
    rw [logisticSeq_succ, logisticSeq_zero]; norm_num⟩
  exact pos_de_of_signalStd_pos (ringLatticeGraph 4 1) hstd

/-- Full-logistic (`r = 4`) chaotic period-3 witness via `TentLogistic` on `ringLatticeGraph 4 1`
with `0 < DE_G`. -/
theorem exists_ringLattice_fullLogistic_chaotic_pos_entropy :
    ∃ y ∈ Set.Icc (0 : ℝ) 1,
      Function.minimalPeriod Dynamics.fullLogisticMap y = 3 ∧
      0 < graphDispersionEntropy (ringLatticeGraph 4 1) (logisticSignal 4 y 4) 2 1 2 := by
  obtain ⟨y, hy, hper⟩ := Dynamics.exists_mem_unitInterval_minimalPeriod_fullLogisticMap
    (n := 3) (by norm_num)
  have hne : y ≠ Dynamics.fullLogisticMap y := by
    intro hfix
    have h1 : Function.minimalPeriod Dynamics.fullLogisticMap y = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix.symm
    omega
  let X := logisticSignal 4 y 4
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by
    change logisticSeq 4 y 0 ≠ logisticSeq 4 y 1
    rw [logisticSeq_succ, logisticSeq_zero, ← Dynamics.fullLogisticMap_apply]
    exact hne⟩
  exact ⟨y, hy, hper, pos_de_of_signalStd_pos (ringLatticeGraph 4 1) hstd⟩

/-- Increasing connectivity `k` in `ringLatticeGraph N k` (`1 ≤ k₁ < k₂`) changes the dispersion
entropy of a logistic signal. -/
theorem exists_ringLattice_k_lt_logistic_entropy_ne :
    ∃ (N k₁ k₂ : ℕ) (r x₀ : ℝ),
      1 ≤ k₁ ∧ k₁ < k₂ ∧
      r ∈ Set.Icc (0 : ℝ) 4 ∧ x₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      graphDispersionEntropy (ringLatticeGraph N k₁) (logisticSignal r x₀ N) 2 1 2 ≠
        graphDispersionEntropy (ringLatticeGraph N k₂) (logisticSignal r x₀ N) 2 1 2 := by
  let r : ℝ := 4
  let x₀ : ℝ := 1 / 4
  let X := logisticSignal r x₀ 4
  have hX : X = ![1 / 4, 3 / 4, 3 / 4, 3 / 4] := by
    have h1 : logisticSeq r x₀ 1 = 3 / 4 := by
      rw [logisticSeq_succ, logisticSeq_zero]; norm_num [r, x₀]
    have h2 : logisticSeq r x₀ 2 = 3 / 4 := by rw [logisticSeq_succ, h1]; norm_num [r]
    have h3 : logisticSeq r x₀ 3 = 3 / 4 := by rw [logisticSeq_succ, h2]; norm_num [r]
    funext i; fin_cases i
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have hmean : signalMean X = 5 / 8 := by rw [signalMean_def, Fin.sum_univ_four, hX]; norm_num
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by rw [hX]; norm_num⟩
  have hG₁ : ringLatticeGraph 4 1 = SimpleGraph.cycleGraph 4 :=
    ringLatticeGraph_one_eq_cycleGraph (by norm_num)
  have hG₂ : ringLatticeGraph 4 2 = ⊤ := by
    ext u v; rw [ringLatticeGraph_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hrow₁ : ∀ v : Fin 4, matrixPatternRow ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![0, 1], ![1, 0], ![1, 1], ![1, 0] ] : Fin 4 → Fin 2 → Fin 2) v := by
    intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v <;> rw [cycleFour_embeddingCol_one, hmean] <;> norm_num [hX]
  have hde₁ : graphDispersionEntropy (ringLatticeGraph 4 1) X 2 1 2 = 3 / 4 := by
    rw [graphDispersionEntropy_congr_eq hG₁]
    let p₁ : (Fin 2 → Fin 2) → ℝ := fun π ↦
      if π = ![0, 1] ∨ π = ![1, 1] then (1 / 4 : ℝ) else if π = ![1, 0] then 1 / 2 else 0
    have hp := patternFreq_fin4_fin2_of_eq _ _ hrow₁
      ![ ![0, 1], ![2, 1] ] (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      p₁ (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [p₁])
    rw [neg_sum_fin2_de _ X _ hp]
    exact de_eq_three_quarters_of_half_quarter (by norm_num [p₁])
  have htop_col : ∀ v : Fin 4, embeddingCol ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ) X 1 1 v =
      (∑ u : Fin 4, X u - X v) / 3 := by
    intro v
    have hrow : walkRowSum ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ) 1 v = 3 := by
      rw [walkRowSum_one, Fin.sum_univ_four]
      fin_cases v <;> simp [SimpleGraph.adjMatrix_apply] <;> norm_num
    rw [embeddingCol_apply, one_mul, pow_one, hrow, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases v <;> simp [SimpleGraph.adjMatrix_apply] <;> ring
  have hrow₂ : ∀ v : Fin 4, matrixPatternRow ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![0, 1], ![1, 0], ![1, 0], ![1, 0] ] : Fin 4 → Fin 2 → Fin 2) v := by
    intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v <;> rw [htop_col, Fin.sum_univ_four, hmean] <;> norm_num [hX]
  have hde₂ : graphDispersionEntropy (ringLatticeGraph 4 2) X 2 1 2 =
      -(1 / 4 * Real.log (1 / 4) + 3 / 4 * Real.log (3 / 4)) / (2 * Real.log 2) := by
    rw [graphDispersionEntropy_congr_eq hG₂]
    let p₂ : (Fin 2 → Fin 2) → ℝ := fun π ↦
      if π = ![0, 1] then (1 / 4 : ℝ) else if π = ![1, 0] then 3 / 4 else 0
    have hp := patternFreq_fin4_fin2_of_eq _ _ hrow₂
      ![ ![0, 1], ![3, 0] ] (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      p₂ (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [p₂])
    rw [neg_sum_fin2_de _ X _ hp]; norm_num [p₂]
  refine ⟨4, 1, 2, r, x₀, le_rfl, by norm_num, ⟨by norm_num [r], by norm_num [r]⟩,
    ⟨by norm_num [x₀], by norm_num [x₀]⟩, ?_⟩
  change graphDispersionEntropy (ringLatticeGraph 4 1) X 2 1 2 ≠
    graphDispersionEntropy (ringLatticeGraph 4 2) X 2 1 2
  rw [hde₁, hde₂]
  intro heq
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : -(1 / 4 * Real.log (1 / 4) + 3 / 4 * Real.log (3 / 4)) = 3 / 2 * Real.log 2 := by
    have hmul := congrArg (· * (2 * Real.log 2)) heq
    rw [div_mul_cancel₀ _ (by linarith)] at hmul
    linarith
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog4, hlog34] at h1
  have hlog_eq : Real.log ((2 : ℝ) ^ 2) = Real.log ((3 : ℝ) ^ 3) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  have hnum : (2 : ℝ) ^ 2 = (3 : ℝ) ^ 3 :=
    Real.log_injOn_pos (by norm_num) (by norm_num) hlog_eq
  norm_num at hnum

end LogisticSignals

/-! ### 4. Sine and Wiener Process Signals under Cycle and Rewired Topologies -/

section SineAndWiener

/-- Periodic sinusoidal graph signal `i ↦ sin (ω * i + φ)` on `Fin N`. -/
@[expose] noncomputable def sineSignal (ω φ : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun i : Fin N ↦ Real.sin (ω * (i.val : ℝ) + φ)

/-- Definitional expansion of `Papers.arxiv_2303_18079.sineSignal`. -/
lemma sineSignal_def (ω φ : ℝ) (N : ℕ) :
    sineSignal ω φ N = fun i : Fin N ↦ Real.sin (ω * (i.val : ℝ) + φ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_18079.sineSignal`. -/
@[simp, grind =] theorem sineSignal_apply (ω φ : ℝ) (N : ℕ) (i : Fin N) :
    sineSignal ω φ N i = Real.sin (ω * (i.val : ℝ) + φ) := rfl

/-- At zero angular frequency `ω = 0`, `sineSignal 0 φ N` is constant. -/
theorem sineSignal_zero_freq (φ : ℝ) (N : ℕ) :
    sineSignal 0 φ N = Function.const (Fin N) (Real.sin φ) := by
  funext i; simp [sineSignal_apply]

/-- On `SimpleGraph.cycleGraph N` (`2 ≤ N`), `DE_G` of `sineSignal 0 φ N` vanishes. -/
theorem graphDispersionEntropy_cycleGraph_sineSignal_zero_freq {N : ℕ} (hN : 2 ≤ N) (φ : ℝ)
    (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy (SimpleGraph.cycleGraph N) (sineSignal 0 φ N) m L c = 0 := by
  rw [sineSignal_zero_freq,
    graphDispersionEntropy_congr_eq (ringLatticeGraph_one_eq_cycleGraph hN).symm]
  exact graphDispersionEntropy_const_of_not_isIsolated
    (not_isIsolated_ringLatticeGraph hN le_rfl) (Real.sin φ) m L c

private def rewireSlotZero : WattsStrogatzSlot 4 1 → Bool :=
  fun s ↦ decide (s.u = 0 ∧ s.step = 1)

private def targetTwo : WattsStrogatzSlot 4 1 → Fin 4 :=
  fun _ ↦ 2

private lemma rewiredCycleFour_adj_iff (u v : Fin 4) :
    (wattsStrogatzGraph 4 1 rewireSlotZero targetTwo).Adj u v ↔
      (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2)) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma rewiredCycleFour_embeddingCol_one (X : Fin 4 → ℝ) :
    let G' := wattsStrogatzGraph 4 1 rewireSlotZero targetTwo
    (embeddingCol (G'.adjMatrix ℝ) X 1 1 0 = (X 2 + X 3) / 2) ∧
    (embeddingCol (G'.adjMatrix ℝ) X 1 1 1 = X 2) ∧
    (embeddingCol (G'.adjMatrix ℝ) X 1 1 2 = (X 0 + X 1 + X 3) / 3) ∧
    (embeddingCol (G'.adjMatrix ℝ) X 1 1 3 = (X 0 + X 2) / 2) := by
  intro G'
  have hrow : ∀ i : Fin 4, walkRowSum (G'.adjMatrix ℝ) 1 i =
      if i = 2 then 3 else if i = 1 then 1 else 2 := fun i ↦ by
    rw [walkRowSum_one, Fin.sum_univ_four]
    simp only [G', SimpleGraph.adjMatrix_apply, rewiredCycleFour_adj_iff]
    fin_cases i <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [embeddingCol_apply, one_mul, pow_one, hrow, Fin.sum_univ_four];
     simp only [G', SimpleGraph.adjMatrix_apply, rewiredCycleFour_adj_iff]; norm_num) <;>
    ring

private lemma cycleFour_vs_rewired_entropy_lt
    (rewire : WattsStrogatzSlot 4 1 → Bool) (target : WattsStrogatzSlot 4 1 → Fin 4)
    {X : Fin 4 → ℝ}
    (hcyc : ∀ v : Fin 4, matrixPatternRow ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![1, 1], ![1, 1], ![1, 1], ![0, 1] ] : Fin 4 → Fin 2 → Fin 2) v)
    (hrew : ∀ v : Fin 4, matrixPatternRow ((wattsStrogatzGraph 4 1 rewire target).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![1, 0], ![1, 1], ![1, 1], ![0, 1] ] : Fin 4 → Fin 2 → Fin 2) v) :
    graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
      graphDispersionEntropy (wattsStrogatzGraph 4 1 rewire target) X 2 1 2 := by
  have hde1 : graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 =
      -(1 / 4 * Real.log (1 / 4) + 3 / 4 * Real.log (3 / 4)) / (2 * Real.log 2) := by
    let p₁ : (Fin 2 → Fin 2) → ℝ := fun π ↦
      if π = ![0, 1] then (1 / 4 : ℝ) else if π = ![1, 1] then 3 / 4 else 0
    have hp := patternFreq_fin4_fin2_of_eq _ _ hcyc
      ![ ![0, 1], ![0, 3] ] (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      p₁ (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [p₁])
    rw [neg_sum_fin2_de _ X _ hp]; norm_num [p₁]
  have hde2 : graphDispersionEntropy (wattsStrogatzGraph 4 1 rewire target) X 2 1 2 = 3 / 4 := by
    let p₂ : (Fin 2 → Fin 2) → ℝ := fun π ↦
      if π = ![0, 1] ∨ π = ![1, 0] then (1 / 4 : ℝ) else if π = ![1, 1] then 1 / 2 else 0
    have hp := patternFreq_fin4_fin2_of_eq _ _ hrew
      ![ ![0, 1], ![1, 2] ] (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      p₂ (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [p₂])
    rw [neg_sum_fin2_de _ X _ hp]
    exact de_eq_three_quarters_of_half_quarter (by norm_num [p₂]; ring)
  rw [hde1, hde2]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog4, hlog34]
  have hpow : Real.log (2 ^ 4 : ℝ) < Real.log (3 ^ 3 : ℝ) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  linarith

/-- Concrete Watts–Strogatz rewiring witness for a periodic sine signal (`ω = π / 2`, `φ = 0` on
`N = 4`): rewiring a single edge of `SimpleGraph.cycleGraph 4` strictly increases `DE_G`. -/
theorem exists_wattsStrogatz_rewire_sineSignal_entropy_lt :
    ∃ (rewire : WattsStrogatzSlot 4 1 → Bool) (target : WattsStrogatzSlot 4 1 → Fin 4),
      let X := sineSignal (Real.pi / 2) 0 4
      graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
        graphDispersionEntropy (wattsStrogatzGraph 4 1 rewire target) X 2 1 2 := by
  refine ⟨rewireSlotZero, targetTwo, ?_⟩
  let X := sineSignal (Real.pi / 2) 0 4
  have hX : X = ![0, 1, 0, -1] := by
    funext i; fin_cases i
    · simp [X, sineSignal_apply]
    · simp [X, sineSignal_apply]
    · simp [X, sineSignal_apply, show Real.pi / 2 * 2 = Real.pi by ring]
    · simp [X, sineSignal_apply, show Real.pi / 2 * 3 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi]
  have hmean : signalMean X = 0 := by rw [signalMean_def, Fin.sum_univ_four, hX]; norm_num
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by rw [hX]; norm_num⟩
  rcases rewiredCycleFour_embeddingCol_one X with ⟨hc0, hc1, hc2, hc3⟩
  refine cycleFour_vs_rewired_entropy_lt rewireSlotZero targetTwo ?_ ?_
  · intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v <;> rw [cycleFour_embeddingCol_one, hmean] <;> norm_num [hX]
  · intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v
    · rw [show (⟨0, _⟩ : Fin 4) = 0 from rfl, hc0, hmean]; norm_num [hX]
    · rw [show (⟨1, _⟩ : Fin 4) = 1 from rfl, hc1, hmean]; norm_num [hX]
    · rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, hc2, hmean]; norm_num [hX]
    · rw [show (⟨3, _⟩ : Fin 4) = 3 from rfl, hc3, hmean]; norm_num [hX]

/-- Uniform grid sample time `i / N ∈ [0, 1]` for vertex `i : Fin N`. -/
@[expose] noncomputable def wienerSampleTime (N : ℕ) (i : Fin N) : I :=
  ⟨(i.val : ℝ) / (N : ℝ), ⟨by positivity,
    div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (Nat.cast_nonneg N)⟩⟩

/-- Graph signal on `Fin N` obtained by sampling a continuous path `γ : C(unitInterval, ℝ)` at
`wienerSampleTime N i`. -/
@[expose] noncomputable def wienerSignal (N : ℕ) (γ : C(I, ℝ)) : Fin N → ℝ :=
  fun i ↦ γ (wienerSampleTime N i)

/-- Definitional expansion of `Papers.arxiv_2303_18079.wienerSignal`. -/
lemma wienerSignal_def (N : ℕ) (γ : C(I, ℝ)) :
    wienerSignal N γ = fun i ↦ γ (wienerSampleTime N i) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_18079.wienerSignal`. -/
@[simp, grind =] theorem wienerSignal_apply (N : ℕ) (γ : C(I, ℝ)) (i : Fin N) :
    wienerSignal N γ i = γ (wienerSampleTime N i) := rfl

/-- Almost surely under any Wiener measure `W` on `C(unitInterval, ℝ)` (in particular
`ProbabilityTheory.levyCiesielskiWienerMeasure`), the initial vertex value
`wienerSignal N γ ⟨0, hN⟩` vanishes. -/
theorem ae_wienerSignal_zero_coord {N : ℕ} (hN : 0 < N) {v : NNReal} {W : Measure C(I, ℝ)}
    (hW : IsWienerMeasure v W) :
    ∀ᵐ γ ∂W, wienerSignal N γ ⟨0, hN⟩ = 0 := by
  filter_upwards [hW.ae_eval_zero] with γ hγ
  have ht : wienerSampleTime N ⟨0, hN⟩ = 0 := Subtype.ext (by simp [wienerSampleTime])
  rw [wienerSignal_apply, ht, hγ]

/-- Under any degenerate variance-`0` Wiener measure `W` (`IsWienerMeasure 0 W`, hence
`W = Measure.dirac 0`), `DE_G` of `wienerSignal N γ` on `SimpleGraph.cycleGraph N` vanishes
almost surely. -/
theorem ae_graphDispersionEntropy_cycleGraph_wienerMeasure_zero {N : ℕ} (hN : 2 ≤ N)
    {W : Measure C(I, ℝ)} (hW : IsWienerMeasure 0 W) (m L c : ℕ) [NeZero c] :
    ∀ᵐ γ ∂W,
      graphDispersionEntropy (SimpleGraph.cycleGraph N) (wienerSignal N γ) m L c = 0 := by
  have hzero : graphDispersionEntropy (SimpleGraph.cycleGraph N) (wienerSignal N 0) m L c = 0 := by
    have hconst : wienerSignal N 0 = Function.const (Fin N) (0 : ℝ) := by
      funext i; simp [wienerSignal_apply]
    rw [hconst, graphDispersionEntropy_congr_eq (ringLatticeGraph_one_eq_cycleGraph hN).symm]
    exact graphDispersionEntropy_const_of_not_isIsolated
      (not_isIsolated_ringLatticeGraph hN le_rfl) 0 m L c
  rw [ae_iff, isWienerMeasure_zero_iff.mp hW, Measure.dirac_apply]
  exact Set.indicator_of_notMem (not_not.mpr hzero) 1

private lemma gaussianReal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Ioo a b) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hvol : (volume : Measure ℝ) (Set.Ioo a b) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  linarith

private lemma schauderTent_wienerSampleTime_four_eq_zero {m : ℕ} (hm : 2 ≤ m) (k : ℕ)
    (i : Fin 4) : schauderTent m k (wienerSampleTime 4 i) = 0 := by
  refine schauderTent_eq_zero_of_notMem_Ioo fun hmem ↦ ?_
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul : ((wienerSampleTime 4 i : I) : ℝ) * (2 : ℝ) ^ m =
      ((i.val * 2 ^ (m - 2) : ℕ) : ℝ) := by
    have hm2 : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
    simp only [wienerSampleTime, Nat.cast_ofNat]
    conv_lhs => rw [hm2, pow_add]
    push_cast
    ring
  have hleft : (k : ℝ) < ((i.val * 2 ^ (m - 2) : ℕ) : ℝ) := by
    rw [← hmul]
    have h1 := mul_lt_mul_of_pos_right hmem.1 hpow
    rwa [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one] at h1
  have hright : ((i.val * 2 ^ (m - 2) : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    rw [← hmul, Nat.cast_succ]
    have h2 := mul_lt_mul_of_pos_right hmem.2 hpow
    rwa [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one] at h2
  have hk1 : k < i.val * 2 ^ (m - 2) := by exact_mod_cast hleft
  have hk2 : i.val * 2 ^ (m - 2) < k + 1 := by exact_mod_cast hright
  omega

private lemma schauderLevelSum_wienerSampleTime_four_eq_zero (ω : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m)
    (i : Fin 4) : schauderLevelSum m ω (wienerSampleTime 4 i) = 0 := by
  rw [schauderLevelSum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [schauderTent_wienerSampleTime_four_eq_zero hm k i, mul_zero]

private lemma levyCiesielskiPath_wienerSampleTime_four {ω : ℕ → ℝ}
    (hω : Summable (fun m ↦ ‖schauderLevelSum m ω‖)) :
    (wienerSignal 4 (levyCiesielskiPath ω) 0 = 0) ∧
    (wienerSignal 4 (levyCiesielskiPath ω) 1 = ω 0 / 4 + ω 1 / 4 + ω 2 * √2 / 4) ∧
    (wienerSignal 4 (levyCiesielskiPath ω) 2 = ω 0 / 2 + ω 1 / 2) ∧
    (wienerSignal 4 (levyCiesielskiPath ω) 3 =
      3 * ω 0 / 4 + ω 1 / 4 + ω 3 * √2 / 4) := by
  have heval (i : Fin 4) : levyCiesielskiPath ω (wienerSampleTime 4 i) =
      ω 0 * (wienerSampleTime 4 i : ℝ) +
        schauderLevelSum 0 ω (wienerSampleTime 4 i) +
        schauderLevelSum 1 ω (wienerSampleTime 4 i) := by
    have hlim := tendsto_levyCiesielskiPath_apply_of_summable hω (wienerSampleTime 4 i)
    have hconst : Filter.Tendsto
        (fun M : ℕ ↦ ω 0 * (wienerSampleTime 4 i : ℝ) +
          ∑ m ∈ Finset.range M, schauderLevelSum m ω (wienerSampleTime 4 i))
        Filter.atTop
        (nhds (ω 0 * (wienerSampleTime 4 i : ℝ) +
          schauderLevelSum 0 ω (wienerSampleTime 4 i) +
          schauderLevelSum 1 ω (wienerSampleTime 4 i))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with M hM
      have hsplit : ∑ m ∈ Finset.range M, schauderLevelSum m ω (wienerSampleTime 4 i) =
          ∑ m ∈ Finset.range 2, schauderLevelSum m ω (wienerSampleTime 4 i) := by
        rw [← Finset.sum_subset (Finset.range_mono hM)]
        intro m hm hnot
        rw [Finset.mem_range] at hm hnot
        exact schauderLevelSum_wienerSampleTime_four_eq_zero ω (not_lt.mp hnot) i
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, add_assoc]
    exact tendsto_nhds_unique hlim hconst
  have ht0 : wienerSampleTime 4 0 = 0 := Subtype.ext (by simp [wienerSampleTime])
  have hs01 : schauderTent 0 0 (wienerSampleTime 4 1) = 1 / 4 := by
    simp only [schauderTent_apply, wienerSampleTime, pow_zero, Real.sqrt_one]
    norm_num
  have hs02 : schauderTent 0 0 (wienerSampleTime 4 2) = 1 / 2 := by
    simp only [schauderTent_apply, wienerSampleTime, pow_zero, Real.sqrt_one]
    norm_num
  have hs03 : schauderTent 0 0 (wienerSampleTime 4 3) = 1 / 4 := by
    simp only [schauderTent_apply, wienerSampleTime, pow_zero, Real.sqrt_one]
    norm_num
  have hs10_1 : schauderTent 1 0 (wienerSampleTime 4 1) = √2 / 4 := by
    simp only [schauderTent_apply, wienerSampleTime, pow_one]
    norm_num
    ring
  have hs10_2 : schauderTent 1 0 (wienerSampleTime 4 2) = 0 :=
    schauderTent_eq_zero_of_right_le (by simp only [wienerSampleTime]; norm_num)
  have hs10_3 : schauderTent 1 0 (wienerSampleTime 4 3) = 0 :=
    schauderTent_eq_zero_of_right_le (by simp only [wienerSampleTime]; norm_num)
  have hs11_1 : schauderTent 1 1 (wienerSampleTime 4 1) = 0 :=
    schauderTent_eq_zero_of_le_left (by simp only [wienerSampleTime]; norm_num)
  have hs11_2 : schauderTent 1 1 (wienerSampleTime 4 2) = 0 :=
    schauderTent_eq_zero_of_le_left (by simp only [wienerSampleTime]; norm_num)
  have hs11_3 : schauderTent 1 1 (wienerSampleTime 4 3) = √2 / 4 := by
    simp only [schauderTent_apply, wienerSampleTime, pow_one]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wienerSignal_apply, ht0, levyCiesielskiPath_apply_zero]
  · rw [wienerSignal_apply, heval 1, schauderLevelSum_apply, schauderLevelSum_apply]
    simp only [pow_zero, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hs01, hs10_1, hs11_1]
    simp only [wienerSampleTime, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    ring
  · rw [wienerSignal_apply, heval 2, schauderLevelSum_apply, schauderLevelSum_apply]
    simp only [pow_zero, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hs02, hs10_2, hs11_2]
    simp only [wienerSampleTime, Fin.val_two, Nat.cast_ofNat]
    ring
  · rw [wienerSignal_apply, heval 3, schauderLevelSum_apply, schauderLevelSum_apply]
    simp only [pow_zero, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hs03, hs10_3, hs11_3]
    simp only [wienerSampleTime, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat]
    ring

private lemma levyCiesielskiPath_rewired_entropy_lt {ω : ℕ → ℝ}
    (hω : Summable (fun m ↦ ‖schauderLevelSum m ω‖))
    (h0 : ω 0 ∈ Set.Ioo (-1 / 20 : ℝ) (1 / 20))
    (h1 : ω 1 ∈ Set.Ioo (-1 / 20 : ℝ) (1 / 20))
    (h2 : ω 2 ∈ Set.Ioo (7 : ℝ) 8)
    (h3 : ω 3 ∈ Set.Ioo (4 : ℝ) (9 / 2)) :
    graphDispersionEntropy (SimpleGraph.cycleGraph 4)
        (wienerSignal 4 (levyCiesielskiPath ω)) 2 1 2 <
      graphDispersionEntropy (wattsStrogatzGraph 4 1 rewireSlotZero targetTwo)
        (wienerSignal 4 (levyCiesielskiPath ω)) 2 1 2 := by
  let X := wienerSignal 4 (levyCiesielskiPath ω)
  obtain ⟨hX0, hX1, hX2, hX3⟩ := levyCiesielskiPath_wienerSampleTime_four hω
  change X 0 = 0 at hX0
  change X 1 = ω 0 / 4 + ω 1 / 4 + ω 2 * √2 / 4 at hX1
  change X 2 = ω 0 / 2 + ω 1 / 2 at hX2
  change X 3 = 3 * ω 0 / 4 + ω 1 / 4 + ω 3 * √2 / 4 at hX3
  have hsq_lo : (7 / 5 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_hi : √2 < (3 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hX1_lo : (97 / 40 : ℝ) < X 1 := by
    nlinarith [h0.1, h1.1, h2.1, hsq_lo]
  have hX1_hi : X 1 < (121 / 40 : ℝ) := by
    nlinarith [h0.2, h1.2, h2.2, hsq_hi]
  have hX2_lo : (-1 / 20 : ℝ) < X 2 := by linarith [h0.1, h1.1]
  have hX2_hi : X 2 < (1 / 20 : ℝ) := by linarith [h0.2, h1.2]
  have hX3_lo : (27 / 20 : ℝ) < X 3 := by
    nlinarith [h0.1, h1.1, h3.1, hsq_lo]
  have hX3_hi : X 3 < (139 / 80 : ℝ) := by
    nlinarith [h0.2, h1.2, h3.2, hsq_hi]
  have hmean : signalMean X = (X 0 + X 1 + X 2 + X 3) / 4 := by
    rw [signalMean_def, Fin.sum_univ_four]; norm_num
  have hmean_lo : (149 / 160 : ℝ) < signalMean X := by linarith
  have hmean_hi : signalMean X < (77 / 64 : ℝ) := by linarith
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by linarith⟩
  rcases rewiredCycleFour_embeddingCol_one X with ⟨hc0, hc1, hc2, hc3⟩
  have hcyc : ∀ v : Fin 4, matrixPatternRow ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![0, 1], ![1, 0], ![0, 1], ![1, 0] ] : Fin 4 → Fin 2 → Fin 2) v := by
    intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v
    · rw [show (⟨0, _⟩ : Fin 4) = 0 from rfl, cycleFour_embeddingCol_one,
        show (0 - 1 : Fin 4) = 3 from rfl, show (0 + 1 : Fin 4) = 1 from rfl]
      split_ifs <;> first | rfl | linarith
    · rw [show (⟨1, _⟩ : Fin 4) = 1 from rfl, cycleFour_embeddingCol_one,
        show (1 - 1 : Fin 4) = 0 from rfl, show (1 + 1 : Fin 4) = 2 from rfl]
      split_ifs <;> first | rfl | linarith
    · rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, cycleFour_embeddingCol_one,
        show (2 - 1 : Fin 4) = 1 from rfl, show (2 + 1 : Fin 4) = 3 from rfl]
      split_ifs <;> first | rfl | linarith
    · rw [show (⟨3, _⟩ : Fin 4) = 3 from rfl, cycleFour_embeddingCol_one,
        show (3 - 1 : Fin 4) = 2 from rfl, show (3 + 1 : Fin 4) = 0 from rfl]
      split_ifs <;> first | rfl | linarith
  have hrew : ∀ v : Fin 4, matrixPatternRow
      ((wattsStrogatzGraph 4 1 rewireSlotZero targetTwo).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![0, 0], ![1, 0], ![0, 1], ![1, 0] ] : Fin 4 → Fin 2 → Fin 2) v := by
    intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v
    · rw [show (⟨0, _⟩ : Fin 4) = 0 from rfl, hc0]
      split_ifs <;> first | rfl | linarith
    · rw [show (⟨1, _⟩ : Fin 4) = 1 from rfl, hc1]
      split_ifs <;> first | rfl | linarith
    · rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, hc2]
      split_ifs <;> first | rfl | linarith
    · rw [show (⟨3, _⟩ : Fin 4) = 3 from rfl, hc3]
      split_ifs <;> first | rfl | linarith
  have hde1 : graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 = 1 / 2 := by
    let p₁ : (Fin 2 → Fin 2) → ℝ := fun π ↦
      if π = ![0, 1] ∨ π = ![1, 0] then (1 / 2 : ℝ) else 0
    have hp := patternFreq_fin4_fin2_of_eq _ _ hcyc
      ![ ![0, 2], ![2, 0] ] (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      p₁ (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [p₁])
    rw [neg_sum_fin2_de _ X _ hp]; norm_num [p₁]
    rw [one_div, Real.log_inv]
    have hne2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hne2]; ring
  have hde2 : graphDispersionEntropy (wattsStrogatzGraph 4 1 rewireSlotZero targetTwo) X 2 1 2 =
      3 / 4 := by
    let p₂ : (Fin 2 → Fin 2) → ℝ := fun π ↦
      if π = ![0, 0] ∨ π = ![0, 1] then (1 / 4 : ℝ) else if π = ![1, 0] then 1 / 2 else 0
    have hp := patternFreq_fin4_fin2_of_eq _ _ hrew
      ![ ![1, 1], ![2, 0] ] (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
      p₂ (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [p₂])
    rw [neg_sum_fin2_de _ X _ hp]
    exact de_eq_three_quarters_of_half_quarter (by norm_num [p₂]; ring)
  change graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
    graphDispersionEntropy (wattsStrogatzGraph 4 1 rewireSlotZero targetTwo) X 2 1 2
  rw [hde1, hde2]; norm_num

/-- Positive Wiener measure (`levyCiesielskiWienerMeasure`) for Watts–Strogatz rewiring strictly
increasing dispersion entropy on `SimpleGraph.cycleGraph 4` relative to the rewired graph for
sampled continuous paths starting at `γ 0 = 0`. -/
theorem exists_wattsStrogatz_rewire_wienerMeasure_pos :
    ∃ (rewire : WattsStrogatzSlot 4 1 → Bool) (target : WattsStrogatzSlot 4 1 → Fin 4),
      0 < levyCiesielskiWienerMeasure
        {γ : C(I, ℝ) |
          γ 0 = 0 ∧
          graphDispersionEntropy (SimpleGraph.cycleGraph 4) (wienerSignal 4 γ) 2 1 2 <
            graphDispersionEntropy (wattsStrogatzGraph 4 1 rewire target)
              (wienerSignal 4 γ) 2 1 2} := by
  refine ⟨rewireSlotZero, targetTwo, ?_⟩
  let E : Set C(I, ℝ) :=
    {γ : C(I, ℝ) |
      γ 0 = 0 ∧
      graphDispersionEntropy (SimpleGraph.cycleGraph 4) (wienerSignal 4 γ) 2 1 2 <
        graphDispersionEntropy (wattsStrogatzGraph 4 1 rewireSlotZero targetTwo)
          (wienerSignal 4 γ) 2 1 2}
  let S : Set (ℕ → ℝ) := {ω : ℕ → ℝ | Summable (fun m ↦ ‖schauderLevelSum m ω‖)}
  let coordSet : ℕ → Set ℝ := fun i ↦
    if i = 0 then Set.Ioo (-1 / 20 : ℝ) (1 / 20)
    else if i = 1 then Set.Ioo (-1 / 20 : ℝ) (1 / 20)
    else if i = 2 then Set.Ioo (7 : ℝ) 8
    else Set.Ioo (4 : ℝ) (9 / 2)
  let B : Set (ℕ → ℝ) := (↑(Finset.range 4) : Set ℕ).pi coordSet
  have hB_meas : ∀ i ∈ Finset.range 4, MeasurableSet (coordSet i) := fun i _ ↦ by
    dsimp only [coordSet]; split_ifs <;> exact measurableSet_Ioo
  have hB_eq : levyCiesielskiBaseMeasure B =
      ∏ i ∈ Finset.range 4, gaussianReal 0 1 (coordSet i) := by
    rw [levyCiesielskiBaseMeasure_def]
    exact Measure.infinitePi_pi (fun _ : ℕ ↦ gaussianReal 0 1) hB_meas
  have hB_pos : 0 < levyCiesielskiBaseMeasure B := by
    rw [hB_eq, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    interval_cases i
    · exact (gaussianReal_Ioo_pos (by norm_num : (-1 / 20 : ℝ) < 1 / 20)).ne'
    · exact (gaussianReal_Ioo_pos (by norm_num : (-1 / 20 : ℝ) < 1 / 20)).ne'
    · exact (gaussianReal_Ioo_pos (by norm_num : (7 : ℝ) < 8)).ne'
    · exact (gaussianReal_Ioo_pos (by norm_num : (4 : ℝ) < 9 / 2)).ne'
  have hSc : levyCiesielskiBaseMeasure Sᶜ = 0 := ae_iff.mp ae_summable_schauderLevelSum
  have hle_inter : levyCiesielskiBaseMeasure B ≤ levyCiesielskiBaseMeasure (B ∩ S) := by
    calc
      levyCiesielskiBaseMeasure B
          ≤ levyCiesielskiBaseMeasure ((B ∩ S) ∪ Sᶜ) :=
            measure_mono fun ω hω ↦ by by_cases hS : ω ∈ S <;> simp [hω, hS]
      _ ≤ levyCiesielskiBaseMeasure (B ∩ S) + levyCiesielskiBaseMeasure Sᶜ :=
            measure_union_le _ _
      _ = levyCiesielskiBaseMeasure (B ∩ S) := by rw [hSc, add_zero]
  have hsub : B ∩ S ⊆ levyCiesielskiPath ⁻¹' E := fun ω ⟨hB, hS⟩ ↦ by
    have h0 : ω 0 ∈ Set.Ioo (-1 / 20 : ℝ) (1 / 20) := by
      simpa [coordSet] using hB 0 (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide)))
    have h1 : ω 1 ∈ Set.Ioo (-1 / 20 : ℝ) (1 / 20) := by
      simpa [coordSet] using hB 1 (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide)))
    have h2 : ω 2 ∈ Set.Ioo (7 : ℝ) 8 := by
      simpa [coordSet] using hB 2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide)))
    have h3 : ω 3 ∈ Set.Ioo (4 : ℝ) (9 / 2) := by
      simpa [coordSet] using hB 3 (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide)))
    exact ⟨levyCiesielskiPath_apply_zero ω, levyCiesielskiPath_rewired_entropy_lt hS h0 h1 h2 h3⟩
  have hmap : levyCiesielskiBaseMeasure (levyCiesielskiPath ⁻¹' E) ≤
      levyCiesielskiWienerMeasure E := by
    rw [levyCiesielskiWienerMeasure_def]
    exact Measure.le_map_apply measurable_levyCiesielskiPath.aemeasurable E
  exact hB_pos.trans_le (hle_inter.trans ((measure_mono hsub).trans hmap))

/-- Pointwise Watts–Strogatz rewiring witness for a continuous Wiener-sample path
`γ : C(unitInterval, ℝ)` starting at `γ 0 = 0`, derived from positivity of
`levyCiesielskiWienerMeasure`. -/
theorem exists_wattsStrogatz_rewire_wienerSignal_entropy_lt :
    ∃ (γ : C(I, ℝ)) (rewire : WattsStrogatzSlot 4 1 → Bool)
      (target : WattsStrogatzSlot 4 1 → Fin 4),
      γ 0 = 0 ∧
      graphDispersionEntropy (SimpleGraph.cycleGraph 4) (wienerSignal 4 γ) 2 1 2 <
        graphDispersionEntropy (wattsStrogatzGraph 4 1 rewire target) (wienerSignal 4 γ) 2 1 2 := by
  obtain ⟨rewire, target, hpos⟩ := exists_wattsStrogatz_rewire_wienerMeasure_pos
  have hne : ({γ : C(I, ℝ) |
      γ 0 = 0 ∧
      graphDispersionEntropy (SimpleGraph.cycleGraph 4) (wienerSignal 4 γ) 2 1 2 <
        graphDispersionEntropy (wattsStrogatzGraph 4 1 rewire target)
          (wienerSignal 4 γ) 2 1 2}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨γ, hγ0, hlt⟩ := hne
  exact ⟨γ, rewire, target, hγ0, hlt⟩

end SineAndWiener

end Papers.arxiv_2303_18079

end
