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

public import Papers.arxiv_2303_18079.WattsStrogatz
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.Probability.BrownianMotion.LevyCiesielski

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Small-World Networks: Logistic, Sine, and Wiener Process Signals

Formalization of logistic-map graph signals across fixed-point, periodic, oscillatory, and chaotic
regimes, periodic sine signals, and Wiener process trajectories on regular ring lattices and
Watts–Strogatz rewired networks (imported from `Papers.arxiv_2303_18079.WattsStrogatz`), adapted
from Fabila-Carrasco, Tan, and Escudero, *Dispersion entropy: A Measure of Irregularity for Graph
Signals* (`arXiv:2303.18079`), declared inside `namespace Papers.arxiv_2303_18079`.

## Main declarations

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
  `exists_wattsStrogatz_rewire_sineSignal_entropy_lt`,
  `wattsStrogatzGraphMeasure_sineSignal_entropy_lt_pos`, `wienerSampleTime`, `wienerSignal`,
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

/-! ### 1. Logistic Map Signals on Ring Lattices -/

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

/-! ### 2. Sine and Wiener Process Signals under Cycle and Rewired Topologies -/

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

private lemma wattsStrogatzSlotList_four_one :
    wattsStrogatzSlotList 4 1 =
      [⟨0, 1, by decide, by decide⟩, ⟨1, 1, by decide, by decide⟩,
       ⟨2, 1, by decide, by decide⟩, ⟨3, 1, by decide, by decide⟩] := by
  decide

private lemma rewiredCycleFour_eq :
    wattsStrogatzGraph 4 1 rewireSlotZero targetTwo =
      wattsStrogatzRewireStep (ringLatticeGraph 4 1)
        (⟨0, 1, by decide, by decide⟩ : WattsStrogatzSlot 4 1) true 2 := by
  rw [wattsStrogatzGraph_def, wattsStrogatzSlotList_four_one,
    wattsStrogatzFold_cons, wattsStrogatzFold_cons, wattsStrogatzFold_cons,
    wattsStrogatzFold_cons, wattsStrogatzFold_nil]
  have hf0 : rewireSlotZero ⟨0, 1, by decide, by decide⟩ = true := rfl
  have hf1 : rewireSlotZero ⟨1, 1, by decide, by decide⟩ = false := rfl
  have hf2 : rewireSlotZero ⟨2, 1, by decide, by decide⟩ = false := rfl
  have hf3 : rewireSlotZero ⟨3, 1, by decide, by decide⟩ = false := rfl
  have ht : ∀ s, targetTwo s = 2 := fun _ ↦ rfl
  rw [hf0, hf1, hf2, hf3, ht, ht, ht, ht,
    wattsStrogatzRewireStep_false, wattsStrogatzRewireStep_false, wattsStrogatzRewireStep_false]

private lemma rewiredCycleFour_adj_iff (u v : Fin 4) :
    (wattsStrogatzGraph 4 1 rewireSlotZero targetTwo).Adj u v ↔
      (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2)) := by
  rw [rewiredCycleFour_eq, wattsStrogatzRewireStep_adj_of_valid (by decide) (by decide)]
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

/-- For any `0 < p < 1`, `wattsStrogatzGraphMeasure 4 1 p` assigns strictly positive probability to
rewired graphs whose dispersion entropy on `sineSignal (Real.pi / 2) 0 4` strictly exceeds that of
`SimpleGraph.cycleGraph 4`. -/
theorem wattsStrogatzGraphMeasure_sineSignal_entropy_lt_pos {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    let X := sineSignal (Real.pi / 2) 0 4
    0 < wattsStrogatzGraphMeasure 4 1 p
      {G : SimpleGraph (Fin 4) |
        graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
          @graphDispersionEntropy (Fin 4) _ _ G (Classical.decRel G.Adj) X 2 1 2 _} := by
  classical
  let : MeasurableSpace (SimpleGraph (Fin 4)) := ⊤
  let X := sineSignal (Real.pi / 2) 0 4
  let G₀ := wattsStrogatzGraph 4 1 rewireSlotZero targetTwo
  let E : Set (SimpleGraph (Fin 4)) :=
    {G : SimpleGraph (Fin 4) |
      graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
        @graphDispersionEntropy (Fin 4) _ _ G (Classical.decRel G.Adj) X 2 1 2 _}
  have hlt : graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
      graphDispersionEntropy G₀ X 2 1 2 := by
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
  have hG₀E : G₀ ∈ E := by
    change graphDispersionEntropy (SimpleGraph.cycleGraph 4) X 2 1 2 <
      @graphDispersionEntropy (Fin 4) _ _ G₀ (Classical.decRel G₀.Adj) X 2 1 2 _
    rw [← @graphDispersionEntropy_congr_eq (Fin 4) _ _ G₀ G₀ _ (Classical.decRel G₀.Adj)
      rfl X 2 1 2 _]
    exact hlt
  have hsupp : G₀ ∈ (wattsStrogatzGraphPMF 4 1 p).support := by
    let s₀ : WattsStrogatzSlot 4 1 := ⟨0, 1, by decide, by decide⟩
    let Inv : List (WattsStrogatzSlot 4 1) → SimpleGraph (Fin 4) → Prop :=
      fun l' G' ↦ l'.Nodup ∧ (s₀ ∈ l' → ¬ G'.Adj 0 2)
    refine mem_support_wattsStrogatzGraphPMF_of_invariant hp0 hp1 rewireSlotZero targetTwo Inv
      ⟨nodup_wattsStrogatzSlotList 4 1, fun _ ↦ by decide⟩ ?_ ?_
    · intro s l' G' ⟨hnod, hnot⟩
      rw [List.nodup_cons] at hnod
      refine ⟨hnod.2, fun hs₀ ↦ ?_⟩
      by_cases heq : s = s₀
      · subst heq; exact absurd hs₀ hnod.1
      · have hfalse : rewireSlotZero s = false := by
          simp only [rewireSlotZero, decide_eq_false_iff_not]
          intro ⟨hu, hstep⟩
          exact heq (WattsStrogatzSlot.ext hu hstep)
        rw [hfalse, wattsStrogatzRewireStep_false]
        exact hnot (List.mem_cons_of_mem s hs₀)
    · intro s l' G' _ ⟨_, hnot⟩ hs
      have hs_eq : s = s₀ := by
        simp only [rewireSlotZero, decide_eq_true_eq] at hs
        exact WattsStrogatzSlot.ext hs.1 hs.2
      subst hs_eq
      rw [mem_wattsStrogatzValidTargets]
      exact ⟨by decide, hnot List.mem_cons_self⟩
  calc
    0 < wattsStrogatzGraphPMF 4 1 p G₀ :=
      (PMF.apply_pos_iff _ _).mpr hsupp
    _ = wattsStrogatzGraphMeasure 4 1 p {G₀} :=
      (wattsStrogatzGraphMeasure_apply_singleton 4 1 p G₀).symm
    _ ≤ wattsStrogatzGraphMeasure 4 1 p E :=
      measure_mono (Set.singleton_subset_iff.mpr hG₀E)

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
