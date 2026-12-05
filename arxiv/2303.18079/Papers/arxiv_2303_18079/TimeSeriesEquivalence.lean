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

public import PaperLib.Combinatorics.Digraph.Hero
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2303_18079.DispersionEntropy

import Mathlib.Tactic.FinCases

/-!
# Directed Paths, Time-Series Equivalence, and Positive Affine Invariance

Formalization of the directed path digraph $\overrightarrow{P}$, classical univariate time-series
dispersion entropy $\mathrm{DE}$, equivalence $\mathrm{DE}(m, L, c) =
\mathrm{DE}_{\overrightarrow{P}}(m, L, c)$ (Proposition 1), positive affine invariance of the
normal cumulative distribution function (`NCDF`) and dispersion entropy, and non-vacuity and
directed-vs-undirected path separation witnesses from Fabila-Carrasco, Tan, and Escudero,
*Dispersion entropy: A Measure of Irregularity for Graph Signals* (`arXiv:2303.18079`).

## Main declarations

- **Directed path digraph and matrix powers**: `Papers.arxiv_2303_18079.directedPath`,
  `Papers.arxiv_2303_18079.directedPath_eq_directedPathFin`,
  `Papers.arxiv_2303_18079.instDecidableRelDirectedPathAdj`,
  `Papers.arxiv_2303_18079.directedPath_def`,
  `Papers.arxiv_2303_18079.directedPath_adj`, `Papers.arxiv_2303_18079.isLoopless_directedPath`,
  `Papers.arxiv_2303_18079.isOriented_directedPath`,
  `Papers.arxiv_2303_18079.directedPath_adjMatrix_apply`,
  `Papers.arxiv_2303_18079.directedPath_adjMatrix_pow_apply`,
  `Papers.arxiv_2303_18079.walkRowSum_directedPath`,
  `Papers.arxiv_2303_18079.mem_activeVertices_directedPath_iff`,
  `Papers.arxiv_2303_18079.activeVertices_directedPath_eq_map`,
  `Papers.arxiv_2303_18079.card_activeVertices_directedPath`,
  `Papers.arxiv_2303_18079.embeddingCol_directedPath_apply`,
  `Papers.arxiv_2303_18079.embeddingRow_directedPath_apply`.
- **Classical univariate time-series dispersion entropy ($\mathrm{DE}$)**:
  `Papers.arxiv_2303_18079.timeSeriesPatternRow`,
  `Papers.arxiv_2303_18079.timeSeriesPatternRow_def`,
  `Papers.arxiv_2303_18079.timeSeriesPatternRow_apply`,
  `Papers.arxiv_2303_18079.timeSeriesPatternRow_const`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_def`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_def`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_nonneg`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_le_one`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_mem_Icc`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_nonneg`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_le_one`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_mem_Icc`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_eq_zero_iff`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_eq_one_iff`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_eq_zero_iff`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_eq_one_iff`.
- **Equivalence of $\mathrm{DE}$ and $\mathrm{DE}_{\overrightarrow{P}}$**:
  `Papers.arxiv_2303_18079.matrixPatternRow_directedPath_comp_castLEEmb`,
  `Papers.arxiv_2303_18079.patternFreq_directedPath_eq`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_eq_digraphDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_eq_digraphDispersionEntropy`.
- **Positive affine invariance**: `Papers.arxiv_2303_18079.signalMean_affine`,
  `Papers.arxiv_2303_18079.signalVar_affine`, `Papers.arxiv_2303_18079.signalStd_affine`,
  `Papers.arxiv_2303_18079.signalStd_affine_of_nonneg`,
  `Papers.arxiv_2303_18079.normalCdf_affine`,
  `Papers.arxiv_2303_18079.ncdfMap_affine`, `Papers.arxiv_2303_18079.signalNcdfMap_affine`,
  `Papers.arxiv_2303_18079.embeddingCol_affine_of_rowSum_ne_zero`,
  `Papers.arxiv_2303_18079.matrixPatternRow_affine_of_mem_activeVertices`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_affine_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_affine`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_affine`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_affine`.
- **Non-vacuity and separation witnesses**:
  `Papers.arxiv_2303_18079.directedPath_five_timeSeries_witness`,
  `Papers.arxiv_2303_18079.directedPath_four_ne_pathGraph_four_witness`.
- **Supplemental-section indexing counterexamples**:
  `Papers.arxiv_2303_18079.walkRowSum_directedPath_cutoff_counterexample`,
  `Papers.arxiv_2303_18079.embeddingCol_directedPath_last_entry_counterexample`,
  `Papers.arxiv_2303_18079.directedPath_unrestricted_freq_sum_counterexample`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 199–205 and Supplemental Section II (lines 371–427):
  `Papers.arxiv_2303_18079.directedPath`,
  `Papers.arxiv_2303_18079.directedPath_adjMatrix_apply`,
  `Papers.arxiv_2303_18079.directedPath_adjMatrix_pow_apply`,
  `Papers.arxiv_2303_18079.walkRowSum_directedPath`,
  `Papers.arxiv_2303_18079.mem_activeVertices_directedPath_iff`,
  `Papers.arxiv_2303_18079.activeVertices_directedPath_eq_map`,
  `Papers.arxiv_2303_18079.card_activeVertices_directedPath`,
  `Papers.arxiv_2303_18079.embeddingCol_directedPath_apply`,
  `Papers.arxiv_2303_18079.embeddingRow_directedPath_apply`,
  `Papers.arxiv_2303_18079.timeSeriesPatternRow`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy`,
  `Papers.arxiv_2303_18079.patternFreq_directedPath_eq`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith_eq_digraphDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_eq_digraphDispersionEntropy`.
- Lines 186–188 (NCDF standardization and map invariance under positive affine scaling):
  `Papers.arxiv_2303_18079.signalMean_affine`, `Papers.arxiv_2303_18079.signalVar_affine`,
  `Papers.arxiv_2303_18079.signalStd_affine`, `Papers.arxiv_2303_18079.normalCdf_affine`,
  `Papers.arxiv_2303_18079.ncdfMap_affine`, `Papers.arxiv_2303_18079.signalNcdfMap_affine`,
  `Papers.arxiv_2303_18079.embeddingCol_affine_of_rowSum_ne_zero`,
  `Papers.arxiv_2303_18079.matrixPatternRow_affine_of_mem_activeVertices`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_affine_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_affine`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_affine`,
  `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy_affine`.

## Formalization notes

See `Papers/arxiv_2303_18079/README.md` (`## Formalization Notes`) for three literal indexing
discrepancies in the supplemental material of
`Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`) at lines
352–354, 397–403, and 408, witnessed by
`Papers.arxiv_2303_18079.directedPath_unrestricted_freq_sum_counterexample`,
`Papers.arxiv_2303_18079.walkRowSum_directedPath_cutoff_counterexample`, and
`Papers.arxiv_2303_18079.embeddingCol_directedPath_last_entry_counterexample`.
-/

public section

namespace Papers.arxiv_2303_18079

/-! ### 1. Directed Path Digraph and Adjacency Matrix Powers -/

section DirectedPath

/-- The directed path $\overrightarrow{P}$ on `N` vertices (`Fin N`), with directed arcs
`(i, j)` whenever `i.val + 1 = j.val`. -/
abbrev directedPath (N : ℕ) : Digraph (Fin N) :=
  Digraph.directedPathFin N

/-- `Papers.arxiv_2303_18079.directedPath` is definitionally equal to the canonical
`Digraph.directedPathFin`. -/
lemma directedPath_eq_directedPathFin (N : ℕ) :
    directedPath N = Digraph.directedPathFin N :=
  rfl

/-- Decidability of adjacency in `Papers.arxiv_2303_18079.directedPath`. -/
scoped instance instDecidableRelDirectedPathAdj (N : ℕ) :
    DecidableRel (directedPath N).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val))

/-- Definitional unfolding of `Papers.arxiv_2303_18079.directedPath`. -/
lemma directedPath_def (N : ℕ) :
    directedPath N = ⟨fun i j ↦ i.val + 1 = j.val⟩ :=
  Digraph.directedPathFin_def N

/-- Adjacency characterization for `Papers.arxiv_2303_18079.directedPath`. -/
theorem directedPath_adj {N : ℕ} (i j : Fin N) :
    (directedPath N).Adj i j ↔ i.val + 1 = j.val :=
  Digraph.directedPathFin_adj i j

/-- `Papers.arxiv_2303_18079.directedPath N` is oriented (asymmetric). -/
theorem isOriented_directedPath (N : ℕ) : (directedPath N).IsOriented := by
  rw [Digraph.isOriented_iff]
  intro i j hij hji
  rw [directedPath_adj] at hij hji
  omega

/-- `Papers.arxiv_2303_18079.directedPath N` is loopless. -/
theorem isLoopless_directedPath (N : ℕ) : (directedPath N).IsLoopless :=
  (isOriented_directedPath N).isLoopless

/-- Entry `(i, j)` of the real adjacency matrix of `directedPath N` is `1` when
`i.val + 1 = j.val` and `0` otherwise. -/
theorem directedPath_adjMatrix_apply {N : ℕ} (i j : Fin N) :
    ((directedPath N).adjMatrix ℝ) i j = if i.val + 1 = j.val then 1 else 0 := by
  simp only [Digraph.adjMatrix_apply, directedPath_adj]

/-- Entry `(i, j)` of `((directedPath N).adjMatrix ℝ) ^ k` is `1` when `i.val + k = j.val` and
`0` otherwise, for every `k : ℕ`. -/
theorem directedPath_adjMatrix_pow_apply {N : ℕ} (k : ℕ) (i j : Fin N) :
    ((directedPath N).adjMatrix ℝ ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hval : i.val ≠ j.val := Fin.val_ne_of_ne h
      simp [h, hval]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.val + (k + 1) = j.val
    · have hl : i.val + k < N := by omega
      let l₀ : Fin N := ⟨i.val + k, hl⟩
      have hsingle :
          ∑ l : Fin N, ((directedPath N).adjMatrix ℝ ^ k) i l *
              ((directedPath N).adjMatrix ℝ) l j =
            ((directedPath N).adjMatrix ℝ ^ k) i l₀ *
              ((directedPath N).adjMatrix ℝ) l₀ j := by
        refine Finset.sum_eq_single l₀ ?_ (fun hmem ↦ (hmem (Finset.mem_univ l₀)).elim)
        intro l _ hlne
        have hval : i.val + k ≠ l.val := fun heq ↦ hlne (Fin.ext heq.symm)
        rw [ih i l, ite_eq_right hval, zero_mul]
      rw [hsingle, ih i l₀, directedPath_adjMatrix_apply, ite_eq_left rfl,
        ite_eq_left (by dsimp [l₀]; omega), one_mul, ite_eq_left h]
    · have hzero :
          ∑ l : Fin N, ((directedPath N).adjMatrix ℝ ^ k) i l *
              ((directedPath N).adjMatrix ℝ) l j = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [ih i l, directedPath_adjMatrix_apply]
        split_ifs with h1 h2
        · exfalso; omega
        · simp
        · simp
        · simp
      rw [hzero, ite_eq_right h]

/-- The `r`-walk row sum of `directedPath N` at vertex `i` is `1` when `i.val + r < N` and `0`
otherwise. -/
theorem walkRowSum_directedPath {N : ℕ} (r : ℕ) (i : Fin N) :
    walkRowSum ((directedPath N).adjMatrix ℝ) r i = if i.val + r < N then 1 else 0 := by
  rw [walkRowSum_def]
  simp_rw [directedPath_adjMatrix_pow_apply]
  by_cases h : i.val + r < N
  · let j₀ : Fin N := ⟨i.val + r, h⟩
    have hsum : (∑ j : Fin N, if i.val + r = j.val then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        have hval : i.val + r ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
        simp [hval]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    rw [hsum, ite_eq_left h]
  · have hsum : (∑ j : Fin N, if i.val + r = j.val then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : i.val + r ≠ j.val := fun heq ↦ h (heq ▸ j.isLt)
      simp [hj]
    rw [hsum, ite_eq_right h]

/-- Active-vertex characterization for `directedPath N`: for all `m L : ℕ`, vertex `i : Fin N`
lies in `activeVertices ((directedPath N).adjMatrix ℝ) m L` if and only if
`i.val + (m - 1) * L < N`. -/
theorem mem_activeVertices_directedPath_iff {N m L : ℕ} {i : Fin N} :
    i ∈ activeVertices ((directedPath N).adjMatrix ℝ) m L ↔ i.val + (m - 1) * L < N := by
  rw [mem_activeVertices_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.zero_sub, Nat.zero_mul, Nat.add_zero, i.isLt, iff_true]
    intro k
    exact Fin.elim0 k
  · constructor
    · intro h
      let k₀ : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      have hk₀ := h k₀
      rw [walkRowSum_directedPath] at hk₀
      dsimp only [k₀] at hk₀
      split_ifs at hk₀ with hlt
      · exact hlt
      · exact (hk₀ rfl).elim
    · intro hlt k
      rw [walkRowSum_directedPath]
      have hk : k.val * L ≤ (m - 1) * L := Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt k.isLt)
      have hklt : i.val + k.val * L < N := lt_of_le_of_lt (Nat.add_le_add_left hk i.val) hlt
      rw [ite_eq_left hklt]
      exact one_ne_zero

/-- The active vertex finset of `directedPath N` for embedding dimension `m` and delay `L` is
the image of `Fin (N - (m - 1) * L)` under `Fin.castLEEmb`. -/
theorem activeVertices_directedPath_eq_map (N m L : ℕ) :
    activeVertices ((directedPath N).adjMatrix ℝ) m L =
      (Finset.univ : Finset (Fin (N - (m - 1) * L))).map (Fin.castLEEmb (Nat.sub_le N _)) := by
  ext i
  rw [mem_activeVertices_directedPath_iff, Finset.mem_map]
  constructor
  · intro hi
    refine ⟨⟨i.val, Nat.lt_sub_of_add_lt hi⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · rintro ⟨j, _, rfl⟩
    exact Nat.add_lt_of_lt_sub j.isLt

/-- The number of active vertices in `directedPath N` for parameters `m` and `L` is
`N - (m - 1) * L`. -/
theorem card_activeVertices_directedPath (N m L : ℕ) :
    (activeVertices ((directedPath N).adjMatrix ℝ) m L).card = N - (m - 1) * L := by
  rw [activeVertices_directedPath_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Entry `(i)` of the `k`-th embedding column on `directedPath N` evaluates to
`X ⟨i.val + k * L, hi⟩` whenever `i.val + k * L < N`. -/
theorem embeddingCol_directedPath_apply {N : ℕ} (X : Fin N → ℝ) (L k : ℕ) {i : Fin N}
    (hi : i.val + k * L < N) :
    embeddingCol ((directedPath N).adjMatrix ℝ) X L k i = X ⟨i.val + k * L, hi⟩ := by
  rw [embeddingCol_apply, walkRowSum_directedPath, ite_eq_left hi, inv_one, one_mul]
  simp_rw [directedPath_adjMatrix_pow_apply]
  let j₀ : Fin N := ⟨i.val + k * L, hi⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    have hval : i.val + k * L ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
    simp [hval]
  · intro hmem
    exact (hmem (Finset.mem_univ j₀)).elim

/-- Coordinate `k` of the embedding row at an active vertex `i` of `directedPath N` evaluates to
`X ⟨i.val + k.val * L, _⟩`. -/
theorem embeddingRow_directedPath_apply {N : ℕ} (X : Fin N → ℝ) {m L : ℕ} {i : Fin N}
    (hi : i ∈ activeVertices ((directedPath N).adjMatrix ℝ) m L) (k : Fin m) :
    embeddingRow ((directedPath N).adjMatrix ℝ) X m L i k =
      X ⟨i.val + k.val * L,
        (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt k.isLt))
          i.val).trans_lt (mem_activeVertices_directedPath_iff.mp hi)⟩ := by
  rw [embeddingRow_apply]
  exact embeddingCol_directedPath_apply X L k.val _

end DirectedPath

/-! ### 2. Classical Univariate Time-Series Dispersion Entropy -/

section TimeSeriesDispersionEntropy

/-- Classical time-series dispersion pattern row `(F (X (i + k * L)))_{k < m}` for univariate
signal `X : Fin N → ℝ`, class map `F : ℝ → Fin c`, embedding dimension `m`, delay `L`, and window
index `i : Fin (N - (m - 1) * L)`. -/
def timeSeriesPatternRow {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ)
    (i : Fin (N - (m - 1) * L)) : Fin m → Fin c :=
  fun k : Fin m ↦
    F (X (⟨i.val + k.val * L,
      (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt k.isLt))
        i.val).trans_lt (Nat.add_lt_of_lt_sub i.isLt)⟩ : Fin N))

/-- Definitional unfolding of `Papers.arxiv_2303_18079.timeSeriesPatternRow`. -/
lemma timeSeriesPatternRow_def {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ)
    (i : Fin (N - (m - 1) * L)) :
    timeSeriesPatternRow X F m L i =
      fun k : Fin m ↦
        F (X (⟨i.val + k.val * L,
          (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt k.isLt))
            i.val).trans_lt (Nat.add_lt_of_lt_sub i.isLt)⟩ : Fin N)) := by
  rfl

/-- Coordinate `k` of `Papers.arxiv_2303_18079.timeSeriesPatternRow`. -/
@[simp, grind =]
theorem timeSeriesPatternRow_apply {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ)
    (i : Fin (N - (m - 1) * L)) (k : Fin m) :
    timeSeriesPatternRow X F m L i k =
      F (X ⟨i.val + k.val * L,
        (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt k.isLt))
          i.val).trans_lt (Nat.add_lt_of_lt_sub i.isLt)⟩) := by
  rfl

/-- On a constant time series `Function.const (Fin N) a`, every window row is `fun _ ↦ F a`. -/
@[simp]
theorem timeSeriesPatternRow_const {N : ℕ} (a : ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ)
    (i : Fin (N - (m - 1) * L)) :
    timeSeriesPatternRow (Function.const (Fin N) a) F m L i = fun _ ↦ F a := by
  funext k
  rw [timeSeriesPatternRow_apply, Function.const_apply]

/-- Classical univariate time-series dispersion entropy with an arbitrary class map
`F : ℝ → Fin c`. -/
noncomputable def timeSeriesDispersionEntropyWith {N : ℕ} (X : Fin N → ℝ) {c : ℕ}
    (F : ℝ → Fin c) (m L : ℕ) : ℝ :=
  normalizedPatternEntropy (timeSeriesPatternRow X F m L) Finset.univ

/-- Definitional unfolding of `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith`. -/
lemma timeSeriesDispersionEntropyWith_def {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) :
    timeSeriesDispersionEntropyWith X F m L =
      normalizedPatternEntropy (timeSeriesPatternRow X F m L) Finset.univ := by
  rfl

/-- Classical univariate time-series dispersion entropy $\mathrm{DE}(\mathbf{X}, m, L, c)$ using
the empirical NCDF class map `signalNcdfMap X c`. -/
noncomputable def timeSeriesDispersionEntropy {N : ℕ} (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    ℝ :=
  timeSeriesDispersionEntropyWith X (signalNcdfMap X c) m L

/-- Definitional unfolding of `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy`. -/
lemma timeSeriesDispersionEntropy_def {N : ℕ} (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    timeSeriesDispersionEntropy X m L c =
      timeSeriesDispersionEntropyWith X (signalNcdfMap X c) m L := by
  rfl

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith` is nonnegative. -/
theorem timeSeriesDispersionEntropyWith_nonneg {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : 0 ≤ timeSeriesDispersionEntropyWith X F m L :=
  normalizedPatternEntropy_nonneg _ _

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith` is at most `1`. -/
theorem timeSeriesDispersionEntropyWith_le_one {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : timeSeriesDispersionEntropyWith X F m L ≤ 1 :=
  normalizedPatternEntropy_le_one _ _

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith` lies in `[0, 1]`. -/
theorem timeSeriesDispersionEntropyWith_mem_Icc {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : timeSeriesDispersionEntropyWith X F m L ∈ Set.Icc 0 1 :=
  normalizedPatternEntropy_mem_Icc _ _

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy` is nonnegative. -/
theorem timeSeriesDispersionEntropy_nonneg {N : ℕ} (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    0 ≤ timeSeriesDispersionEntropy X m L c :=
  timeSeriesDispersionEntropyWith_nonneg X _ m L

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy` is at most `1`. -/
theorem timeSeriesDispersionEntropy_le_one {N : ℕ} (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    timeSeriesDispersionEntropy X m L c ≤ 1 :=
  timeSeriesDispersionEntropyWith_le_one X _ m L

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy` lies in `[0, 1]`. -/
theorem timeSeriesDispersionEntropy_mem_Icc {N : ℕ} (X : Fin N → ℝ) (m L c : ℕ) [NeZero c] :
    timeSeriesDispersionEntropy X m L c ∈ Set.Icc 0 1 :=
  timeSeriesDispersionEntropyWith_mem_Icc X _ m L

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropyWith` of any constant signal vanishes. -/
theorem timeSeriesDispersionEntropyWith_const {N : ℕ} (a : ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : timeSeriesDispersionEntropyWith (Function.const (Fin N) a) F m L = 0 := by
  rw [timeSeriesDispersionEntropyWith_def]
  exact normalizedPatternEntropy_eq_zero_of_const (π := fun _ : Fin m ↦ F a) fun i _ ↦
    timeSeriesPatternRow_const a F m L i

/-- `Papers.arxiv_2303_18079.timeSeriesDispersionEntropy` of any constant signal vanishes. -/
theorem timeSeriesDispersionEntropy_const {N : ℕ} (a : ℝ) (m L c : ℕ) [NeZero c] :
    timeSeriesDispersionEntropy (Function.const (Fin N) a) m L c = 0 :=
  timeSeriesDispersionEntropyWith_const a _ m L

private lemma two_le_card_timeSeries_pattern {m c : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c) :
    2 ≤ Fintype.card (Fin m → Fin c) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc
    2 ≤ c := hc
    _ = c ^ 1 := (pow_one c).symm
    _ ≤ c ^ m := Nat.pow_le_pow_right (by omega) hm

private lemma univ_nonempty_sub {N m L : ℕ} (hN : (m - 1) * L < N) :
    (Finset.univ : Finset (Fin (N - (m - 1) * L))).Nonempty :=
  ⟨⟨0, Nat.sub_pos_of_lt hN⟩, Finset.mem_univ _⟩

/-- For `1 ≤ m`, `2 ≤ c`, and `(m - 1) * L < N`, `timeSeriesDispersionEntropyWith` vanishes if
and only if all time-series pattern rows are identical. -/
theorem timeSeriesDispersionEntropyWith_eq_zero_iff {N : ℕ} (X : Fin N → ℝ) {c : ℕ}
    (F : ℝ → Fin c) {m : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c) {L : ℕ} (hN : (m - 1) * L < N) :
    timeSeriesDispersionEntropyWith X F m L = 0 ↔
      ∃ π : Fin m → Fin c, ∀ i : Fin (N - (m - 1) * L), timeSeriesPatternRow X F m L i = π := by
  rw [timeSeriesDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_zero_iff (univ_nonempty_sub hN)
      (two_le_card_timeSeries_pattern hm hc)]
  simp only [Finset.mem_univ, forall_true_left]

/-- For `1 ≤ m`, `2 ≤ c`, and `(m - 1) * L < N`, `timeSeriesDispersionEntropyWith` equals `1` if
and only if every dispersion pattern occurs with uniform frequency `(c ^ m)⁻¹`. -/
theorem timeSeriesDispersionEntropyWith_eq_one_iff {N : ℕ} (X : Fin N → ℝ) {c : ℕ}
    (F : ℝ → Fin c) {m : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c) {L : ℕ} (hN : (m - 1) * L < N) :
    timeSeriesDispersionEntropyWith X F m L = 1 ↔
      ∀ π : Fin m → Fin c,
        patternFreq (timeSeriesPatternRow X F m L) Finset.univ π = ((c : ℝ) ^ m)⁻¹ := by
  rw [timeSeriesDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_one_iff (univ_nonempty_sub hN)
      (two_le_card_timeSeries_pattern hm hc)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- For `1 ≤ m`, `2 ≤ c`, and `(m - 1) * L < N`, `timeSeriesDispersionEntropy` vanishes if and
only if all time-series pattern rows under `signalNcdfMap X c` are identical. -/
theorem timeSeriesDispersionEntropy_eq_zero_iff {N : ℕ} (X : Fin N → ℝ) {m L c : ℕ} [NeZero c]
    (hm : 1 ≤ m) (hc : 2 ≤ c) (hN : (m - 1) * L < N) :
    timeSeriesDispersionEntropy X m L c = 0 ↔
      ∃ π : Fin m → Fin c,
        ∀ i : Fin (N - (m - 1) * L), timeSeriesPatternRow X (signalNcdfMap X c) m L i = π :=
  timeSeriesDispersionEntropyWith_eq_zero_iff X (signalNcdfMap X c) hm hc hN

/-- For `1 ≤ m`, `2 ≤ c`, and `(m - 1) * L < N`, `timeSeriesDispersionEntropy` equals `1` if and
only if every dispersion pattern occurs with uniform frequency `(c ^ m)⁻¹`. -/
theorem timeSeriesDispersionEntropy_eq_one_iff {N : ℕ} (X : Fin N → ℝ) {m L c : ℕ} [NeZero c]
    (hm : 1 ≤ m) (hc : 2 ≤ c) (hN : (m - 1) * L < N) :
    timeSeriesDispersionEntropy X m L c = 1 ↔
      ∀ π : Fin m → Fin c,
        patternFreq (timeSeriesPatternRow X (signalNcdfMap X c) m L) Finset.univ π =
          ((c : ℝ) ^ m)⁻¹ :=
  timeSeriesDispersionEntropyWith_eq_one_iff X (signalNcdfMap X c) hm hc hN

end TimeSeriesDispersionEntropy

/-! ### 3. Proposition 1: Equivalence of $\mathrm{DE}$ and $\mathrm{DE}_{\overrightarrow{P}}$ -/

section Equivalence

/-- Precomposing the directed-path pattern rows with `Fin.castLEEmb` recovers the classical
univariate time-series pattern rows. -/
theorem matrixPatternRow_directedPath_comp_castLEEmb {N : ℕ} (X : Fin N → ℝ) {c : ℕ}
    (F : ℝ → Fin c) (m L : ℕ) :
    matrixPatternRow ((directedPath N).adjMatrix ℝ) X F m L ∘
        Fin.castLEEmb (Nat.sub_le N ((m - 1) * L)) =
      timeSeriesPatternRow X F m L := by
  funext i k
  rw [Function.comp_apply, matrixPatternRow_apply, timeSeriesPatternRow_apply]
  have hi : Fin.castLEEmb (Nat.sub_le N ((m - 1) * L)) i ∈
      activeVertices ((directedPath N).adjMatrix ℝ) m L := by
    rw [activeVertices_directedPath_eq_map]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [embeddingRow_directedPath_apply X hi k]
  rfl

/-- Active-vertex pattern frequencies on `directedPath N` coincide with classical univariate
time-series pattern frequencies. -/
theorem patternFreq_directedPath_eq {N : ℕ} (X : Fin N → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) (π : Fin m → Fin c) :
    patternFreq (matrixPatternRow ((directedPath N).adjMatrix ℝ) X F m L)
        (activeVertices ((directedPath N).adjMatrix ℝ) m L) π =
      patternFreq (timeSeriesPatternRow X F m L) Finset.univ π := by
  rw [activeVertices_directedPath_eq_map, patternFreq_map_emb,
    matrixPatternRow_directedPath_comp_castLEEmb]

/-- **Equivalence of $\mathrm{DE}$ and $\mathrm{DE}_{\overrightarrow{P}}$ (general class map)**:
for every time series `X : Fin N → ℝ`, class map `F : ℝ → Fin c`, and parameters `m, L : ℕ`,
`timeSeriesDispersionEntropyWith X F m L = digraphDispersionEntropyWith (directedPath N) X F m L`.
-/
theorem timeSeriesDispersionEntropyWith_eq_digraphDispersionEntropyWith {N : ℕ} (X : Fin N → ℝ)
    {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    timeSeriesDispersionEntropyWith X F m L =
      digraphDispersionEntropyWith (directedPath N) X F m L := by
  rw [digraphDispersionEntropyWith_def, matrixDispersionEntropyWith_def,
    timeSeriesDispersionEntropyWith_def, activeVertices_directedPath_eq_map]
  exact (normalizedPatternEntropy_map_finset (Fin.castLEEmb (Nat.sub_le N _))
    (matrixPatternRow_directedPath_comp_castLEEmb X F m L) Finset.univ).symm

/-- **Equivalence of classical and directed-path dispersion entropy**: for every univariate time
series `X : Fin N → ℝ` and
all parameters `m, L, c : ℕ` (`[NeZero c]`), classical dispersion entropy equals directed-path
dispersion entropy:
`timeSeriesDispersionEntropy X m L c = digraphDispersionEntropy (directedPath N) X m L c`. -/
theorem timeSeriesDispersionEntropy_eq_digraphDispersionEntropy {N : ℕ} (X : Fin N → ℝ)
    (m L c : ℕ) [NeZero c] :
    timeSeriesDispersionEntropy X m L c =
      digraphDispersionEntropy (directedPath N) X m L c := by
  rw [timeSeriesDispersionEntropy_def, digraphDispersionEntropy_def]
  exact timeSeriesDispersionEntropyWith_eq_digraphDispersionEntropyWith X (signalNcdfMap X c) m L

end Equivalence

/-! ### 4. Positive Affine Invariance of NCDF and Dispersion Entropy -/

section AffineInvariance

/-- On a nonempty finite vertex type, `signalMean` is affine-equivariant:
`signalMean (fun v ↦ a * X v + b) = a * signalMean X + b`. -/
theorem signalMean_affine {V : Type*} [Fintype V] [Nonempty V] (X : V → ℝ) (a b : ℝ) :
    signalMean (fun v ↦ a * X v + b) = a * signalMean X + b := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [signalMean_def, signalMean_def]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- Population empirical variance scales quadratically and is shift-invariant under affine
transformations: `signalVar (fun v ↦ a * X v + b) = a ^ 2 * signalVar X`. -/
theorem signalVar_affine {V : Type*} [Fintype V] (X : V → ℝ) (a b : ℝ) :
    signalVar (fun v ↦ a * X v + b) = a ^ 2 * signalVar X := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [signalVar_def]
  · rw [signalVar_def, signalVar_def, signalMean_affine]
    have hterm : ∀ v : V,
        (a * X v + b - (a * signalMean X + b)) ^ 2 = a ^ 2 * (X v - signalMean X) ^ 2 :=
      fun v ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]

/-- Empirical standard deviation scales by `|a|` and is shift-invariant under affine
transformations: `signalStd (fun v ↦ a * X v + b) = |a| * signalStd X`. -/
theorem signalStd_affine {V : Type*} [Fintype V] (X : V → ℝ) (a b : ℝ) :
    signalStd (fun v ↦ a * X v + b) = |a| * signalStd X := by
  rw [signalStd_def, signalVar_affine, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
    signalStd_def]

/-- For `0 ≤ a`, empirical standard deviation scales by `a` and is shift-invariant under affine
transformations: `signalStd (fun v ↦ a * X v + b) = a * signalStd X`. -/
theorem signalStd_affine_of_nonneg {V : Type*} [Fintype V] (X : V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : signalStd (fun v ↦ a * X v + b) = a * signalStd X := by
  rw [signalStd_affine, abs_of_nonneg ha]

/-- Positive affine invariance of `normalCdf` for `0 < a` and `0 ≤ σ`:
`normalCdf (a * μ + b) (a * σ) (a * x + b) = normalCdf μ σ x`. -/
theorem normalCdf_affine {μ σ a : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (b x : ℝ) :
    normalCdf (a * μ + b) (a * σ) (a * x + b) = normalCdf μ σ x := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [mul_zero, normalCdf_zero_std, normalCdf_zero_std]
  · have haσ : 0 < a * σ := mul_pos ha hσ_pos
    rw [normalCdf_eq_erf haσ, normalCdf_eq_erf hσ_pos]
    have harg : (a * x + b - (a * μ + b)) / (a * σ * Real.sqrt 2) =
        (x - μ) / (σ * Real.sqrt 2) := by
      have ha0 : a ≠ 0 := ha.ne'
      field_simp
      ring
    rw [harg]

/-- Positive affine invariance of `ncdfMap` for `0 < a` and `0 ≤ σ`:
`ncdfMap c (a * μ + b) (a * σ) (a * x + b) = ncdfMap c μ σ x`. -/
theorem ncdfMap_affine (c : ℕ) [NeZero c] {μ σ a : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (b x : ℝ) :
    ncdfMap c (a * μ + b) (a * σ) (a * x + b) = ncdfMap c μ σ x := by
  rw [ncdfMap_def, ncdfMap_def, normalCdf_affine ha hσ]

/-- Positive affine invariance of the empirical NCDF class map `signalNcdfMap`: for `0 < a` and
any `b, x : ℝ`, `signalNcdfMap (fun v ↦ a * X v + b) c (a * x + b) = signalNcdfMap X c x`. -/
theorem signalNcdfMap_affine {V : Type*} [Fintype V] (X : V → ℝ) (c : ℕ) [NeZero c] {a : ℝ}
    (ha : 0 < a) (b x : ℝ) :
    signalNcdfMap (fun v ↦ a * X v + b) c (a * x + b) = signalNcdfMap X c x := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hstd1 : signalStd (fun v ↦ a * X v + b) = 0 := by
      rw [signalStd_def, signalVar_def, Fintype.card_eq_zero]
      simp
    have hstd2 : signalStd X = 0 := by
      rw [signalStd_def, signalVar_def, Fintype.card_eq_zero]
      simp
    rw [signalNcdfMap_def, signalNcdfMap_def, ncdfMap_def, ncdfMap_def, hstd1, hstd2,
      normalCdf_zero_std, normalCdf_zero_std]
  · rw [signalNcdfMap_def, signalNcdfMap_def, signalMean_affine,
      signalStd_affine_of_nonneg X ha.le b]
    exact ncdfMap_affine c ha (signalStd_nonneg X) b x

/-- At any vertex `i` whose `(k * L)`-walk row sum is nonzero, the `k`-th embedding column is
affine-equivariant:
`embeddingCol W (fun v ↦ a * X v + b) L k i = a * embeddingCol W X L k i + b`. -/
theorem embeddingCol_affine_of_rowSum_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (X : V → ℝ) {L k : ℕ} {i : V} (hi : walkRowSum W (k * L) i ≠ 0)
    (a b : ℝ) :
    embeddingCol W (fun v ↦ a * X v + b) L k i = a * embeddingCol W X L k i + b := by
  rw [embeddingCol_apply, embeddingCol_apply]
  have hsum :
      ∑ j : V, (W ^ (k * L)) i j * (a * X j + b) =
        a * (∑ j : V, (W ^ (k * L)) i j * X j) + b * walkRowSum W (k * L) i := by
    have hsplit : ∀ j : V,
        (W ^ (k * L)) i j * (a * X j + b) =
          a * ((W ^ (k * L)) i j * X j) + b * (W ^ (k * L)) i j :=
      fun j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← walkRowSum_def]
  rw [hsum, mul_add, mul_left_comm, mul_left_comm _ b, inv_mul_cancel₀ hi, mul_one]

/-- Positive affine invariance of dispersion pattern rows at active vertices: for `0 < a` and
`i ∈ activeVertices W m L`, the transformed signal yields the same pattern row at `i`. -/
theorem matrixPatternRow_affine_of_mem_activeVertices {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (X : V → ℝ) {m L : ℕ} (c : ℕ) [NeZero c] {i : V}
    (hi : i ∈ activeVertices W m L) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    matrixPatternRow W (fun v ↦ a * X v + b) (signalNcdfMap (fun v ↦ a * X v + b) c) m L i =
      matrixPatternRow W X (signalNcdfMap X c) m L i := by
  funext k
  rw [matrixPatternRow_apply, matrixPatternRow_apply, embeddingRow_apply, embeddingRow_apply,
    embeddingCol_affine_of_rowSum_ne_zero X (mem_activeVertices_iff.mp hi k) a b,
    signalNcdfMap_affine X c ha b]

private lemma patternFreq_congr {V α : Type*} [DecidableEq α] {rows₁ rows₂ : V → α}
    {S : Finset V} (h : ∀ v ∈ S, rows₁ v = rows₂ v) (π : α) :
    patternFreq rows₁ S π = patternFreq rows₂ S π := by
  rw [patternFreq_def, patternFreq_def]
  have hfilt : S.filter (fun v ↦ rows₁ v = π) = S.filter (fun v ↦ rows₂ v = π) :=
    Finset.filter_congr fun v hv ↦ by rw [h v hv]
  rw [hfilt]

private lemma normalizedPatternEntropy_congr {V α : Type*} [Fintype α] [DecidableEq α]
    {rows₁ rows₂ : V → α} {S : Finset V} (h : ∀ v ∈ S, rows₁ v = rows₂ v) :
    normalizedPatternEntropy rows₁ S = normalizedPatternEntropy rows₂ S := by
  by_cases hS : S.Nonempty
  · rw [normalizedPatternEntropy_def, dite_eq_left hS, normalizedPatternEntropy_def,
      dite_eq_left hS]
    have hpmf : patternPMF rows₁ S hS = patternPMF rows₂ S hS := by
      ext π
      rw [patternPMF_apply, patternPMF_apply, patternFreq_congr h π]
    rw [hpmf]
  · rw [normalizedPatternEntropy_def, dite_eq_right hS, normalizedPatternEntropy_def,
      dite_eq_right hS]

/-- Positive affine invariance of undirected graph dispersion entropy on simple graphs without
isolated vertices. -/
theorem graphDispersionEntropy_affine_of_not_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ v : V, ¬ G.IsIsolated v)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    graphDispersionEntropy G (fun v ↦ a * X v + b) m L c =
      graphDispersionEntropy G X m L c := by
  have hact := activeVertices_simpleGraph_eq_univ_of_not_isIsolated hG m L
  rw [graphDispersionEntropy_def, graphDispersionEntropy_def, graphDispersionEntropyWith_def,
    graphDispersionEntropyWith_def]
  refine normalizedPatternEntropy_congr fun v hv ↦ ?_
  rw [← hact] at hv
  exact matrixPatternRow_affine_of_mem_activeVertices X c hv ha b

/-- Positive affine invariance of undirected graph dispersion entropy on connected simple graphs
over a nontrivial finite vertex type. -/
theorem graphDispersionEntropy_affine_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    graphDispersionEntropy G (fun v ↦ a * X v + b) m L c =
      graphDispersionEntropy G X m L c :=
  graphDispersionEntropy_affine_of_not_isIsolated (fun v ↦ hG.preconnected.not_isIsolated v)
    X m L c ha b

/-- Positive affine invariance of weighted/matrix dispersion entropy for `0 < a`. -/
theorem matrixDispersionEntropy_affine {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) (m L c : ℕ) [NeZero c] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    matrixDispersionEntropy W (fun v ↦ a * X v + b) m L c =
      matrixDispersionEntropy W X m L c := by
  rw [matrixDispersionEntropy_def, matrixDispersionEntropy_def, matrixDispersionEntropyWith_def,
    matrixDispersionEntropyWith_def]
  exact normalizedPatternEntropy_congr fun v hv ↦
    matrixPatternRow_affine_of_mem_activeVertices X c hv ha b

/-- Positive affine invariance of directed graph dispersion entropy for `0 < a`. -/
theorem digraphDispersionEntropy_affine {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    digraphDispersionEntropy D (fun v ↦ a * X v + b) m L c =
      digraphDispersionEntropy D X m L c := by
  rw [digraphDispersionEntropy_def, digraphDispersionEntropy_def,
    digraphDispersionEntropyWith_def, digraphDispersionEntropyWith_def,
    ← matrixDispersionEntropy_def, ← matrixDispersionEntropy_def]
  exact matrixDispersionEntropy_affine (D.adjMatrix ℝ) X m L c ha b

/-- Positive affine invariance of classical univariate time-series dispersion entropy for
`0 < a`. -/
theorem timeSeriesDispersionEntropy_affine {N : ℕ} (X : Fin N → ℝ) (m L c : ℕ) [NeZero c]
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    timeSeriesDispersionEntropy (fun i ↦ a * X i + b) m L c =
      timeSeriesDispersionEntropy X m L c := by
  rw [timeSeriesDispersionEntropy_eq_digraphDispersionEntropy,
    timeSeriesDispersionEntropy_eq_digraphDispersionEntropy]
  exact digraphDispersionEntropy_affine (directedPath N) X m L c ha b

end AffineInvariance

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 5` with signal `![0, 1, 2, 3, 4]`, `m = 2`, `L = 1`, `c = 2`:
`directedPath 5` has `4` active vertices, `timeSeriesDispersionEntropy` agrees with
`digraphDispersionEntropy (directedPath 5)`, and the entropy lies strictly inside `(0, 1)`. -/
theorem directedPath_five_timeSeries_witness :
    let X : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    (activeVertices ((directedPath 5).adjMatrix ℝ) 2 1).card = 4 ∧
      0 < signalStd X ∧
      timeSeriesDispersionEntropy X 2 1 2 =
        digraphDispersionEntropy (directedPath 5) X 2 1 2 ∧
      0 < timeSeriesDispersionEntropy X 2 1 2 ∧
      timeSeriesDispersionEntropy X 2 1 2 < 1 := by
  intro X
  have hcard : (activeVertices ((directedPath 5).adjMatrix ℝ) 2 1).card = 4 := by
    rw [card_activeVertices_directedPath]
  have hmean : signalMean X = 2 := by
    rw [signalMean_def]
    norm_num [X, Fin.sum_univ_five]
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
  have heq := timeSeriesDispersionEntropy_eq_digraphDispersionEntropy X 2 1 2
  have hmem := timeSeriesDispersionEntropy_mem_Icc X 2 1 2
  have hF0 : signalNcdfMap X 2 0 = 0 := signalNcdfMap_two_lt_mean hstd 0 (by rw [hmean]; norm_num)
  have hF1 : signalNcdfMap X 2 1 = 0 := signalNcdfMap_two_lt_mean hstd 1 (by rw [hmean]; norm_num)
  have hF2 : signalNcdfMap X 2 2 = 1 := signalNcdfMap_two_ge_mean hstd 2 (by rw [hmean])
  have hF3 : signalNcdfMap X 2 3 = 1 := signalNcdfMap_two_ge_mean hstd 3 (by rw [hmean]; norm_num)
  have hF4 : signalNcdfMap X 2 4 = 1 := signalNcdfMap_two_ge_mean hstd 4 (by rw [hmean]; norm_num)
  have hrow0 : timeSeriesPatternRow X (signalNcdfMap X 2) 2 1 0 = ![0, 0] := by
    funext k
    fin_cases k <;> simp [timeSeriesPatternRow_apply, X, hF0, hF1]
  have hrow1 : timeSeriesPatternRow X (signalNcdfMap X 2) 2 1 1 = ![0, 1] := by
    funext k
    fin_cases k <;> simp [timeSeriesPatternRow_apply, X, hF1, hF2]
  have hne_zero : timeSeriesDispersionEntropy X 2 1 2 ≠ 0 := by
    rw [ne_eq, timeSeriesDispersionEntropy_eq_zero_iff X (by norm_num) (by norm_num) (by norm_num)]
    rintro ⟨π, hπ⟩
    have heq01 : (0 : Fin 2) = 1 := by
      have hc0 : (0 : Fin 2) = π 1 := by
        have h := congrFun (hπ 0) 1
        rwa [hrow0] at h
      have hc1 : (1 : Fin 2) = π 1 := by
        have h := congrFun (hπ 1) 1
        rwa [hrow1] at h
      exact hc0.trans hc1.symm
    exact Fin.zero_ne_one heq01
  have hne_one : timeSeriesDispersionEntropy X 2 1 2 ≠ 1 := by
    rw [ne_eq, timeSeriesDispersionEntropy_eq_one_iff X (by norm_num) (by norm_num) (by norm_num)]
    intro hunif
    let f : Fin 4 → Fin 2 → Fin 2 := ![ ![0, 0], ![0, 1], ![1, 1], ![1, 1] ]
    have hf : ∀ i : Fin 4, timeSeriesPatternRow X (signalNcdfMap X 2) 2 1 i = f i := by
      intro i
      fin_cases i
      · exact hrow0
      · exact hrow1
      · funext k; fin_cases k <;> simp [timeSeriesPatternRow_apply, f, X, hF2, hF3]
      · funext k; fin_cases k <;> simp [timeSeriesPatternRow_apply, f, X, hF3, hF4]
    have havoid : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        timeSeriesPatternRow X (signalNcdfMap X 2) 2 1 i ≠ ![1, 0] := by
      intro i _
      rw [hf i]
      fin_cases i <;> decide
    have hfreq0 :
        patternFreq (timeSeriesPatternRow X (signalNcdfMap X 2) 2 1) Finset.univ ![1, 0] = 0 :=
      (patternFreq_eq_zero_iff _ Finset.univ_nonempty ![1, 0]).mpr havoid
    have hfreq1 := hunif ![1, 0]
    rw [hfreq0] at hfreq1
    norm_num at hfreq1
  exact ⟨hcard, hstd, heq, lt_of_le_of_ne hmem.1 hne_zero.symm, lt_of_le_of_ne hmem.2 hne_one⟩

private lemma pathFour_walkRowSum_one (i : Fin 4) :
    walkRowSum ((SimpleGraph.pathGraph 4).adjMatrix ℝ) 1 i = if i = 0 ∨ i = 3 then 1 else 2 := by
  rw [walkRowSum_one, Fin.sum_univ_four]
  fin_cases i <;>
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj] <;>
    norm_num

private lemma pathFour_embeddingCol_one (i : Fin 4) :
    embeddingCol ((SimpleGraph.pathGraph 4).adjMatrix ℝ) ![0, 1, 2, 3] 1 1 i =
      if i = 0 ∨ i = 1 then 1 else 2 := by
  rw [embeddingCol_apply, one_mul, pow_one, pathFour_walkRowSum_one, Fin.sum_univ_four]
  (fin_cases i <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]); norm_num

private lemma sum_fin_two_fun (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ π : Fin 2 → Fin 2, F π = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun π ↦ (π 0, π 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun π ↦ funext fun k ↦ by fin_cases k <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change F ![0, 0] + F ![0, 1] + (F ![1, 0] + F ![1, 1]) =
    F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1]
  ring

/-- Separation witness on `Fin 4` with signal `X = ![0, 1, 2, 3]`: directed-path dispersion
entropy `digraphDispersionEntropy (directedPath 4) X 2 1 2` (`Real.log 3 / Real.log 4`) differs
strictly from undirected-path dispersion entropy
`graphDispersionEntropy (SimpleGraph.pathGraph 4) X 2 1 2` (`Real.log 2 / Real.log 4`). -/
theorem directedPath_four_ne_pathGraph_four_witness :
    let X : Fin 4 → ℝ := ![0, 1, 2, 3]
    digraphDispersionEntropy (directedPath 4) X 2 1 2 ≠
      graphDispersionEntropy (SimpleGraph.pathGraph 4) X 2 1 2 := by
  intro X
  have hmean : signalMean X = 3 / 2 := by
    rw [signalMean_def]
    norm_num [X, Fin.sum_univ_four]
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
  have hF0 : signalNcdfMap X 2 0 = 0 := signalNcdfMap_two_lt_mean hstd 0 (by rw [hmean]; norm_num)
  have hF1 : signalNcdfMap X 2 1 = 0 := signalNcdfMap_two_lt_mean hstd 1 (by rw [hmean]; norm_num)
  have hF2 : signalNcdfMap X 2 2 = 1 := signalNcdfMap_two_ge_mean hstd 2 (by rw [hmean]; norm_num)
  have hF3 : signalNcdfMap X 2 3 = 1 := signalNcdfMap_two_ge_mean hstd 3 (by rw [hmean]; norm_num)
  have hcard_pat : (Fintype.card (Fin 2 → Fin 2) : ℝ) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hdir : digraphDispersionEntropy (directedPath 4) X 2 1 2 = Real.log 3 / Real.log 4 := by
    rw [← timeSeriesDispersionEntropy_eq_digraphDispersionEntropy,
      timeSeriesDispersionEntropy_def, timeSeriesDispersionEntropyWith_def,
      normalizedPatternEntropy_eq_neg_sum, hcard_pat]
    let f : Fin 3 → Fin 2 → Fin 2 := ![ ![0, 0], ![0, 1], ![1, 1] ]
    have hf : timeSeriesPatternRow X (signalNcdfMap X 2) 2 1 = f := by
      funext i k
      fin_cases i <;> fin_cases k <;> simp [timeSeriesPatternRow_apply, f, X, hF0, hF1, hF2, hF3]
    have h00 : patternFreq f Finset.univ ![0, 0] = 1 / 3 := by
      have hc : (Finset.univ.filter fun i : Fin 3 ↦ f i = ![0, 0]).card = 1 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    have h01 : patternFreq f Finset.univ ![0, 1] = 1 / 3 := by
      have hc : (Finset.univ.filter fun i : Fin 3 ↦ f i = ![0, 1]).card = 1 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    have h10 : patternFreq f Finset.univ ![1, 0] = 0 := by
      have hc : (Finset.univ.filter fun i : Fin 3 ↦ f i = ![1, 0]).card = 0 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    have h11 : patternFreq f Finset.univ ![1, 1] = 1 / 3 := by
      have hc : (Finset.univ.filter fun i : Fin 3 ↦ f i = ![1, 1]).card = 1 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    rw [hf, sum_fin_two_fun, h00, h01, h10, h11]
    simp only [zero_mul, add_zero, one_div, Real.log_inv]
    ring
  have hundir :
      graphDispersionEntropy (SimpleGraph.pathGraph 4) X 2 1 2 = Real.log 2 / Real.log 4 := by
    rw [graphDispersionEntropy_def, graphDispersionEntropyWith_def,
      normalizedPatternEntropy_eq_neg_sum, hcard_pat]
    let g : Fin 4 → Fin 2 → Fin 2 := ![ ![0, 0], ![0, 0], ![1, 1], ![1, 1] ]
    have hg :
        matrixPatternRow ((SimpleGraph.pathGraph 4).adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 = g := by
      funext i k
      rw [matrixPatternRow_apply, embeddingRow_apply]
      fin_cases i <;> fin_cases k
      · rw [embeddingCol_zero]; simpa [g, X] using hF0
      · rw [pathFour_embeddingCol_one]; simpa [g] using hF1
      · rw [embeddingCol_zero]; simpa [g, X] using hF1
      · rw [pathFour_embeddingCol_one]; simpa [g] using hF1
      · rw [embeddingCol_zero]; simpa [g, X] using hF2
      · rw [pathFour_embeddingCol_one]; simpa [g] using hF2
      · rw [embeddingCol_zero]; simpa [g, X] using hF3
      · rw [pathFour_embeddingCol_one]; simpa [g] using hF2
    have h00 : patternFreq g Finset.univ ![0, 0] = 1 / 2 := by
      have hc : (Finset.univ.filter fun i : Fin 4 ↦ g i = ![0, 0]).card = 2 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    have h01 : patternFreq g Finset.univ ![0, 1] = 0 := by
      have hc : (Finset.univ.filter fun i : Fin 4 ↦ g i = ![0, 1]).card = 0 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    have h10 : patternFreq g Finset.univ ![1, 0] = 0 := by
      have hc : (Finset.univ.filter fun i : Fin 4 ↦ g i = ![1, 0]).card = 0 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    have h11 : patternFreq g Finset.univ ![1, 1] = 1 / 2 := by
      have hc : (Finset.univ.filter fun i : Fin 4 ↦ g i = ![1, 1]).card = 2 := by decide
      rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num
    rw [hg, sum_fin_two_fun, h00, h01, h10, h11]
    simp only [zero_mul, add_zero, one_div, Real.log_inv]
    ring
  rw [hdir, hundir]
  exact ne_of_gt (div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num))
    (Real.log_pos (by norm_num)))

end Witnesses

/-! ### 6. Supplemental-Section Indexing Counterexamples -/

section IndexingCounterexamples

/-- Counterexample showing that on `directedPath 4` with `m = 2`, `L = 1`, and `k = 0`, the
inactive vertex `i = 3` still has `(0 * 1)`-walk row sum `1 ≠ 0`, whereas the active-vertex cutoff
`N - (m - 1) * L` is obtained by intersecting the `k`-dependent cutoffs `N - k * L` across all
`k < m`. -/
theorem walkRowSum_directedPath_cutoff_counterexample :
    let i : Fin 4 := ⟨3, by decide⟩
    i ∉ activeVertices ((directedPath 4).adjMatrix ℝ) 2 1 ∧
      walkRowSum ((directedPath 4).adjMatrix ℝ) (0 * 1) i = 1 ∧
      walkRowSum ((directedPath 4).adjMatrix ℝ) (0 * 1) i ≠ 0 := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_activeVertices_directedPath_iff]
    decide
  · rw [walkRowSum_directedPath]
    simp [i]
  · rw [walkRowSum_directedPath]
    simp [i]

/-- Counterexample showing that on `directedPath 4` with signal `X = ![0, 1, 2, 3]`, `m = 2`,
`L = 1`, and `k = 1`, the last active vertex `i = 2` has shifted embedding-column entry
`embeddingCol ((directedPath 4).adjMatrix ℝ) X 1 1 i = 3 = X (i + k * L) ≠ X i`. -/
theorem embeddingCol_directedPath_last_entry_counterexample :
    let X : Fin 4 → ℝ := ![0, 1, 2, 3]
    let i : Fin 4 := ⟨2, by decide⟩
    i ∈ activeVertices ((directedPath 4).adjMatrix ℝ) 2 1 ∧
      embeddingCol ((directedPath 4).adjMatrix ℝ) X 1 1 i = 3 ∧
      embeddingCol ((directedPath 4).adjMatrix ℝ) X 1 1 i ≠ X i := by
  intro X i
  have hi : i ∈ activeVertices ((directedPath 4).adjMatrix ℝ) 2 1 := by
    rw [mem_activeVertices_directedPath_iff]
    decide
  have hcol : embeddingCol ((directedPath 4).adjMatrix ℝ) X 1 1 i = 3 := by
    rw [embeddingCol_directedPath_apply X 1 1 (by decide : i.val + 1 * 1 < 4)]
    simp [X, i]
  refine ⟨hi, hcol, ?_⟩
  rw [hcol]
  norm_num [X, i]

/-- Counterexample showing that on `directedPath 4` with signal `X = ![0, 1, 2, 3]`, `m = 2`,
`L = 1`, and `c = 2`, counting all vertices `i ∈ Fin 4` in the numerator while dividing by the
active-vertex cardinality `|Vstar| = 3` sums to `4 / 3 ≠ 1`, whereas restricting the numerator to
`Vstar` via `patternFreq rows Vstar` sums to `1`. -/
theorem directedPath_unrestricted_freq_sum_counterexample :
    let X : Fin 4 → ℝ := ![0, 1, 2, 3]
    let rows := matrixPatternRow ((directedPath 4).adjMatrix ℝ) X (signalNcdfMap X 2) 2 1
    let Vstar := activeVertices ((directedPath 4).adjMatrix ℝ) 2 1
    (∑ π : Fin 2 → Fin 2,
        ((Finset.univ.filter fun i : Fin 4 ↦ rows i = π).card : ℝ) / (Vstar.card : ℝ)) =
      4 / 3 ∧
    (∑ π : Fin 2 → Fin 2,
        ((Finset.univ.filter fun i : Fin 4 ↦ rows i = π).card : ℝ) / (Vstar.card : ℝ)) ≠ 1 ∧
    (∑ π : Fin 2 → Fin 2, patternFreq rows Vstar π) = 1 := by
  intro X rows Vstar
  have hVcard : Vstar.card = 3 := by
    dsimp only [Vstar]
    rw [card_activeVertices_directedPath]
  have huniv_sum :
      (∑ π : Fin 2 → Fin 2, (Finset.univ.filter fun i : Fin 4 ↦ rows i = π).card) = 4 := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 2 → Fin 2))) rows
    simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using h
  have hsum_unres :
      (∑ π : Fin 2 → Fin 2,
          ((Finset.univ.filter fun i : Fin 4 ↦ rows i = π).card : ℝ) / (Vstar.card : ℝ)) =
        4 / 3 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, huniv_sum, hVcard]
    norm_num
  have hsum_res : (∑ π : Fin 2 → Fin 2, patternFreq rows Vstar π) = 1 := by
    have hVsum :
        (∑ π : Fin 2 → Fin 2, (Vstar.filter fun i : Fin 4 ↦ rows i = π).card) = Vstar.card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := Vstar) (t := (Finset.univ : Finset (Fin 2 → Fin 2))) rows
      simpa only [Finset.mem_univ, Finset.filter_true] using h
    simp_rw [patternFreq_def]
    rw [← Finset.sum_div, ← Nat.cast_sum, hVsum, hVcard]
    norm_num
  refine ⟨hsum_unres, ?_, hsum_res⟩
  rw [hsum_unres]
  norm_num

end IndexingCounterexamples

end Papers.arxiv_2303_18079
