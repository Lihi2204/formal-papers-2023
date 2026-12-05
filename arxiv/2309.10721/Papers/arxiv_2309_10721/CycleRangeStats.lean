module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2309_10721.CycleRestrict

/-!
# Cycle-Range Statistics and Their Asymptotic Laws

Asymptotics of the minimum and maximum cycle ranges $r_n^{(k)}$ and $R_n^{(k)}$ among $k$-cycles
of a cycle-weighted random permutation $\sigma_n \in \mathfrak{S}_n$ ($k \ge 2$), proving
Proposition `\ref{prop:ranges}` and the exact limiting cumulative distribution functions
`\eqref{eq:range1}`--`\eqref{eq:range2}` of Galganov--Ilienko (2024), together with explicit
specializations to uniform and Ewens random permutations.

## Main declarations

- `cycleTupleRange`, `minCycleRangeStat`,
  `maxCycleRangeStat`: discrete cycle range and the minimum/maximum $k$-cycle
  range statistics $r_n^{(k)}$ and $R_n^{(k)}$ (defaulting to $n$ and $0$ when no $k$-cycle
  exists).
- `cycleCoordRange`, `minCycleRangeLimit`,
  `maxCycleRangeLimit`: continuous level-$k$ range functional and limiting
  minimum/maximum functionals $r^{(k)}$ and $R^{(k)}$ via `IntegerPointMeasure.infAtom` and
  `IntegerPointMeasure.supAtom`, with finite-$n$ bridge identities.
- `tendstoInDistribution_cycleRangeStat_pair`,
  `tendstoInDistribution_minCycleRangeStat_div`,
  `tendstoInDistribution_maxCycleRangeStat_div`: Proposition `\ref{prop:ranges}`
  (joint and marginal convergence in distribution).
- `volume_real_cycleLevelSet_range_le`,
  `cdf_minCycleRangeLimit_of_neg`,
  `cdf_minCycleRangeLimit_of_mem_Ico`,
  `cdf_minCycleRangeLimit_of_one_le`,
  `cdf_maxCycleRangeLimit_of_neg`,
  `cdf_maxCycleRangeLimit_of_mem_Ico`,
  `cdf_maxCycleRangeLimit_of_one_le`,
  `cyclePoissonLaw_real_minCycleRangeLimit_le`,
  `cyclePoissonLaw_real_maxCycleRangeLimit_le`: exact Lebesgue chamber-range
  volume and piecewise limiting CDFs `\eqref{eq:range1}`--`\eqref{eq:range2}`.
- `tendstoInDistribution_cycleRangeStat_pair_uniform`,
  `tendstoInDistribution_cycleRangeStat_pair_ewens`,
  `cdf_minCycleRangeLimit_uniform_of_mem_Ico`,
  `cdf_maxCycleRangeLimit_uniform_of_mem_Ico`,
  `cdf_minCycleRangeLimit_ewens_of_mem_Ico`,
  `cdf_maxCycleRangeLimit_ewens_of_mem_Ico`: specializations to uniform and
  Ewens random permutations.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Proposition `\ref{prop:ranges}` (joint and marginal distributional limits):
  `tendstoInDistribution_cycleRangeStat_pair`,
  `tendstoInDistribution_cycleRangeStat_pair_nat`,
  `tendstoInDistribution_minCycleRangeStat_div`,
  `tendstoInDistribution_minCycleRangeStat_div_nat`,
  `tendstoInDistribution_maxCycleRangeStat_div`,
  `tendstoInDistribution_maxCycleRangeStat_div_nat`.
- Eq. `\eqref{eq:range1}`:
  `cdf_minCycleRangeLimit_of_neg`,
  `cdf_minCycleRangeLimit_of_mem_Ico`,
  `cdf_minCycleRangeLimit_of_one_le`,
  `cyclePoissonLaw_real_minCycleRangeLimit_le`.
- Eq. `\eqref{eq:range2}`:
  `cdf_maxCycleRangeLimit_of_neg`,
  `cdf_maxCycleRangeLimit_of_mem_Ico`,
  `cdf_maxCycleRangeLimit_of_one_le`,
  `cyclePoissonLaw_real_maxCycleRangeLimit_le`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Nat NNReal Topology
open TauCeti.Probability

namespace Papers.arxiv_2309_10721

open scoped CycleDiscrete

section DiscreteCycleRanges

/-- Range of a $k$-tuple `tup : Fin k → Fin n` (`0 < k`), defined as the difference between its
maximum and minimum coordinates. -/
def cycleTupleRange {n k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val) -
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val)

/-- Definitional unfolding of `cycleTupleRange`. -/
theorem cycleTupleRange_def {n k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n) :
    cycleTupleRange hk tup =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val) := rfl

private lemma finset_sup'_comp_mono {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α) {g : α → β} (hg : Monotone g) :
    s.sup' hs (fun a ↦ g (f a)) = g (s.sup' hs f) := by
  refine le_antisymm (Finset.sup'_le hs _ fun a ha ↦ hg (Finset.le_sup' f ha)) ?_
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [ha_eq]
  exact Finset.le_sup' (fun b ↦ g (f b)) ha

private lemma finset_inf'_comp_mono {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α) {g : α → β} (hg : Monotone g) :
    s.inf' hs (fun a ↦ g (f a)) = g (s.inf' hs f) := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun a ha ↦ hg (Finset.inf'_le f ha))
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hs f
  rw [ha_eq]
  exact Finset.inf'_le (fun b ↦ g (f b)) ha

/-- `cycleTupleRange hk tup` agrees with the 1-based difference between maximum and minimum
coordinates in `{1, ..., n}`. -/
theorem cycleTupleRange_eq_oneBased {n k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n) :
    cycleTupleRange hk tup =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val + 1) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val + 1) := by
  rw [cycleTupleRange_def,
    finset_sup'_comp_mono (f := fun a ↦ (tup a).val) _ (g := (· + 1))
      (fun _ _ h ↦ Nat.add_le_add_right h 1),
    finset_inf'_comp_mono (f := fun a ↦ (tup a).val) _ (g := (· + 1))
      (fun _ _ h ↦ Nat.add_le_add_right h 1),
    Nat.succ_sub_succ]

/-- For `0 < k`, every tuple range in `Fin k → Fin n` is strictly less than `n`. -/
theorem cycleTupleRange_lt {n k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n) :
    cycleTupleRange hk tup < n := by
  rw [cycleTupleRange_def]
  have hsup :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val) < n := by
    rw [Finset.sup'_lt_iff]
    intro a _
    exact (tup a).isLt
  omega

/-- Every tuple range in `Fin k → Fin n` is at most `n`. -/
theorem cycleTupleRange_le {n k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n) :
    cycleTupleRange hk tup ≤ n :=
  (cycleTupleRange_lt hk tup).le

/-- Minimum range $r_n^{(k)}(\sigma)$ among all $k$-cycles of
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n)$, returning `n` when $\sigma$ has no $k$-cycles
(or when $k = 0$). -/
def minCycleRangeStat (n k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if hk : 0 < k then
    if hne : (canonCycleTuples σ hk).Nonempty then
      (canonCycleTuples σ hk).inf' hne (cycleTupleRange hk)
    else n
  else n

/-- Definitional unfolding of `minCycleRangeStat`. -/
theorem minCycleRangeStat_def (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    minCycleRangeStat n k σ =
      if hk : 0 < k then
        if hne : (canonCycleTuples σ hk).Nonempty then
          (canonCycleTuples σ hk).inf' hne (cycleTupleRange hk)
        else n
      else n := rfl

/-- On `Fin 0`, `minCycleRangeStat` vanishes. -/
@[simp]
theorem minCycleRangeStat_zero_left (k : ℕ) (σ : Equiv.Perm (Fin 0)) :
    minCycleRangeStat 0 k σ = 0 := by
  rw [minCycleRangeStat_def]
  split_ifs with hk hne
  · obtain ⟨tup, _⟩ := hne
    exact Fin.elim0 (tup ⟨0, hk⟩)
  · rfl
  · rfl

/-- When `cycleCount σ k = 0`, `minCycleRangeStat n k σ = n`. -/
theorem minCycleRangeStat_of_cycleCount_eq_zero {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : cycleCount σ k = 0) : minCycleRangeStat n k σ = n := by
  rw [minCycleRangeStat_def]
  split_ifs with hk hne
  · have hcard := card_canonCycleTuples σ hk
    rw [h, Finset.card_eq_zero] at hcard
    exact absurd hne (by simp [hcard])
  · rfl
  · rfl

/-- When `canonCycleTuples σ hk` is nonempty, `minCycleRangeStat` equals its `Finset.inf'`. -/
theorem minCycleRangeStat_eq_inf' {n k : ℕ} (hk : 0 < k) {σ : Equiv.Perm (Fin n)}
    (hne : (canonCycleTuples σ hk).Nonempty) :
    minCycleRangeStat n k σ = (canonCycleTuples σ hk).inf' hne (cycleTupleRange hk) := by
  rw [minCycleRangeStat_def, dite_eq_left hk, dite_eq_left hne]

/-- When `0 < cycleCount σ k`, `minCycleRangeStat` equals the `Finset.inf'` of `cycleTupleRange`
over canonical $k$-cycle tuples. -/
theorem minCycleRangeStat_of_cycleCount_pos {n k : ℕ} (hk : 0 < k) {σ : Equiv.Perm (Fin n)}
    (h : 0 < cycleCount σ k) :
    minCycleRangeStat n k σ =
      (canonCycleTuples σ hk).inf'
        (Finset.card_pos.mp (by rw [card_canonCycleTuples σ hk]; exact h))
        (cycleTupleRange hk) :=
  minCycleRangeStat_eq_inf' hk _

/-- Upper bound `minCycleRangeStat n k σ ≤ n`. -/
theorem minCycleRangeStat_le (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    minCycleRangeStat n k σ ≤ n := by
  rw [minCycleRangeStat_def]
  split_ifs with hk hne
  · obtain ⟨tup, htup⟩ := hne
    exact (Finset.inf'_le (cycleTupleRange hk) htup).trans (cycleTupleRange_le hk tup)
  · exact le_rfl
  · exact le_rfl

/-- Maximum range $R_n^{(k)}(\sigma)$ among all $k$-cycles of
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n)$, returning `0` when $\sigma$ has no $k$-cycles
(or when $k = 0$). -/
def maxCycleRangeStat (n k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if hk : 0 < k then
    if hne : (canonCycleTuples σ hk).Nonempty then
      (canonCycleTuples σ hk).sup' hne (cycleTupleRange hk)
    else 0
  else 0

/-- Definitional unfolding of `maxCycleRangeStat`. -/
theorem maxCycleRangeStat_def (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    maxCycleRangeStat n k σ =
      if hk : 0 < k then
        if hne : (canonCycleTuples σ hk).Nonempty then
          (canonCycleTuples σ hk).sup' hne (cycleTupleRange hk)
        else 0
      else 0 := rfl

/-- On `Fin 0`, `maxCycleRangeStat` vanishes. -/
@[simp]
theorem maxCycleRangeStat_zero_left (k : ℕ) (σ : Equiv.Perm (Fin 0)) :
    maxCycleRangeStat 0 k σ = 0 := by
  rw [maxCycleRangeStat_def]
  split_ifs with hk hne
  · obtain ⟨tup, _⟩ := hne
    exact Fin.elim0 (tup ⟨0, hk⟩)
  · rfl
  · rfl

/-- When `cycleCount σ k = 0`, `maxCycleRangeStat n k σ = 0`. -/
theorem maxCycleRangeStat_of_cycleCount_eq_zero {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : cycleCount σ k = 0) : maxCycleRangeStat n k σ = 0 := by
  rw [maxCycleRangeStat_def]
  split_ifs with hk hne
  · have hcard := card_canonCycleTuples σ hk
    rw [h, Finset.card_eq_zero] at hcard
    exact absurd hne (by simp [hcard])
  · rfl
  · rfl

/-- When `canonCycleTuples σ hk` is nonempty, `maxCycleRangeStat` equals its `Finset.sup'`. -/
theorem maxCycleRangeStat_eq_sup' {n k : ℕ} (hk : 0 < k) {σ : Equiv.Perm (Fin n)}
    (hne : (canonCycleTuples σ hk).Nonempty) :
    maxCycleRangeStat n k σ = (canonCycleTuples σ hk).sup' hne (cycleTupleRange hk) := by
  rw [maxCycleRangeStat_def, dite_eq_left hk, dite_eq_left hne]

/-- When `0 < cycleCount σ k`, `maxCycleRangeStat` equals the `Finset.sup'` of `cycleTupleRange`
over canonical $k$-cycle tuples. -/
theorem maxCycleRangeStat_of_cycleCount_pos {n k : ℕ} (hk : 0 < k) {σ : Equiv.Perm (Fin n)}
    (h : 0 < cycleCount σ k) :
    maxCycleRangeStat n k σ =
      (canonCycleTuples σ hk).sup'
        (Finset.card_pos.mp (by rw [card_canonCycleTuples σ hk]; exact h))
        (cycleTupleRange hk) :=
  maxCycleRangeStat_eq_sup' hk _

/-- Upper bound `maxCycleRangeStat n k σ ≤ n`. -/
theorem maxCycleRangeStat_le (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    maxCycleRangeStat n k σ ≤ n := by
  rw [maxCycleRangeStat_def]
  split_ifs with hk hne
  · exact Finset.sup'_le hne _ fun tup _ ↦ cycleTupleRange_le hk tup
  · exact Nat.zero_le n
  · exact Nat.zero_le n

/-- Whenever `0 < cycleCount σ k`, `minCycleRangeStat n k σ ≤ maxCycleRangeStat n k σ`. -/
theorem minCycleRangeStat_le_maxCycleRangeStat {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 0 < cycleCount σ k) : minCycleRangeStat n k σ ≤ maxCycleRangeStat n k σ := by
  have hk : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp at h
  have hne : (canonCycleTuples σ hk).Nonempty :=
    Finset.card_pos.mp (by rw [card_canonCycleTuples σ hk]; exact h)
  rw [minCycleRangeStat_eq_inf' hk hne, maxCycleRangeStat_eq_sup' hk hne]
  obtain ⟨tup, htup⟩ := hne
  exact (Finset.inf'_le (cycleTupleRange hk) htup).trans (Finset.le_sup' (cycleTupleRange hk) htup)

end DiscreteCycleRanges

section ContinuousCycleRanges

/-- Continuous range function $f_k(\boldsymbol{x}) = \max_j x_j - \min_j x_j$ on `CycleLevel k`
(returning `0` when `k = 0`). -/
def cycleCoordRange (k : ℕ) (u : CycleLevel k) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a)
  else 0

/-- Definitional unfolding of `cycleCoordRange`. -/
theorem cycleCoordRange_def (k : ℕ) (u : CycleLevel k) :
    cycleCoordRange k u =
      if hk : 0 < k then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a) -
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a)
      else 0 := rfl

/-- On `CycleLevel 0`, `cycleCoordRange` vanishes. -/
@[simp]
theorem cycleCoordRange_zero (u : CycleLevel 0) : cycleCoordRange 0 u = 0 := by
  simp [cycleCoordRange_def]

/-- Since elements of `CycleLevel k` have minimum coordinate at index `0`, `cycleCoordRange k u`
equals `sup'_a (u.1 a) - u.1 ⟨0, hk⟩`. -/
theorem cycleCoordRange_eq_sup'_sub_zero {k : ℕ} (hk : 0 < k) (u : CycleLevel k) :
    cycleCoordRange k u =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a) -
        u.1 ⟨0, hk⟩ := by
  rw [cycleCoordRange_def, dite_eq_left hk]
  congr 1
  refine le_antisymm (Finset.inf'_le (fun a ↦ u.1 a) (Finset.mem_univ ⟨0, hk⟩)) ?_
  refine Finset.le_inf' _ _ fun a _ ↦ ?_
  exact ((mem_cycleLevelSet_iff hk u.1).mp u.2).2 a

/-- `cycleCoordRange k` is continuous on `CycleLevel k`. -/
@[fun_prop]
theorem continuous_cycleCoordRange (k : ℕ) : Continuous (cycleCoordRange k) := by
  by_cases hk : 0 < k
  · have heq : cycleCoordRange k = fun u : CycleLevel k ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a) -
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a) :=
      funext fun u ↦ by rw [cycleCoordRange_def, dite_eq_left hk]
    rw [heq]
    have hcoord (a : Fin k) : Continuous fun u : CycleLevel k ↦ u.1 a :=
      (PiLp.continuous_apply 2 _ a).comp continuous_subtype_val
    exact (Continuous.finset_sup'_apply (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun a _ ↦ hcoord a).sub
      (Continuous.finset_inf'_apply (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun a _ ↦ hcoord a)
  · have hk0 : k = 0 := by omega
    subst hk0
    have heq : cycleCoordRange 0 = fun _ : CycleLevel 0 ↦ (0 : ℝ) :=
      funext fun u ↦ cycleCoordRange_zero u
    rw [heq]
    exact continuous_const

/-- `cycleCoordRange k u` is nonnegative for all `u : CycleLevel k`. -/
theorem cycleCoordRange_nonneg (k : ℕ) (u : CycleLevel k) : 0 ≤ cycleCoordRange k u := by
  by_cases hk : 0 < k
  · rw [cycleCoordRange_eq_sup'_sub_zero hk]
    exact sub_nonneg.mpr (Finset.le_sup' (fun a ↦ u.1 a) (Finset.mem_univ ⟨0, hk⟩))
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- `cycleCoordRange k u` is at most `1` for all `u : CycleLevel k`. -/
theorem cycleCoordRange_le_one (k : ℕ) (u : CycleLevel k) : cycleCoordRange k u ≤ 1 := by
  by_cases hk : 0 < k
  · rw [cycleCoordRange_eq_sup'_sub_zero hk]
    have hmem := ((mem_cycleLevelSet_iff hk u.1).mp u.2).1
    have hsup :
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ u.1 a) ≤ 1 :=
      Finset.sup'_le _ _ fun a _ ↦ (hmem a).2
    have hmin : 0 ≤ u.1 ⟨0, hk⟩ := (hmem ⟨0, hk⟩).1
    linarith
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- Evaluating `cycleCoordRange k` at `normCyclePoint n hn hk tup hmin` recovers
`cycleTupleRange hk tup / n`. -/
theorem cycleCoordRange_normCyclePoint {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (tup : Fin k → Fin n)
    (hmin : ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a) :
    cycleCoordRange k (normCyclePoint n hn hk tup hmin) =
      (cycleTupleRange hk tup : ℝ) / (n : ℝ) := by
  rw [cycleCoordRange_def, dite_eq_left hk]
  let fscale : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) / (n : ℝ)
  have hmono : Monotone fscale := fun a b hab ↦ by
    dsimp only [fscale]
    gcongr
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun a ↦ (normCyclePoint n hn hk tup hmin : EuclideanSpace ℝ (Fin k)) a) =
      fscale (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun a ↦ (tup a).val)) := by
    simp_rw [normCyclePoint_apply]
    exact finset_sup'_comp_mono (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun a ↦ (tup a).val) hmono
  have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun a ↦ (normCyclePoint n hn hk tup hmin : EuclideanSpace ℝ (Fin k)) a) =
      fscale (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun a ↦ (tup a).val)) := by
    simp_rw [normCyclePoint_apply]
    exact finset_inf'_comp_mono (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun a ↦ (tup a).val) hmono
  rw [hsup, hinf, cycleTupleRange_def]
  have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun a ↦ (tup a).val) :=
    (Finset.inf'_le (fun a ↦ (tup a).val) (Finset.mem_univ ⟨0, hk⟩)).trans
      (Finset.le_sup' (fun a ↦ (tup a).val) (Finset.mem_univ ⟨0, hk⟩))
  dsimp only [fscale]
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Limiting minimum $k$-cycle range functional $r^{(k)}(\mu)$ on
`LocallyFiniteMeasure CycleSpace`, defaulting to `1` when the restricted level-$k$ integer point
measure has total mass zero. -/
def minCycleRangeLimit (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) : ℝ :=
  (toIntegerPointMeasure (restrictCycleLevel k hk μ)).infAtom (cycleCoordRange k) 1

/-- Definitional unfolding of `minCycleRangeLimit`. -/
theorem minCycleRangeLimit_def (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    minCycleRangeLimit k hk μ =
      (toIntegerPointMeasure (restrictCycleLevel k hk μ)).infAtom (cycleCoordRange k) 1 := rfl

/-- Limiting maximum $k$-cycle range functional $R^{(k)}(\mu)$ on
`LocallyFiniteMeasure CycleSpace`, defaulting to `0` when the restricted level-$k$ integer point
measure has total mass zero. -/
def maxCycleRangeLimit (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) : ℝ :=
  (toIntegerPointMeasure (restrictCycleLevel k hk μ)).supAtom (cycleCoordRange k) 0

/-- Definitional unfolding of `maxCycleRangeLimit`. -/
theorem maxCycleRangeLimit_def (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    maxCycleRangeLimit k hk μ =
      (toIntegerPointMeasure (restrictCycleLevel k hk μ)).supAtom (cycleCoordRange k) 0 := rfl

/-- `minCycleRangeLimit k hk` is Borel measurable on `LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop]
theorem measurable_minCycleRangeLimit (k : ℕ) (hk : 0 < k) :
    Measurable (minCycleRangeLimit k hk) :=
  ((IntegerPointMeasure.continuous_inf_atom
    (continuous_cycleCoordRange k) 1).measurable.comp
      measurable_toIntegerPointMeasure).comp
    (measurable_restrictCycleLevel k hk)

/-- `maxCycleRangeLimit k hk` is Borel measurable on `LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop]
theorem measurable_maxCycleRangeLimit (k : ℕ) (hk : 0 < k) :
    Measurable (maxCycleRangeLimit k hk) :=
  ((IntegerPointMeasure.continuous_sup_atom
    (continuous_cycleCoordRange k) 0).measurable.comp
      measurable_toIntegerPointMeasure).comp
    (measurable_restrictCycleLevel k hk)

/-- Nonnegativity `0 ≤ minCycleRangeLimit k hk μ`. -/
theorem minCycleRangeLimit_nonneg (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    0 ≤ minCycleRangeLimit k hk μ := by
  rw [minCycleRangeLimit_def]
  set ν := toIntegerPointMeasure (restrictCycleLevel k hk μ)
  rcases Nat.eq_zero_or_pos ν.totalMass with h0 | hpos
  · rw [ν.infAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 1 h0]
    exact zero_le_one
  · rw [ν.infAtom_eq_sInf (cycleCoordRange k) 1 hpos]
    have hlen : 0 < (ν.atomsList (cycleCoordRange k)).length := by
      rwa [ν.length_atomsList]
    obtain ⟨u₀, hu₀, -⟩ := (ν.mem_atomsList_iff (cycleCoordRange k) _).mp (List.getElem_mem hlen)
    refine le_csInf ⟨cycleCoordRange k u₀, u₀, hu₀, rfl⟩ ?_
    rintro r ⟨u, -, rfl⟩
    exact cycleCoordRange_nonneg k u

/-- Upper bound `minCycleRangeLimit k hk μ ≤ 1`. -/
theorem minCycleRangeLimit_le_one (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    minCycleRangeLimit k hk μ ≤ 1 := by
  rw [minCycleRangeLimit_def]
  set ν := toIntegerPointMeasure (restrictCycleLevel k hk μ)
  rcases Nat.eq_zero_or_pos ν.totalMass with h0 | hpos
  · rw [ν.infAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 1 h0]
  · rw [ν.infAtom_eq_sInf (cycleCoordRange k) 1 hpos]
    have hlen : 0 < (ν.atomsList (cycleCoordRange k)).length := by
      rwa [ν.length_atomsList]
    obtain ⟨u₀, hu₀, -⟩ := (ν.mem_atomsList_iff (cycleCoordRange k) _).mp (List.getElem_mem hlen)
    exact (csInf_le (ν.finite_positiveSingletons.image (cycleCoordRange k)).bddBelow
      ⟨u₀, hu₀, rfl⟩).trans (cycleCoordRange_le_one k u₀)

/-- Nonnegativity `0 ≤ maxCycleRangeLimit k hk μ`. -/
theorem maxCycleRangeLimit_nonneg (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    0 ≤ maxCycleRangeLimit k hk μ := by
  rw [maxCycleRangeLimit_def]
  set ν := toIntegerPointMeasure (restrictCycleLevel k hk μ)
  rcases Nat.eq_zero_or_pos ν.totalMass with h0 | hpos
  · rw [ν.supAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 0 h0]
  · rw [ν.supAtom_eq_sSup (cycleCoordRange k) 0 hpos]
    have hlen : 0 < (ν.atomsList (cycleCoordRange k)).length := by
      rwa [ν.length_atomsList]
    obtain ⟨u₀, hu₀, -⟩ := (ν.mem_atomsList_iff (cycleCoordRange k) _).mp (List.getElem_mem hlen)
    exact (cycleCoordRange_nonneg k u₀).trans
      (le_csSup (ν.finite_positiveSingletons.image (cycleCoordRange k)).bddAbove ⟨u₀, hu₀, rfl⟩)

/-- Upper bound `maxCycleRangeLimit k hk μ ≤ 1`. -/
theorem maxCycleRangeLimit_le_one (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    maxCycleRangeLimit k hk μ ≤ 1 := by
  rw [maxCycleRangeLimit_def]
  set ν := toIntegerPointMeasure (restrictCycleLevel k hk μ)
  rcases Nat.eq_zero_or_pos ν.totalMass with h0 | hpos
  · rw [ν.supAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 0 h0]
    exact zero_le_one
  · rw [ν.supAtom_eq_sSup (cycleCoordRange k) 0 hpos]
    have hlen : 0 < (ν.atomsList (cycleCoordRange k)).length := by
      rwa [ν.length_atomsList]
    obtain ⟨u₀, hu₀, -⟩ := (ν.mem_atomsList_iff (cycleCoordRange k) _).mp (List.getElem_mem hlen)
    refine csSup_le ⟨cycleCoordRange k u₀, u₀, hu₀, rfl⟩ ?_
    rintro r ⟨u, -, rfl⟩
    exact cycleCoordRange_le_one k u

private lemma image_positiveSingletons_cycleLevelIntPointMeasure {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    cycleCoordRange k ''
        ((cycleLevelIntPointMeasure n k hk σ).1 : Measure (CycleLevel k)).positiveSingletons =
      (fun tup : Fin k → Fin n ↦ (cycleTupleRange hk tup : ℝ) / (n : ℝ)) ''
        (canonCycleTuples σ hk : Set (Fin k → Fin n)) := by
  let μ := cycleLevelIntPointMeasure n k hk σ
  ext r
  simp only [Set.mem_image]
  rw [← μ.mem_atomsList_iff (cycleCoordRange k) r,
    atomsList_cycleLevelIntPointMeasure hn hk σ (cycleCoordRange k), Multiset.mem_sort,
    Multiset.mem_map]
  constructor
  · rintro ⟨⟨tup, htup⟩, _, hr⟩
    refine ⟨tup, htup, ?_⟩
    rwa [← cycleCoordRange_normCyclePoint hn hk tup ((mem_canonCycleTuples_iff σ hk tup).mp htup).2]
  · rintro ⟨tup, htup, hr⟩
    refine ⟨⟨tup, htup⟩, Finset.mem_val.mpr (Finset.mem_attach _ _), ?_⟩
    rwa [cycleCoordRange_normCyclePoint hn hk tup ((mem_canonCycleTuples_iff σ hk tup).mp htup).2]

/-- Bridge identity connecting `(minCycleRangeStat n k σ : ℝ) / n` with `infAtom` of
`cycleLevelIntPointMeasure n k hk σ` for `0 < n` and `0 < k`. -/
theorem minCycleRangeStat_div_eq_infAtom {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) :
    (minCycleRangeStat n k σ : ℝ) / (n : ℝ) =
      (cycleLevelIntPointMeasure n k hk σ).infAtom (cycleCoordRange k) 1 := by
  let μ := cycleLevelIntPointMeasure n k hk σ
  rcases Nat.eq_zero_or_pos (cycleCount σ k) with hc0 | hc_pos
  · rw [minCycleRangeStat_of_cycleCount_eq_zero hc0,
      div_self (Nat.cast_ne_zero.mpr hn.ne')]
    have hmass : μ.totalMass = 0 := by
      dsimp only [μ]
      rw [totalMass_cycleLevelIntPointMeasure, hc0]
    exact (μ.infAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 1 hmass).symm
  · have hmass : 0 < μ.totalMass := by
      dsimp only [μ]
      rwa [totalMass_cycleLevelIntPointMeasure]
    have hne : (canonCycleTuples σ hk).Nonempty :=
      Finset.card_pos.mp (by rw [card_canonCycleTuples σ hk]; exact hc_pos)
    rw [minCycleRangeStat_eq_inf' hk hne, μ.infAtom_eq_sInf (cycleCoordRange k) 1 hmass,
      image_positiveSingletons_cycleLevelIntPointMeasure hn hk σ]
    let g : (Fin k → Fin n) → ℝ := fun tup ↦ (cycleTupleRange hk tup : ℝ) / (n : ℝ)
    refine le_antisymm ?_ ?_
    · obtain ⟨tup₀, htup₀⟩ := hne
      refine le_csInf ⟨g tup₀, tup₀, htup₀, rfl⟩ ?_
      rintro r ⟨tup, htup, rfl⟩
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.inf'_le (cycleTupleRange hk) htup)) (Nat.cast_nonneg n)
    · obtain ⟨tup₀, htup₀, hmin⟩ := Finset.exists_mem_eq_inf' hne (cycleTupleRange hk)
      rw [hmin]
      exact csInf_le ((canonCycleTuples σ hk).finite_toSet.image g).bddBelow ⟨tup₀, htup₀, rfl⟩

/-- Bridge identity connecting `(maxCycleRangeStat n k σ : ℝ) / n` with `supAtom` of
`cycleLevelIntPointMeasure n k hk σ` for `0 < n` and `0 < k`. -/
theorem maxCycleRangeStat_div_eq_supAtom {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) :
    (maxCycleRangeStat n k σ : ℝ) / (n : ℝ) =
      (cycleLevelIntPointMeasure n k hk σ).supAtom (cycleCoordRange k) 0 := by
  let μ := cycleLevelIntPointMeasure n k hk σ
  rcases Nat.eq_zero_or_pos (cycleCount σ k) with hc0 | hc_pos
  · rw [maxCycleRangeStat_of_cycleCount_eq_zero hc0, Nat.cast_zero, zero_div]
    have hmass : μ.totalMass = 0 := by
      dsimp only [μ]
      rw [totalMass_cycleLevelIntPointMeasure, hc0]
    exact (μ.supAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 0 hmass).symm
  · have hmass : 0 < μ.totalMass := by
      dsimp only [μ]
      rwa [totalMass_cycleLevelIntPointMeasure]
    have hne : (canonCycleTuples σ hk).Nonempty :=
      Finset.card_pos.mp (by rw [card_canonCycleTuples σ hk]; exact hc_pos)
    rw [maxCycleRangeStat_eq_sup' hk hne, μ.supAtom_eq_sSup (cycleCoordRange k) 0 hmass,
      image_positiveSingletons_cycleLevelIntPointMeasure hn hk σ]
    let g : (Fin k → Fin n) → ℝ := fun tup ↦ (cycleTupleRange hk tup : ℝ) / (n : ℝ)
    refine le_antisymm ?_ ?_
    · obtain ⟨tup₀, htup₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (cycleTupleRange hk)
      rw [hmax]
      exact le_csSup ((canonCycleTuples σ hk).finite_toSet.image g).bddAbove ⟨tup₀, htup₀, rfl⟩
    · obtain ⟨tup₀, htup₀⟩ := hne
      refine csSup_le ⟨g tup₀, tup₀, htup₀, rfl⟩ ?_
      rintro r ⟨tup, htup, rfl⟩
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.le_sup' (cycleTupleRange hk) htup)) (Nat.cast_nonneg n)

end ContinuousCycleRanges

section RangeConvergence

/-- Joint distributional convergence: for `k ≥ 2` and stable cycle weights `θ`,
`(r_n^{(k)} / n, R_n^{(k)} / n)` converges in distribution to `(r^{(k)}, R^{(k)})` along
`Filter.comap Subtype.val atTop`. -/
theorem tendstoInDistribution_cycleRangeStat_pair {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        ((minCycleRangeStat n.1 k σ : ℝ) / (n.1 : ℝ),
          (maxCycleRangeStat n.1 k σ : ℝ) / (n.1 : ℝ)))
      (Filter.comap Subtype.val atTop)
      (fun μ ↦ (minCycleRangeLimit k (by omega) μ, maxCycleRangeLimit k (by omega) μ))
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hk0 : 0 < k := by omega
  let Φ : IntegerPointMeasure (CycleLevel k) → ℝ × ℝ := fun ν ↦
    (ν.infAtom (cycleCoordRange k) 1, ν.supAtom (cycleCoordRange k) 0)
  have hΦ_cont : Continuous Φ :=
    (IntegerPointMeasure.continuous_inf_atom
      (continuous_cycleCoordRange k) 1).prodMk
      (IntegerPointMeasure.continuous_sup_atom (continuous_cycleCoordRange k) 0)
  have hcomp :=
    (tendstoInDistribution_cycleLevelPointMeasure_integer hθ hk0).continuous_comp hΦ_cont
  have hev : ∀ᶠ (n : {m : ℕ // 0 < cycleWeightNorm θ m}) in
      Filter.comap Subtype.val atTop, 0 < n.1 :=
    Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.mem_atTop 1, fun _ hn ↦ hn⟩
  refine hcomp.congr' (fun _ ↦ Measurable.of_discrete.aemeasurable) ?_ EventuallyEq.rfl
  filter_upwards [hev] with n hn
  refine ae_of_all _ fun σ ↦ ?_
  dsimp only [Function.comp_apply, Φ]
  rw [minCycleRangeStat_div_eq_infAtom hn hk0 σ, maxCycleRangeStat_div_eq_supAtom hn hk0 σ]

/-- Direct $\mathbb{N}$-indexed joint distributional convergence when every normalization
`cycleWeightNorm θ n` is strictly positive (`k ≥ 2`). -/
theorem tendstoInDistribution_cycleRangeStat_pair_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minCycleRangeStat n k σ : ℝ) / (n : ℝ), (maxCycleRangeStat n k σ : ℝ) / (n : ℝ)))
      atTop
      (fun μ ↦ (minCycleRangeLimit k (by omega) μ, maxCycleRangeLimit k (by omega) μ))
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair hθ hk).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

/-- Minimum cycle range limit: for `k ≥ 2` and stable cycle weights `θ`,
$r_n^{(k)} / n \xrightarrow{d} r^{(k)}$ along positive normalizations. -/
theorem tendstoInDistribution_minCycleRangeStat_div {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        (minCycleRangeStat n.1 k σ : ℝ) / (n.1 : ℝ))
      (Filter.comap Subtype.val atTop)
      (minCycleRangeLimit k (by omega))
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair hθ hk).continuous_comp continuous_fst

/-- Direct $\mathbb{N}$-indexed minimum cycle range limit when every normalization
`cycleWeightNorm θ n` is strictly positive (`k ≥ 2`). -/
theorem tendstoInDistribution_minCycleRangeStat_div_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦ (minCycleRangeStat n k σ : ℝ) / (n : ℝ))
      atTop
      (minCycleRangeLimit k (by omega))
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_minCycleRangeStat_div hθ hk).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

/-- Maximum cycle range limit: for `k ≥ 2` and stable cycle weights `θ`,
$R_n^{(k)} / n \xrightarrow{d} R^{(k)}$ along positive normalizations. -/
theorem tendstoInDistribution_maxCycleRangeStat_div {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        (maxCycleRangeStat n.1 k σ : ℝ) / (n.1 : ℝ))
      (Filter.comap Subtype.val atTop)
      (maxCycleRangeLimit k (by omega))
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair hθ hk).continuous_comp continuous_snd

/-- Direct $\mathbb{N}$-indexed maximum cycle range limit when every normalization
`cycleWeightNorm θ n` is strictly positive (`k ≥ 2`). -/
theorem tendstoInDistribution_maxCycleRangeStat_div_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦ (maxCycleRangeStat n k σ : ℝ) / (n : ℝ))
      atTop
      (maxCycleRangeLimit k (by omega))
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_maxCycleRangeStat_div hθ hk).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

end RangeConvergence

section RangeVolumeAndCdfs

private lemma intervalIntegral_min_add_sub (m : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (min (t + c) 1 - t) ^ m =
      ((m.succ : ℝ) * c ^ m - ((m.succ : ℝ) - 1) * c ^ m.succ) / (m.succ : ℝ) := by
  let sliceFn : ℝ → ℝ := fun t ↦ (min (t + c) 1 - t) ^ m
  have hφ_cont : Continuous sliceFn := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hφ_cont.intervalIntegrable (μ := volume) 0 (1 - c))
    (hφ_cont.intervalIntegrable (μ := volume) (1 - c) 1)
  have hleft : ∫ t in (0 : ℝ)..(1 - c), sliceFn t = (1 - c) * c ^ m := by
    have hcongr : ∫ t in (0 : ℝ)..(1 - c), sliceFn t = ∫ _t in (0 : ℝ)..(1 - c), c ^ m := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hc.2])] at ht
      have hmin : min (t + c) 1 = t + c := min_eq_left (by linarith [ht.2])
      simp [sliceFn, hmin]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hright : ∫ t in (1 - c)..1, sliceFn t = c ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    have hcongr : ∫ t in (1 - c)..1, sliceFn t = ∫ t in (1 - c)..1, (1 - t) ^ m := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hc.1])] at ht
      have hmin : min (t + c) 1 = 1 := min_eq_right (by linarith [ht.1])
      simp [sliceFn, hmin]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ m) 1,
      sub_self, show (1 : ℝ) - (1 - c) = c by ring, integral_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero]
    push_cast
    rfl
  change ∫ t in (0 : ℝ)..1, sliceFn t = _
  rw [← hsplit, hleft, hright, Nat.succ_eq_add_one]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hm1]
  rw [pow_succ]
  ring

/-- Exact Lebesgue volume of the range sublevel chamber $\{\boldsymbol{x} \in \mathbb{X}_k :
\max_j x_j - \min_j x_j \le c\}$ for `2 ≤ k` and `c ∈ [0, 1]`. -/
theorem volume_real_cycleLevelSet_range_le {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))).real
        {x ∈ cycleLevelSet k |
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun a ↦ x a) -
            Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun a ↦ x a) ≤ c} =
      ((k : ℝ) * c ^ (k - 1) - ((k : ℝ) - 1) * c ^ k) / (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one]
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x ∈ cycleLevelSet (m + 1) |
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos m⟩⟩) (fun a ↦ x a) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos m⟩⟩) (fun a ↦ x a) ≤ c}
  change (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real S = _
  let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.trans e₂
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  let T : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Fin m, p.2 j ∈ Set.Icc p.1 (min (p.1 + c) 1)}
  have hT_closed : IsClosed T := by
    have heq : T = (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) ∩
        ⋂ j : Fin m, ({p : ℝ × (Fin m → ℝ) | p.1 ≤ p.2 j} ∩
          {p : ℝ × (Fin m → ℝ) | p.2 j ≤ min (p.1 + c) 1}) := by
      ext p
      simp [T, Set.mem_Icc]
    rw [heq]
    refine (isClosed_Icc.preimage continuous_fst).inter (isClosed_iInter fun j ↦ ?_)
    have hj : Continuous fun p : ℝ × (Fin m → ℝ) ↦ p.2 j :=
      (continuous_apply j).comp continuous_snd
    exact (isClosed_le continuous_fst hj).inter
      (isClosed_le hj ((continuous_fst.add continuous_const).min continuous_const))
  have hT_meas : MeasurableSet T := hT_closed.measurableSet
  have hpre : e ⁻¹' T = S := by
    ext x
    have he_fst : (e x).1 = x 0 := rfl
    have he_snd (j : Fin m) : (e x).2 j = x j.succ := rfl
    simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq, mem_cycleLevelSet_iff (Nat.succ_pos m),
      he_fst, he_snd]
    have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [h0]
    constructor
    · rintro ⟨hx0, hxj⟩
      have hmin_all : ∀ i : Fin (m + 1), x 0 ≤ x i := Fin.forall_fin_succ.mpr
        ⟨le_rfl, fun j ↦ (hxj j).1⟩
      have hcube : ∀ i : Fin (m + 1), x i ∈ Set.Icc (0 : ℝ) 1 := Fin.forall_fin_succ.mpr
        ⟨hx0, fun j ↦ ⟨hx0.1.trans (hxj j).1, (hxj j).2.trans (min_le_right _ _)⟩⟩
      have hinf :
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun a ↦ x a) = x 0 :=
        le_antisymm (Finset.inf'_le (fun a ↦ x a) (Finset.mem_univ 0))
          (Finset.le_inf' _ _ fun a _ ↦ hmin_all a)
      have hsup :
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun a ↦ x a) ≤ x 0 + c := by
        refine Finset.sup'_le _ _ fun i _ ↦ Fin.cases ?_ (fun j ↦ ?_) i
        · linarith [hc.1]
        · exact (hxj j).2.trans (min_le_left _ _)
      refine ⟨⟨hcube, hmin_all⟩, ?_⟩
      rw [hinf]
      linarith
    · rintro ⟨⟨hcube, hmin_all⟩, hrange⟩
      have hinf :
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun a ↦ x a) = x 0 :=
        le_antisymm (Finset.inf'_le (fun a ↦ x a) (Finset.mem_univ 0))
          (Finset.le_inf' _ _ fun a _ ↦ hmin_all a)
      rw [hinf] at hrange
      refine ⟨hcube 0, fun j ↦ ⟨hmin_all j.succ, le_min ?_ (hcube j.succ).2⟩⟩
      have hle_sup :
          x j.succ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun a ↦ x a) :=
        Finset.le_sup' (fun a ↦ x a) (Finset.mem_univ j.succ)
      linarith
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) S =
      (volume : Measure (ℝ × (Fin m → ℝ))) T := by
    rw [← hpre]
    exact he.measure_preimage hT_meas.nullMeasurableSet
  have hT_prod : (volume : Measure (ℝ × (Fin m → ℝ))) T =
      ∫⁻ t : ℝ, (volume : Measure (Fin m → ℝ)) (Prod.mk t ⁻¹' T) ∂volume := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT_meas]
  let sliceFn : ℝ → ℝ := fun t ↦ (min (t + c) 1 - t) ^ m
  have hfiber (t : ℝ) : (volume : Measure (Fin m → ℝ)) (Prod.mk t ⁻¹' T) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (sliceFn s)) t := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hpre_t : Prod.mk t ⁻¹' T = Set.univ.pi fun _ : Fin m ↦ Set.Icc t (min (t + c) 1) := by
        ext y
        simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
          forall_true_left]
        exact and_iff_right ht
      have hle : t ≤ min (t + c) 1 := le_min (by linarith [hc.1]) ht.2
      rw [hpre_t, MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc, ENNReal.ofReal_pow (sub_nonneg.mpr hle), sliceFn]
    · rw [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' T = ∅ := by
        ext y
        simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun h _ ↦ ht h
      rw [hemp, measure_empty]
  have hlint : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) S =
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (sliceFn t) ∂volume := by
    rw [hvol_eq, hT_prod]
    simp_rw [hfiber]
    exact lintegral_indicator measurableSet_Icc _
  have hφ_cont : Continuous sliceFn := by fun_prop
  have hφ_int : IntegrableOn sliceFn (Set.Icc (0 : ℝ) 1) volume :=
    hφ_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hφ_nn : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ sliceFn t := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun t ht ↦ ?_)
    have hle : t ≤ min (t + c) 1 := le_min (by linarith [hc.1]) ht.2
    exact pow_nonneg (sub_nonneg.mpr hle) m
  have hofReal : ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, sliceFn t ∂volume) =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) S := by
    rw [hlint, ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn]
  have hreal_S : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real S =
      ∫ t in Set.Icc (0 : ℝ) 1, sliceFn t ∂volume := by
    rw [Measure.real, ← hofReal, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun t ht ↦ pow_nonneg (sub_nonneg.mpr (le_min (by linarith [hc.1]) ht.2)) m)]
  rw [hreal_S, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_min_add_sub m hc

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma infAtom_cycleCoordRange_le_iff {k : ℕ}
    (ν : IntegerPointMeasure (CycleLevel k)) {x : ℝ} (hx : x < 1) :
    ν.infAtom (cycleCoordRange k) 1 ≤ x ↔
      (ν.1 : Measure (CycleLevel k)) {u : CycleLevel k | cycleCoordRange k u ≤ x} ≠ 0 := by
  let A : Set (CycleLevel k) := {u : CycleLevel k | cycleCoordRange k u ≤ x}
  constructor
  · intro hle
    have hmass_ne : ν.totalMass ≠ 0 := fun h0 ↦ by
      rw [ν.infAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 1 h0] at hle
      linarith
    have hmass_pos : 0 < ν.totalMass := Nat.pos_of_ne_zero hmass_ne
    have hlen : 0 < (ν.atomsList (cycleCoordRange k)).length := by
      rwa [ν.length_atomsList]
    have hinf_eq : ν.infAtom (cycleCoordRange k) 1 =
        (ν.atomsList (cycleCoordRange k))[0]'hlen := by
      rw [ν.infAtom_def, dite_eq_left hlen]
    obtain ⟨u, hu_pos, hu_eq⟩ :=
      (ν.mem_atomsList_iff (cycleCoordRange k) _).mp (List.getElem_mem hlen)
    have huA : u ∈ A := by
      change cycleCoordRange k u ≤ x
      rw [hu_eq, ← hinf_eq]
      exact hle
    have h1 : (1 : ℝ≥0∞) ≤ (ν.1 : Measure (CycleLevel k)) {u} :=
      ν.2.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hu_pos)
    have hA_ge : (1 : ℝ≥0∞) ≤ (ν.1 : Measure (CycleLevel k)) A :=
      h1.trans (measure_mono (Set.singleton_subset_iff.mpr huA))
    exact (zero_lt_one.trans_le hA_ge).ne'
  · intro hne
    have hmass_pos : 0 < ν.totalMass := by
      by_contra h0
      have hz : ν.totalMass = 0 := by omega
      have h_univ : (ν.1 : Measure (CycleLevel k)) Set.univ = 0 := by
        rw [ν.measure_univ_eq_totalMass, hz, Nat.cast_zero]
      exact hne (measure_mono_null (Set.subset_univ A) h_univ)
    have hex : ∃ u ∈ (ν.1 : Measure (CycleLevel k)).positiveSingletons, u ∈ A := by
      by_contra hnot
      push Not at hnot
      have hzero : (ν.1 : Measure (CycleLevel k)) A = 0 := by
        conv_lhs => rw [ν.eq_sum_smul_dirac]
        have hA_meas : MeasurableSet A :=
          (isClosed_le (continuous_cycleCoordRange k) continuous_const).measurableSet
        rw [finset_sum_measure_apply]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hu_pos : u ∈ (ν.1 : Measure (CycleLevel k)).positiveSingletons :=
          ν.finite_positiveSingletons.mem_toFinset.mp hu
        simp [Measure.dirac_apply' _ hA_meas, hnot u hu_pos]
      exact hne hzero
    obtain ⟨u, hu_pos, huA⟩ := hex
    rw [ν.infAtom_eq_sInf (cycleCoordRange k) 1 hmass_pos]
    exact (csInf_le (ν.finite_positiveSingletons.image (cycleCoordRange k)).bddBelow
      ⟨u, hu_pos, rfl⟩).trans huA

private lemma supAtom_cycleCoordRange_le_iff {k : ℕ}
    (ν : IntegerPointMeasure (CycleLevel k)) {x : ℝ} (hx : 0 ≤ x) :
    ν.supAtom (cycleCoordRange k) 0 ≤ x ↔
      (ν.1 : Measure (CycleLevel k)) {u : CycleLevel k | x < cycleCoordRange k u} = 0 := by
  let B : Set (CycleLevel k) := {u : CycleLevel k | x < cycleCoordRange k u}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const (continuous_cycleCoordRange k)).measurableSet
  constructor
  · intro hle
    conv_lhs => rw [ν.eq_sum_smul_dirac]
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_pos : u ∈ (ν.1 : Measure (CycleLevel k)).positiveSingletons :=
      ν.finite_positiveSingletons.mem_toFinset.mp hu
    have hmass_pos : 0 < ν.totalMass := by
      have h1 : (1 : ℝ≥0∞) ≤ (ν.1 : Measure (CycleLevel k)) Set.univ :=
        (ν.2.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hu_pos)).trans
          (measure_mono (Set.subset_univ _))
      rw [ν.measure_univ_eq_totalMass] at h1
      exact_mod_cast zero_lt_one.trans_le h1
    have hu_le : cycleCoordRange k u ≤ x := by
      have hs : cycleCoordRange k u ≤ ν.supAtom (cycleCoordRange k) 0 := by
        rw [ν.supAtom_eq_sSup (cycleCoordRange k) 0 hmass_pos]
        exact le_csSup (ν.finite_positiveSingletons.image (cycleCoordRange k)).bddAbove
          ⟨u, hu_pos, rfl⟩
      exact hs.trans hle
    simp [Measure.dirac_apply' _ hB_meas, B, hu_le]
  · intro hB0
    rcases Nat.eq_zero_or_pos ν.totalMass with h0 | hmass_pos
    · rwa [ν.supAtom_eq_of_totalMass_eq_zero (cycleCoordRange k) 0 h0]
    · have hlen : 0 < (ν.atomsList (cycleCoordRange k)).length := by
        rwa [ν.length_atomsList]
      have hidx : (ν.atomsList (cycleCoordRange k)).length - 1 <
          (ν.atomsList (cycleCoordRange k)).length := Nat.sub_lt hlen zero_lt_one
      have hsup_eq : ν.supAtom (cycleCoordRange k) 0 =
          (ν.atomsList (cycleCoordRange k))[(ν.atomsList (cycleCoordRange k)).length - 1]'hidx := by
        rw [ν.supAtom_def, dite_eq_left hlen]
      obtain ⟨u, hu_pos, hu_eq⟩ :=
        (ν.mem_atomsList_iff (cycleCoordRange k) _).mp (List.getElem_mem hidx)
      have hu_notB : u ∉ B := fun huB ↦ by
        have hu_ne : (ν.1 : Measure (CycleLevel k)) {u} ≠ 0 :=
          (Measure.mem_positiveSingletons_iff _ _).mp hu_pos
        exact hu_ne (measure_mono_null (Set.singleton_subset_iff.mpr huB) hB0)
      rw [hsup_eq, ← hu_eq]
      exact not_lt.mp hu_notB

private lemma cyclePoissonLaw_real_restrictCycleLevel_eq_zero (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {A : Set (CycleLevel k)} (hA : MeasurableSet A) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | (restrictCycleLevel k hk μ : Measure (CycleLevel k)) A = 0} =
      Real.exp (- (((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
        (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))).real A)) := by
  let P : Measure (LocallyFiniteMeasure CycleSpace) :=
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
  let N : LocallyFiniteMeasure CycleSpace → Measure (CycleLevel k) :=
    fun μ ↦ (restrictCycleLevel k hk μ : Measure (CycleLevel k))
  let Λ : Measure (CycleLevel k) :=
    (θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))
  have hprm := isPoissonRandomMeasure_restrictCycleLevel θ hk
  have hfin : Λ Set.univ < ∞ := by
    dsimp only [Λ]
    rw [smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, volume_cycleLevelSet k hk,
      ← div_eq_mul_inv]
    exact ENNReal.div_lt_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr hk.ne')
  have hA_fin : Λ A < ∞ := (measure_mono (Set.subset_univ A)).trans_lt hfin
  have hae_nat : ∀ᵐ μ ∂P, ∃ m : ℕ, N μ A = m := hprm.ae_exists_eq_natCast hA hA_fin
  have heq : {μ | N μ A = 0} =ᵐ[P] {μ | ⌊(N μ A).toNNReal⌋₊ = 0} := by
    refine hae_nat.mono fun μ ⟨m, hm⟩ ↦ ?_
    change (N μ A = 0) ↔ (⌊(N μ A).toNNReal⌋₊ = 0)
    rw [hm, ENNReal.toNNReal_natCast, Nat.floor_natCast, Nat.cast_eq_zero]
  have hlaw := hprm.hasLaw_natFloor hA hA_fin
  rw [measureReal_congr heq,
    hlaw.measureReal_eq (p := fun m : ℕ ↦ m = 0) (measurableSet_singleton 0)]
  change (poissonMeasure (Λ A).toNNReal).real {0} = _
  rw [poissonMeasure_real_singleton_zero, Measure.real, ENNReal.coe_toNNReal_eq_toReal]

private lemma cyclePoissonLaw_real_restrictCycleLevel_ne_zero (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {A : Set (CycleLevel k)} (hA : MeasurableSet A) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | (restrictCycleLevel k hk μ : Measure (CycleLevel k)) A ≠ 0} =
      1 - Real.exp (- (((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
        (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))).real A)) := by
  let P : Measure (LocallyFiniteMeasure CycleSpace) :=
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
  let N : LocallyFiniteMeasure CycleSpace → Measure (CycleLevel k) :=
    fun μ ↦ (restrictCycleLevel k hk μ : Measure (CycleLevel k))
  have hmeas : MeasurableSet {μ | N μ A = 0} :=
    (measurableSet_singleton 0).preimage
      ((Measure.measurable_coe hA).comp (isPoissonRandomMeasure_restrictCycleLevel θ hk).measurable)
  have hcompl : {μ | N μ A ≠ 0} = {μ | N μ A = 0}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub hmeas,
    cyclePoissonLaw_real_restrictCycleLevel_eq_zero θ hk hA]

private lemma cycleLevelIntensity_real_range_le {k : ℕ} (hk : 2 ≤ k) (θ : ℕ → ℝ≥0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
        (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))).real
        {u : CycleLevel k | cycleCoordRange k u ≤ x} =
      ((θ k : ℝ) / (k : ℝ)) * ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k) := by
  have hk0 : 0 < k := by omega
  let Λ₀ : Measure (CycleLevel k) :=
    (volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k))
  have hsmul : ((θ k : ℝ≥0∞) • Λ₀).real {u : CycleLevel k | cycleCoordRange k u ≤ x} =
      (θ k : ℝ) * Λ₀.real {u : CycleLevel k | cycleCoordRange k u ≤ x} := by
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.real]
  have himg : (Subtype.val '' {u : CycleLevel k | cycleCoordRange k u ≤ x}) =
      {z ∈ cycleLevelSet k |
        Finset.univ.sup' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun a ↦ z a) -
          Finset.univ.inf' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ (fun a ↦ z a) ≤ x} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hz, hle⟩
      refine ⟨hz, ?_⟩
      simpa only [cycleCoordRange_def, dite_eq_left hk0] using hle
    · rintro ⟨hz, hle⟩
      refine ⟨hz, ?_⟩
      simpa only [cycleCoordRange_def, dite_eq_left hk0] using hle
  have hΛ₀ : Λ₀.real {u : CycleLevel k | cycleCoordRange k u ≤ x} =
      ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k) / (k : ℝ) := by
    rw [Measure.real, (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply,
      himg]
    exact volume_real_cycleLevelSet_range_le hk hx
  rw [hsmul, hΛ₀]
  ring

/-- For `x < 0`, the CDF of `minCycleRangeLimit k hk` under `cyclePoissonLaw θ` vanishes. -/
theorem cdf_minCycleRangeLimit_of_neg (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x < 0) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (minCycleRangeLimit k hk)) x = 0 := by
  rw [cdf_eq_real, map_measureReal_apply (measurable_minCycleRangeLimit k hk) measurableSet_Iic]
  have hemp : minCycleRangeLimit k hk ⁻¹' Set.Iic x = ∅ := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (minCycleRangeLimit_nonneg k hk μ)
  rw [hemp, measureReal_empty]

/-- For `1 ≤ x`, the CDF of `minCycleRangeLimit k hk` under `cyclePoissonLaw θ` equals `1`. -/
theorem cdf_minCycleRangeLimit_of_one_le (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (minCycleRangeLimit k hk)) x = 1 := by
  rw [cdf_eq_real, map_measureReal_apply (measurable_minCycleRangeLimit k hk) measurableSet_Iic]
  have huniv : minCycleRangeLimit k hk ⁻¹' Set.Iic x = Set.univ := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (minCycleRangeLimit_le_one k hk μ).trans hx
  rw [huniv, probReal_univ]

/-- Limiting CDF of `minCycleRangeLimit` on `[0, 1)`: for `k ≥ 2` and `0 ≤ x < 1`,
$\mathbb{P}\{r^{(k)} \le x\} = 1 - \exp\bigl(-\frac{\theta_k}{k}(k x^{k-1} - (k-1) x^k)\bigr)$. -/
theorem cdf_minCycleRangeLimit_of_mem_Ico (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (minCycleRangeLimit k (by omega))) x =
      1 - Real.exp (-((θ k : ℝ) / (k : ℝ)) *
        ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k)) := by
  have hk0 : 0 < k := by omega
  let P : Measure (LocallyFiniteMeasure CycleSpace) :=
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
  let A : Set (CycleLevel k) := {u : CycleLevel k | cycleCoordRange k u ≤ x}
  have hA : MeasurableSet A :=
    (isClosed_le (continuous_cycleCoordRange k) continuous_const).measurableSet
  have hae : {μ | minCycleRangeLimit k hk0 μ ≤ x} =ᵐ[P]
      {μ | (restrictCycleLevel k hk0 μ : Measure (CycleLevel k)) A ≠ 0} := by
    refine (ae_isIntegerValued_restrictCycleLevel θ hk0).mono fun μ hμ ↦ ?_
    change (minCycleRangeLimit k hk0 μ ≤ x) ↔
      ((restrictCycleLevel k hk0 μ : Measure (CycleLevel k)) A ≠ 0)
    rw [minCycleRangeLimit_def]
    have hiff := infAtom_cycleCoordRange_le_iff (toIntegerPointMeasure (restrictCycleLevel k hk0 μ))
      hx1
    have hval : ((toIntegerPointMeasure (restrictCycleLevel k hk0 μ)).1 : Measure (CycleLevel k)) =
        (restrictCycleLevel k hk0 μ : Measure (CycleLevel k)) := by
      rw [IntegerPointMeasure.val_eq_toLocallyFiniteMeasure,
        toIntegerPointMeasure_of_isIntegerValued _ hμ]
      rfl
    rw [hval] at hiff
    exact hiff
  rw [cdf_eq_real, map_measureReal_apply (measurable_minCycleRangeLimit k hk0) measurableSet_Iic,
    show minCycleRangeLimit k hk0 ⁻¹' Set.Iic x = {μ | minCycleRangeLimit k hk0 μ ≤ x} from rfl,
    measureReal_congr hae, cyclePoissonLaw_real_restrictCycleLevel_ne_zero θ hk0 hA,
    cycleLevelIntensity_real_range_le hk θ ⟨hx0, hx1.le⟩]
  ring_nf

/-- For `x < 0`, the CDF of `maxCycleRangeLimit k hk` under `cyclePoissonLaw θ` vanishes. -/
theorem cdf_maxCycleRangeLimit_of_neg (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x < 0) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (maxCycleRangeLimit k hk)) x = 0 := by
  rw [cdf_eq_real, map_measureReal_apply (measurable_maxCycleRangeLimit k hk) measurableSet_Iic]
  have hemp : maxCycleRangeLimit k hk ⁻¹' Set.Iic x = ∅ := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (maxCycleRangeLimit_nonneg k hk μ)
  rw [hemp, measureReal_empty]

/-- For `1 ≤ x`, the CDF of `maxCycleRangeLimit k hk` under `cyclePoissonLaw θ` equals `1`. -/
theorem cdf_maxCycleRangeLimit_of_one_le (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (maxCycleRangeLimit k hk)) x = 1 := by
  rw [cdf_eq_real, map_measureReal_apply (measurable_maxCycleRangeLimit k hk) measurableSet_Iic]
  have huniv : maxCycleRangeLimit k hk ⁻¹' Set.Iic x = Set.univ := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (maxCycleRangeLimit_le_one k hk μ).trans hx
  rw [huniv, probReal_univ]

/-- Limiting CDF of `maxCycleRangeLimit` on `[0, 1)`: for `k ≥ 2` and `0 ≤ x < 1`,
$\mathbb{P}\{R^{(k)} \le x\} = \exp\bigl(\frac{\theta_k}{k}(k x^{k-1} - (k-1) x^k - 1)\bigr)$. -/
theorem cdf_maxCycleRangeLimit_of_mem_Ico (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (maxCycleRangeLimit k (by omega))) x =
      Real.exp (((θ k : ℝ) / (k : ℝ)) *
        ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k - 1)) := by
  have hk0 : 0 < k := by omega
  let P : Measure (LocallyFiniteMeasure CycleSpace) :=
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
  let A : Set (CycleLevel k) := {u : CycleLevel k | cycleCoordRange k u ≤ x}
  let B : Set (CycleLevel k) := {u : CycleLevel k | x < cycleCoordRange k u}
  have hA : MeasurableSet A :=
    (isClosed_le (continuous_cycleCoordRange k) continuous_const).measurableSet
  have hB : MeasurableSet B :=
    (isOpen_lt continuous_const (continuous_cycleCoordRange k)).measurableSet
  have hB_eq : B = Aᶜ := by
    ext u
    simp [A, B]
  have hae : {μ | maxCycleRangeLimit k hk0 μ ≤ x} =ᵐ[P]
      {μ | (restrictCycleLevel k hk0 μ : Measure (CycleLevel k)) B = 0} := by
    refine (ae_isIntegerValued_restrictCycleLevel θ hk0).mono fun μ hμ ↦ ?_
    change (maxCycleRangeLimit k hk0 μ ≤ x) ↔
      ((restrictCycleLevel k hk0 μ : Measure (CycleLevel k)) B = 0)
    rw [maxCycleRangeLimit_def]
    have hiff := supAtom_cycleCoordRange_le_iff (toIntegerPointMeasure (restrictCycleLevel k hk0 μ))
      hx0
    have hval : ((toIntegerPointMeasure (restrictCycleLevel k hk0 μ)).1 : Measure (CycleLevel k)) =
        (restrictCycleLevel k hk0 μ : Measure (CycleLevel k)) := by
      rw [IntegerPointMeasure.val_eq_toLocallyFiniteMeasure,
        toIntegerPointMeasure_of_isIntegerValued _ hμ]
      rfl
    rw [hval] at hiff
    exact hiff
  let Λ : Measure (CycleLevel k) :=
    (θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))
  have hfin : IsFiniteMeasure Λ := ⟨by
    dsimp only [Λ]
    rw [smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, volume_cycleLevelSet k hk0,
      ← div_eq_mul_inv]
    exact ENNReal.div_lt_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr hk0.ne')⟩
  have hΛ_univ : Λ.real Set.univ = (θ k : ℝ) / (k : ℝ) := by
    dsimp only [Λ]
    rw [Measure.real, smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, volume_cycleLevelSet k hk0,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
  have hΛ_B : Λ.real B =
      (θ k : ℝ) / (k : ℝ) -
        ((θ k : ℝ) / (k : ℝ)) * ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k) := by
    rw [hB_eq, measureReal_compl hA, hΛ_univ,
      cycleLevelIntensity_real_range_le hk θ ⟨hx0, hx1.le⟩]
  rw [cdf_eq_real, map_measureReal_apply (measurable_maxCycleRangeLimit k hk0) measurableSet_Iic,
    show maxCycleRangeLimit k hk0 ⁻¹' Set.Iic x = {μ | maxCycleRangeLimit k hk0 μ ≤ x} from rfl,
    measureReal_congr hae, cyclePoissonLaw_real_restrictCycleLevel_eq_zero θ hk0 hB]
  change Real.exp (-Λ.real B) = _
  rw [hΛ_B]
  ring_nf

/-- Sample-space piecewise sublevel probability for `minCycleRangeLimit` for all `x : ℝ` and
`2 ≤ k`. -/
theorem cyclePoissonLaw_real_minCycleRangeLimit_le (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | minCycleRangeLimit k (by omega) μ ≤ x} =
      if x < 0 then 0
      else if x < 1 then
        1 - Real.exp (-((θ k : ℝ) / (k : ℝ)) *
          ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k))
      else 1 := by
  have hcdf : (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | minCycleRangeLimit k (by omega) μ ≤ x} =
      cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (minCycleRangeLimit k (by omega))) x := by
    rw [cdf_eq_real,
      map_measureReal_apply (measurable_minCycleRangeLimit k (by omega)) measurableSet_Iic]
    rfl
  rw [hcdf]
  split_ifs with hx0 hx1
  · exact cdf_minCycleRangeLimit_of_neg θ (by omega) hx0
  · exact cdf_minCycleRangeLimit_of_mem_Ico θ hk (not_lt.mp hx0) hx1
  · exact cdf_minCycleRangeLimit_of_one_le θ (by omega) (not_lt.mp hx1)

/-- Sample-space piecewise sublevel probability for `maxCycleRangeLimit` for all `x : ℝ` and
`2 ≤ k`. -/
theorem cyclePoissonLaw_real_maxCycleRangeLimit_le (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | maxCycleRangeLimit k (by omega) μ ≤ x} =
      if x < 0 then 0
      else if x < 1 then
        Real.exp (((θ k : ℝ) / (k : ℝ)) *
          ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k - 1))
      else 1 := by
  have hcdf : (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | maxCycleRangeLimit k (by omega) μ ≤ x} =
      cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
        (maxCycleRangeLimit k (by omega))) x := by
    rw [cdf_eq_real,
      map_measureReal_apply (measurable_maxCycleRangeLimit k (by omega)) measurableSet_Iic]
    rfl
  rw [hcdf]
  split_ifs with hx0 hx1
  · exact cdf_maxCycleRangeLimit_of_neg θ (by omega) hx0
  · exact cdf_maxCycleRangeLimit_of_mem_Ico θ hk (not_lt.mp hx0) hx1
  · exact cdf_maxCycleRangeLimit_of_one_le θ (by omega) (not_lt.mp hx1)

end RangeVolumeAndCdfs

section ConcreteModels

/-- Joint distributional convergence of normalized minimum and maximum $k$-cycle ranges (`k ≥ 2`)
for uniform random permutations `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem tendstoInDistribution_cycleRangeStat_pair_uniform {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minCycleRangeStat n k σ : ℝ) / (n : ℝ), (maxCycleRangeStat n k σ : ℝ) / (n : ℝ)))
      atTop
      (fun μ ↦ (minCycleRangeLimit k (by omega) μ, maxCycleRangeLimit k (by omega) μ))
      (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit :=
    ((measurable_minCycleRangeLimit k (by omega)).prodMk
      (measurable_maxCycleRangeLimit k (by omega))).aemeasurable
  tendsto := by
    have h := (tendstoInDistribution_cycleRangeStat_pair_nat cycleWeightStable_const_one
      (fun n ↦ by simp) hk).tendsto
    simpa only [toMeasure_cycleWeightedProbMeasure, cycleWeightedMeasure_const_one]
      using h

/-- Marginal distributional convergence of normalized minimum $k$-cycle range (`k ≥ 2`) for uniform
random permutations `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem tendstoInDistribution_minCycleRangeStat_div_uniform {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦ (minCycleRangeStat n k σ : ℝ) / (n : ℝ))
      atTop
      (minCycleRangeLimit k (by omega))
      (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair_uniform hk).continuous_comp continuous_fst

/-- Marginal distributional convergence of normalized maximum $k$-cycle range (`k ≥ 2`) for uniform
random permutations `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem tendstoInDistribution_maxCycleRangeStat_div_uniform {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦ (maxCycleRangeStat n k σ : ℝ) / (n : ℝ))
      atTop
      (maxCycleRangeLimit k (by omega))
      (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair_uniform hk).continuous_comp continuous_snd

/-- Joint distributional convergence of normalized minimum and maximum $k$-cycle ranges (`k ≥ 2`)
for Ewens random permutations with parameter `0 < c`. -/
theorem tendstoInDistribution_cycleRangeStat_pair_ewens {c : ℝ≥0} (hc : 0 < c)
    {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minCycleRangeStat n k σ : ℝ) / (n : ℝ), (maxCycleRangeStat n k σ : ℝ) / (n : ℝ)))
      atTop
      (fun μ ↦ (minCycleRangeLimit k (by omega) μ, maxCycleRangeLimit k (by omega) μ))
      (fun n ↦ (cycleWeightedProbMeasure (fun _ ↦ c) n
        ((cycleWeightStable_ewens hc).1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  tendstoInDistribution_cycleRangeStat_pair_nat (cycleWeightStable_ewens hc).2
    (cycleWeightStable_ewens hc).1 hk

/-- Marginal distributional convergence of normalized minimum $k$-cycle range (`k ≥ 2`) for Ewens
random permutations with parameter `0 < c`. -/
theorem tendstoInDistribution_minCycleRangeStat_div_ewens {c : ℝ≥0} (hc : 0 < c)
    {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦ (minCycleRangeStat n k σ : ℝ) / (n : ℝ))
      atTop
      (minCycleRangeLimit k (by omega))
      (fun n ↦ (cycleWeightedProbMeasure (fun _ ↦ c) n
        ((cycleWeightStable_ewens hc).1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair_ewens hc hk).continuous_comp continuous_fst

/-- Marginal distributional convergence of normalized maximum $k$-cycle range (`k ≥ 2`) for Ewens
random permutations with parameter `0 < c`. -/
theorem tendstoInDistribution_maxCycleRangeStat_div_ewens {c : ℝ≥0} (hc : 0 < c)
    {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦ (maxCycleRangeStat n k σ : ℝ) / (n : ℝ))
      atTop
      (maxCycleRangeLimit k (by omega))
      (fun n ↦ (cycleWeightedProbMeasure (fun _ ↦ c) n
        ((cycleWeightStable_ewens hc).1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleRangeStat_pair_ewens hc hk).continuous_comp continuous_snd

/-- Limiting CDF of `minCycleRangeLimit` under uniform cycle weights `θ _ = 1` for `k ≥ 2` and
`0 ≤ x < 1`. -/
theorem cdf_minCycleRangeLimit_uniform_of_mem_Ico {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf ((cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)).map
        (minCycleRangeLimit k (by omega))) x =
      1 - Real.exp (-(1 / (k : ℝ)) * ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k)) := by
  simpa using cdf_minCycleRangeLimit_of_mem_Ico (fun _ ↦ 1) hk hx0 hx1

/-- Limiting CDF of `maxCycleRangeLimit` under uniform cycle weights `θ _ = 1` for `k ≥ 2` and
`0 ≤ x < 1`. -/
theorem cdf_maxCycleRangeLimit_uniform_of_mem_Ico {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf ((cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)).map
        (maxCycleRangeLimit k (by omega))) x =
      Real.exp ((1 / (k : ℝ)) * ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k - 1)) := by
  simpa using cdf_maxCycleRangeLimit_of_mem_Ico (fun _ ↦ 1) hk hx0 hx1

/-- Limiting CDF of `minCycleRangeLimit` under Ewens cycle weights `θ _ = c` for `k ≥ 2` and
`0 ≤ x < 1`. -/
theorem cdf_minCycleRangeLimit_ewens_of_mem_Ico (c : ℝ≥0) {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf ((cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)).map
        (minCycleRangeLimit k (by omega))) x =
      1 - Real.exp (-((c : ℝ) / (k : ℝ)) * ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k)) :=
  cdf_minCycleRangeLimit_of_mem_Ico (fun _ ↦ c) hk hx0 hx1

/-- Limiting CDF of `maxCycleRangeLimit` under Ewens cycle weights `θ _ = c` for `k ≥ 2` and
`0 ≤ x < 1`. -/
theorem cdf_maxCycleRangeLimit_ewens_of_mem_Ico (c : ℝ≥0) {k : ℕ} (hk : 2 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf ((cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)).map
        (maxCycleRangeLimit k (by omega))) x =
      Real.exp (((c : ℝ) / (k : ℝ)) * ((k : ℝ) * x ^ (k - 1) - ((k : ℝ) - 1) * x ^ k - 1)) :=
  cdf_maxCycleRangeLimit_of_mem_Ico (fun _ ↦ c) hk hx0 hx1

end ConcreteModels

end Papers.arxiv_2309_10721
