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
public import Papers.arxiv_2309_10721.CyclePointProcess
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.CompoundPoisson.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.IrwinHall.Cdf
import TauCeti.Probability.Distributions.IrwinHall.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Additive Short-Cycle Statistics and Cycle Element Sums

Asymptotics of additive statistics of short cycles for cycle-weighted random permutations
$\sigma_n \in \mathfrak{S}_n$, proving Proposition `\ref{prop:add}` (`\eqref{eq:addstat}`,
`\eqref{eq:Laplace}`) and Proposition `\ref{prop:sums}` (`\eqref{eq:LaplaceSk}`, `\eqref{eq:cdfS1}`)
of Galganov--Ilienko (2024), together with explicit specializations to uniform and Ewens random
permutations.

## Main declarations

- `cycleLevelExtend`: extension of a function on `CycleLevel m` by `0` outside
  `cycleLevelSet m`.
- `cycleAdditiveStat`, `cycleLiftCc`,
  `cycleAdditiveLimit`, `cycleAdditiveStat_eq_integral`:
  additive cycle statistics $\sum_{m=1}^k \sum_{c \in \mathcal{C}_m(\sigma_n)} f_m(c / n)$,
  compactly supported continuous lifts onto `CycleSpace`, and their integral representations under
  `cyclePointMeasure`.
- `tendstoInDistribution_cycleAdditiveStat`,
  `tendstoInDistribution_cycleAdditiveStat_nat`,
  `integral_exp_neg_cycleAdditiveLimit`,
  `hasLaw_of_laplace_eq_cycleAdditiveLimit`,
  `tendstoInDistribution_cycleAdditiveStat_of_laplace_eq`: Proposition
  `\ref{prop:add}` (`\eqref{eq:addstat}`, `\eqref{eq:Laplace}`) and Laplace uniqueness.
- `cycleElemSum`, `cycleElemSum_eq_sum_canonCycleTuples`,
  `cycleSumCoord`, `cycleSumLimit`: sum $S_n^{(k)}$ of
  elements in $k$-cycles and its Poisson integral limit $S^{(k)}$.
- `tendstoInDistribution_cycleElemSum_div`,
  `tendstoInDistribution_cycleElemSum_div_nat`,
  `integral_exp_neg_cycleSumLimit`,
  `hasLaw_of_laplace_eq_cycleSumLimit`,
  `tendstoInDistribution_cycleElemSum_div_of_laplace_eq`: Proposition
  `\ref{prop:sums}`(i) (`\eqref{eq:LaplaceSk}`).
- `map_cycleSumLimit_one_eq_compoundPoissonMeasure`,
  `cdf_cycleSumLimit_one`, `cdf_cycleSumLimit_one_of_neg`,
  `map_cycleSumLimit_one_real_Iic`,
  `cyclePoissonLaw_real_cycleSumLimit_one_le`: Proposition `\ref{prop:sums}`(ii)
  ($S^{(1)} \sim \mathrm{CP}(\theta_1, \mathrm{Unif}(0, 1))$ and Bessel CDF `\eqref{eq:cdfS1}`).
- `tendstoInDistribution_cycleElemSum_div_uniform`,
  `tendstoInDistribution_cycleElemSum_div_ewens`,
  `integral_exp_neg_cycleSumLimit_uniform`,
  `integral_exp_neg_cycleSumLimit_ewens`,
  `cdf_cycleSumLimit_one_uniform`: specializations to uniform and Ewens
  permutations.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Proposition `\ref{prop:add}` (`\eqref{eq:addstat}`, `\eqref{eq:Laplace}`):
  `cycleAdditiveStat`, `cycleLiftCc`,
  `cycleAdditiveLimit`, `cycleAdditiveStat_eq_integral`,
  `tendstoInDistribution_cycleAdditiveStat`,
  `tendstoInDistribution_cycleAdditiveStat_nat`,
  `integral_exp_neg_cycleAdditiveLimit`,
  `hasLaw_of_laplace_eq_cycleAdditiveLimit`,
  `tendstoInDistribution_cycleAdditiveStat_of_laplace_eq`.
- Proposition `\ref{prop:sums}`(i) (`\eqref{eq:LaplaceSk}`):
  `cycleElemSum`, `cycleElemSum_eq_sum_canonCycleTuples`,
  `cycleSumLimit`,
  `tendstoInDistribution_cycleElemSum_div`,
  `tendstoInDistribution_cycleElemSum_div_nat`,
  `integral_exp_neg_cycleSumLimit`,
  `hasLaw_of_laplace_eq_cycleSumLimit`,
  `tendstoInDistribution_cycleElemSum_div_of_laplace_eq`.
- Proposition `\ref{prop:sums}`(ii) (`\eqref{eq:cdfS1}`):
  `map_cycleSumLimit_one_eq_compoundPoissonMeasure`,
  `cdf_cycleSumLimit_one`, `cdf_cycleSumLimit_one_of_neg`,
  `map_cycleSumLimit_one_real_Iic`,
  `cyclePoissonLaw_real_cycleSumLimit_one_le`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology
open TauCeti.Probability

namespace Papers.arxiv_2309_10721

open scoped CycleDiscrete

section AdditiveStatistics

/-- Extension of `g : CycleLevel m → ℝ` by `0` outside `cycleLevelSet m`. -/
def cycleLevelExtend {m : ℕ} (g : CycleLevel m → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := by
  classical
  exact if hx : x ∈ cycleLevelSet m then g ⟨x, hx⟩ else 0

/-- Definitional unfolding of `cycleLevelExtend`. -/
theorem cycleLevelExtend_def {m : ℕ} (g : CycleLevel m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    [Decidable (x ∈ cycleLevelSet m)] :
    cycleLevelExtend g x = if hx : x ∈ cycleLevelSet m then g ⟨x, hx⟩ else 0 := by
  by_cases hx : x ∈ cycleLevelSet m
  · simp [cycleLevelExtend, hx]
  · simp [cycleLevelExtend, hx]

/-- Inside `cycleLevelSet m`, `cycleLevelExtend g x` agrees with `g ⟨x, hx⟩`. -/
@[simp]
theorem cycleLevelExtend_of_mem {m : ℕ} (g : CycleLevel m → ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ cycleLevelSet m) : cycleLevelExtend g x = g ⟨x, hx⟩ := by
  classical
  simp [cycleLevelExtend, hx]

/-- Outside `cycleLevelSet m`, `cycleLevelExtend g x` vanishes. -/
@[simp]
theorem cycleLevelExtend_of_notMem {m : ℕ} (g : CycleLevel m → ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∉ cycleLevelSet m) : cycleLevelExtend g x = 0 := by
  classical
  simp [cycleLevelExtend, hx]

/-- Additive short-cycle statistic
$\sum_{m=1}^k \sum_{c \in \mathcal{C}_m(\sigma)} f_m(c / n)$ on `Equiv.Perm (Fin n)` (returning
`0` when `n = 0`). -/
def cycleAdditiveStat (n k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  if hn : 0 < n then
    ∑ m ∈ (Finset.Icc 1 k).attach,
      ∑ c ∈ (canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach,
        f m.1 (normCyclePoint n hn (Finset.mem_Icc.mp m.2).1 c.1
          ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 c.1).mp c.2).2)
  else 0

/-- Definitional unfolding of `cycleAdditiveStat`. -/
theorem cycleAdditiveStat_def (n k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    cycleAdditiveStat n k f σ =
      if hn : 0 < n then
        ∑ m ∈ (Finset.Icc 1 k).attach,
          ∑ c ∈ (canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach,
            f m.1 (normCyclePoint n hn (Finset.mem_Icc.mp m.2).1 c.1
              ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 c.1).mp c.2).2)
      else 0 := rfl

/-- On `Fin 0`, `cycleAdditiveStat` vanishes. -/
@[simp]
theorem cycleAdditiveStat_zero (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (σ : Equiv.Perm (Fin 0)) : cycleAdditiveStat 0 k f σ = 0 := by
  simp [cycleAdditiveStat_def]

/-- Compactly supported continuous lift of a finite family `(f m)_{1 ≤ m ≤ k}` onto
`CycleSpace`, defined as `f x.level ⟨x.coords, x.mem_level⟩` when `1 ≤ x.level ≤ k` and `0`
otherwise. -/
def cycleLiftCc (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) : C_c(CycleSpace, ℝ) where
  toFun x := if 1 ≤ x.level ∧ x.level ≤ k then f x.level ⟨x.coords, x.mem_level⟩ else 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : 1 ≤ x.level ∧ x.level ≤ k
    · have hm : x.level ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hx
      have hopen := CycleSpace.isOpenEmbedding_levelEmbed x.level x.level_pos
      have hx_eq : CycleSpace.levelEmbed x.level x.level_pos ⟨x.coords, x.mem_level⟩ = x :=
        CycleSpace.ext (CycleSpace.level_levelEmbed _ _ _) fun j ↦ by
          rw [CycleSpace.coords_levelEmbed]
          exact congrArg x.coords (Fin.ext rfl)
      rw [← hx_eq, ← hopen.continuousAt_iff]
      refine (hf_cont x.level hm).continuousAt.congr (Eventually.of_forall fun u ↦ ?_)
      simp [CycleSpace.level_levelEmbed, CycleSpace.coords_levelEmbed, hx]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(CycleSpace.isClopen_levelSet x.level).isOpen.mem_nhds rfl] with y hy
      have hy_lev : y.level = x.level := CycleSpace.mem_levelSet_iff.mp hy
      simp [hy_lev, hx]
  hasCompactSupport' := by
    let K : Set CycleSpace := ⋃ m ∈ Finset.Icc 1 k, CycleSpace.levelSet m
    have hK_comp : IsCompact K :=
      (Finset.Icc 1 k).isCompact_biUnion fun m _ ↦ CycleSpace.isCompact_levelSet m
    have hsupp_sub : tsupport (fun x : CycleSpace ↦
        if 1 ≤ x.level ∧ x.level ≤ k then f x.level ⟨x.coords, x.mem_level⟩ else 0) ⊆ K := by
      refine closure_minimal (fun x hx ↦ ?_) hK_comp.isClosed
      by_contra hnot
      have hx_not : ¬ (1 ≤ x.level ∧ x.level ≤ k) := fun h ↦
        hnot (Set.mem_biUnion (Finset.mem_Icc.mpr h) rfl)
      exact hx (ite_eq_right hx_not)
    exact hK_comp.of_isClosed_subset isClosed_closure hsupp_sub

/-- Pointwise evaluation of `cycleLiftCc`. -/
theorem cycleLiftCc_apply (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) (x : CycleSpace) :
    cycleLiftCc k f hf_cont x =
      if 1 ≤ x.level ∧ x.level ≤ k then f x.level ⟨x.coords, x.mem_level⟩ else 0 := rfl

/-- Evaluation of `cycleLiftCc` on `CycleSpace.levelEmbed m hm u` for `m ∈ Finset.Icc 1 k`. -/
@[simp]
theorem cycleLiftCc_levelEmbed (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) {m : ℕ} (hm : m ∈ Finset.Icc 1 k)
    (u : CycleLevel m) :
    cycleLiftCc k f hf_cont (CycleSpace.levelEmbed m (Finset.mem_Icc.mp hm).1 u) = f m u := by
  have hm_bounds := Finset.mem_Icc.mp hm
  simp [cycleLiftCc_apply, CycleSpace.level_levelEmbed, CycleSpace.coords_levelEmbed,
    hm_bounds.1, hm_bounds.2]

/-- `cycleLiftCc` vanishes outside levels `1 ≤ x.level ≤ k`. -/
@[simp]
theorem cycleLiftCc_eq_zero_of_notMem (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) {x : CycleSpace}
    (hx : ¬ (1 ≤ x.level ∧ x.level ≤ k)) :
    cycleLiftCc k f hf_cont x = 0 := by
  simp [cycleLiftCc_apply, hx]

/-- Nonnegativity of `cycleLiftCc` from pointwise nonnegativity of `(f m)_{1 ≤ m ≤ k}`. -/
theorem cycleLiftCc_nonneg {k : ℕ} {f : (m : ℕ) → CycleLevel m → ℝ}
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (hf_nonneg : ∀ m ∈ Finset.Icc 1 k, ∀ u, 0 ≤ f m u) (x : CycleSpace) :
    0 ≤ cycleLiftCc k f hf_cont x := by
  rw [cycleLiftCc_apply]
  split_ifs with hx
  · exact hf_nonneg x.level (Finset.mem_Icc.mpr hx) _
  · exact le_rfl

/-- Limiting functional $S(\mu) = \int_{\mathbb{X}} \tilde{f}\,d\mu$ on
`LocallyFiniteMeasure CycleSpace`. -/
def cycleAdditiveLimit (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (μ : LocallyFiniteMeasure CycleSpace) : ℝ :=
  ∫ x, cycleLiftCc k f hf_cont x ∂(μ : Measure CycleSpace)

/-- Definitional unfolding of `cycleAdditiveLimit`. -/
theorem cycleAdditiveLimit_def (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (μ : LocallyFiniteMeasure CycleSpace) :
    cycleAdditiveLimit k f hf_cont μ =
      ∫ x, cycleLiftCc k f hf_cont x ∂(μ : Measure CycleSpace) := rfl

/-- `cycleAdditiveLimit k f hf_cont` is vaguely continuous on `LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop]
theorem continuous_cycleAdditiveLimit (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) :
    Continuous (cycleAdditiveLimit k f hf_cont) :=
  LocallyFiniteMeasure.continuous_integral (cycleLiftCc k f hf_cont)

/-- `cycleAdditiveLimit k f hf_cont` is Borel measurable on `LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop]
theorem measurable_cycleAdditiveLimit (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) :
    Measurable (cycleAdditiveLimit k f hf_cont) :=
  (continuous_cycleAdditiveLimit k f hf_cont).measurable

/-- Nonnegativity of `cycleAdditiveLimit` when `(f m)_{1 ≤ m ≤ k}` are nonnegative. -/
theorem cycleAdditiveLimit_nonneg {k : ℕ} {f : (m : ℕ) → CycleLevel m → ℝ}
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (hf_nonneg : ∀ m ∈ Finset.Icc 1 k, ∀ u, 0 ≤ f m u) (μ : LocallyFiniteMeasure CycleSpace) :
    0 ≤ cycleAdditiveLimit k f hf_cont μ :=
  integral_nonneg (cycleLiftCc_nonneg hf_cont hf_nonneg)

/-- Integral identity connecting `cycleAdditiveStat n k f σ` with `cyclePointMeasure n σ` and
`cycleLiftCc k f hf_cont`. -/
theorem cycleAdditiveStat_eq_integral (n k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) (σ : Equiv.Perm (Fin n)) :
    cycleAdditiveStat n k f σ =
      ∫ x, cycleLiftCc k f hf_cont x ∂(cyclePointMeasure n σ : Measure CycleSpace) := by
  let liftF := cycleLiftCc k f hf_cont
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cycleAdditiveStat_zero, cyclePointMeasure_zero]
  · rw [cycleAdditiveStat_def, dite_eq_left hn, cyclePointMeasure_def, dite_eq_left hn,
      LocallyFiniteMeasure.toMeasure_sum]
    rw [integral_finsetSum_measure fun m _ ↦ liftF.integrable]
    have hrhs_m (m : {x : ℕ // x ∈ Finset.Icc 1 n}) :
        (∫ x, liftF x ∂((∑ tup ∈ (canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach,
            LocallyFiniteMeasure.dirac (normCycleSpace n hn (Finset.mem_Icc.mp m.2).1 tup.1
              ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 tup.1).mp tup.2).2) :
            LocallyFiniteMeasure CycleSpace) : Measure CycleSpace)) =
          ∑ tup ∈ (canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach,
            liftF (normCycleSpace n hn (Finset.mem_Icc.mp m.2).1 tup.1
              ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 tup.1).mp tup.2).2) := by
      simp only [LocallyFiniteMeasure.toMeasure_sum, LocallyFiniteMeasure.toMeasure_dirac]
      refine (integral_finsetSum_measure fun tup _ ↦
        liftF.continuous.integrable_of_hasCompactSupport liftF.hasCompactSupport).trans ?_
      exact Finset.sum_congr rfl fun tup _ ↦
        integral_dirac' (liftF : CycleSpace → ℝ) _ liftF.continuous.stronglyMeasurable
    simp_rw [hrhs_m]
    let gL (m : ℕ) : ℝ :=
      if hm : 1 ≤ m then
        ∑ c ∈ (canonCycleTuples σ hm).attach,
          f m (normCyclePoint n hn hm c.1 ((mem_canonCycleTuples_iff σ hm c.1).mp c.2).2)
      else 0
    let gR (m : ℕ) : ℝ :=
      if hm : 1 ≤ m then
        ∑ tup ∈ (canonCycleTuples σ hm).attach,
          liftF (normCycleSpace n hn hm tup.1 ((mem_canonCycleTuples_iff σ hm tup.1).mp tup.2).2)
      else 0
    have hL_eq : (∑ m ∈ (Finset.Icc 1 k).attach,
        ∑ c ∈ (canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach,
          f m.1 (normCyclePoint n hn (Finset.mem_Icc.mp m.2).1 c.1
            ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 c.1).mp c.2).2)) =
        ∑ m ∈ Finset.Icc 1 k, gL m := by
      rw [← Finset.sum_attach (Finset.Icc 1 k) gL]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [gL]
      split_ifs with hm
      · rfl
      · exact False.elim (hm (Finset.mem_Icc.mp m.2).1)
    have hR_eq : (∑ m ∈ (Finset.Icc 1 n).attach,
        ∑ tup ∈ (canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach,
          liftF (normCycleSpace n hn (Finset.mem_Icc.mp m.2).1 tup.1
            ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 tup.1).mp tup.2).2)) =
        ∑ m ∈ Finset.Icc 1 n, gR m := by
      rw [← Finset.sum_attach (Finset.Icc 1 n) gR]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [gR]
      split_ifs with hm
      · rfl
      · exact False.elim (hm (Finset.mem_Icc.mp m.2).1)
    rw [hL_eq, hR_eq]
    have hL_trunc : ∑ m ∈ Finset.Icc 1 k, gL m = ∑ m ∈ Finset.Icc 1 (min n k), gL m := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right n k)) fun m hm hnot ↦ ?_
        ).symm
      have hm_bounds := Finset.mem_Icc.mp hm
      have hmn : n < m := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨hm_bounds.1, le_min (not_lt.mp hle) hm_bounds.2⟩)
      have hgt : Fintype.card (Fin n) < m := by simpa [Fintype.card_fin] using hmn
      dsimp only [gL]
      split_ifs with hm1
      · refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hemp : canonCycleTuples σ hm1 = ∅ := by
          rw [← Finset.card_eq_zero, card_canonCycleTuples σ hm1, cycleCount_eq_zero_of_lt σ hgt]
        exact False.elim (Finset.eq_empty_iff_forall_notMem.mp hemp c.1 c.2)
      · rfl
    have hR_trunc : ∑ m ∈ Finset.Icc 1 n, gR m = ∑ m ∈ Finset.Icc 1 (min n k), gR m := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n k)) fun m hm hnot ↦ ?_
        ).symm
      have hm_bounds := Finset.mem_Icc.mp hm
      have hmk : k < m := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨hm_bounds.1, le_min hm_bounds.2 (not_lt.mp hle)⟩)
      dsimp only [gR]
      split_ifs with hm1
      · refine Finset.sum_eq_zero fun tup _ ↦ ?_
        refine cycleLiftCc_eq_zero_of_notMem k f hf_cont ?_
        rw [level_normCycleSpace]
        omega
      · rfl
    rw [hL_trunc, hR_trunc]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_bounds := Finset.mem_Icc.mp hm
    have hm0 : 1 ≤ m := hm_bounds.1
    have hmk : m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hm0, hm_bounds.2.trans (min_le_right n k)⟩
    dsimp only [gL, gR]
    split_ifs
    refine Finset.sum_congr rfl fun tup _ ↦ ?_
    dsimp only [liftF]
    rw [normCycleSpace_def, cycleLiftCc_levelEmbed k f hf_cont hmk]

/-- Convergence in distribution of `cycleAdditiveStat n k f` to `cycleAdditiveLimit k f hf_cont`
under `cyclePoissonLaw θ`, along the subsequence filter of positive normalizations
`0 < cycleWeightNorm θ n`. -/
theorem tendstoInDistribution_cycleAdditiveStat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        cycleAdditiveStat n.1 k f σ)
      (Filter.comap Subtype.val atTop)
      (cycleAdditiveLimit k f hf_cont)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hcomp := (tendstoInDistribution_cyclePointMeasure hθ).continuous_comp
    (continuous_cycleAdditiveLimit k f hf_cont)
  have hfn : (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) ↦
      cycleAdditiveLimit k f hf_cont ∘ cyclePointMeasure n.1) =
      fun n σ ↦ cycleAdditiveStat n.1 k f σ := by
    ext n σ
    exact (cycleAdditiveStat_eq_integral n.1 k f hf_cont σ).symm
  simpa only [hfn, Function.comp_id] using hcomp

/-- Direct $\mathbb{N}$-indexed additive cycle-statistic convergence in distribution when every
normalization `cycleWeightNorm θ n` is strictly positive. -/
theorem tendstoInDistribution_cycleAdditiveStat_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m)) :
    TendstoInDistribution
      (fun n : ℕ ↦ cycleAdditiveStat n k f)
      atTop
      (cycleAdditiveLimit k f hf_cont)
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleAdditiveStat hθ k f hf_cont).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

/-- Laplace transform of the limiting additive statistic `cycleAdditiveLimit k f hf_cont` under
`cyclePoissonLaw θ`. -/
theorem integral_exp_neg_cycleAdditiveLimit (θ : ℕ → ℝ≥0) (k : ℕ)
    (f : (m : ℕ) → CycleLevel m → ℝ) (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (hf_nonneg : ∀ m ∈ Finset.Icc 1 k, ∀ u, 0 ≤ f m u) {t : ℝ} (ht : 0 ≤ t) :
    ∫ μ, Real.exp (-t * cycleAdditiveLimit k f hf_cont μ)
        ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) =
      Real.exp (- ∑ m ∈ Finset.Icc 1 k, (θ m : ℝ) *
        ∫ x in cycleLevelSet m, (1 - Real.exp (-t * cycleLevelExtend (f m) x)) ∂volume) := by
  let ψ : C_c(CycleSpace, ℝ) := t • cycleLiftCc k f hf_cont
  have hψ_nn (x : CycleSpace) : 0 ≤ ψ x :=
    mul_nonneg ht (cycleLiftCc_nonneg hf_cont hf_nonneg x)
  have hLHS : ∫ μ, Real.exp (-t * cycleAdditiveLimit k f hf_cont μ)
      ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) =
      ∫ μ, Real.exp (- ∫ x, ψ x ∂(μ : Measure CycleSpace))
        ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
    refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
    have hint : ∫ x, ψ x ∂(μ : Measure CycleSpace) = t * cycleAdditiveLimit k f hf_cont μ := by
      change ∫ x, t * cycleLiftCc k f hf_cont x ∂(μ : Measure CycleSpace) =
        t * ∫ x, cycleLiftCc k f hf_cont x ∂(μ : Measure CycleSpace)
      exact integral_const_mul t _
    dsimp only
    rw [hint, neg_mul]
  rw [hLHS, cyclePoissonLaw_def, Measure.integral_exp_neg_poissonLocallyFiniteLaw
    (cycleSpaceIntensity θ) hψ_nn]
  congr 1
  congr 1
  let g : CycleSpace → ℝ := fun x ↦ 1 - Real.exp (- ψ x)
  have hg_cont : Continuous g := by fun_prop
  have hg_supp : HasCompactSupport g :=
    ψ.hasCompactSupport.comp_left (g := fun s : ℝ ↦ 1 - Real.exp (-s)) (by simp)
  have hg_int : Integrable g (cycleSpaceIntensity θ) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  rw [cycleSpaceIntensity_def] at hg_int ⊢
  rw [integral_sum_measure hg_int]
  have hterm (m : ℕ) :
      ∫ x, g x ∂((θ (m + 1) : ℝ≥0∞) • cycleLevelMeasure (m + 1) (Nat.succ_pos m)) =
        if m < k then (θ (m + 1) : ℝ) * ∫ x in cycleLevelSet (m + 1),
          (1 - Real.exp (-t * cycleLevelExtend (f (m + 1)) x)) ∂volume
        else 0 := by
    rw [integral_smul_measure, ENNReal.coe_toReal, cycleLevelMeasure_def,
      integral_map (CycleSpace.measurable_levelEmbed (m + 1) (Nat.succ_pos m)).aemeasurable
        hg_cont.aestronglyMeasurable]
    split_ifs with hmk
    · have hm_icc : m + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hmk⟩
      congr 1
      have hpt : (fun u : CycleLevel (m + 1) ↦
            g (CycleSpace.levelEmbed (m + 1) (Nat.succ_pos m) u)) =
          fun u : CycleLevel (m + 1) ↦ 1 - Real.exp
            (-t * cycleLevelExtend (f (m + 1)) (u : EuclideanSpace ℝ (Fin (m + 1)))) := by
        ext u
        simp [g, ψ, cycleLiftCc_levelEmbed k f hf_cont hm_icc]
      rw [hpt]
      exact integral_subtype_comap (measurableSet_cycleLevelSet (m + 1))
        (fun x ↦ 1 - Real.exp (-t * cycleLevelExtend (f (m + 1)) x))
    · have hzero : (fun u : CycleLevel (m + 1) ↦
          g (CycleSpace.levelEmbed (m + 1) (Nat.succ_pos m) u)) = 0 := by
        ext u
        have hnot : ¬ (1 ≤ (CycleSpace.levelEmbed (m + 1) (Nat.succ_pos m) u).level ∧
            (CycleSpace.levelEmbed (m + 1) (Nat.succ_pos m) u).level ≤ k) := by
          rw [CycleSpace.level_levelEmbed]
          omega
        simp [g, ψ, cycleLiftCc_eq_zero_of_notMem k f hf_cont hnot]
      simp [hzero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range k) (fun m hm ↦ ite_eq_right (by simpa using hm))]
  have hrng : (∑ m ∈ Finset.range k, if m < k then (θ (m + 1) : ℝ) *
      ∫ x in cycleLevelSet (m + 1),
        (1 - Real.exp (-t * cycleLevelExtend (f (m + 1)) x)) ∂volume else 0) =
      ∑ m ∈ Finset.range k, (θ (m + 1) : ℝ) * ∫ x in cycleLevelSet (m + 1),
        (1 - Real.exp (-t * cycleLevelExtend (f (m + 1)) x)) ∂volume :=
    Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)
  rw [hrng]
  refine Finset.sum_bij (s := Finset.range k) (t := Finset.Icc 1 k) (fun m _ ↦ m + 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
    (fun _ _ ↦ rfl)

/-- Laplace uniqueness characterization for additive short-cycle limits: any nonnegative random
variable `S` whose Laplace transform matches the Poisson integral formula for all `0 < t` has the
same law as `cycleAdditiveLimit k f hf_cont` under `cyclePoissonLaw θ`. -/
theorem hasLaw_of_laplace_eq_cycleAdditiveLimit (θ : ℕ → ℝ≥0) (k : ℕ)
    (f : (m : ℕ) → CycleLevel m → ℝ) (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (hf_nonneg : ∀ m ∈ Finset.Icc 1 k, ∀ u, 0 ≤ f m u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS_meas : AEMeasurable S P) (hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S ω)
    (hS_lap : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (-t * S ω) ∂P =
        Real.exp (- ∑ m ∈ Finset.Icc 1 k, (θ m : ℝ) *
          ∫ x in cycleLevelSet m, (1 - Real.exp (-t * cycleLevelExtend (f m) x)) ∂volume)) :
    HasLaw S ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
      (cycleAdditiveLimit k f hf_cont)) P := by
  refine ⟨hS_meas, ?_⟩
  let ν₁ : Measure ℝ≥0 := P.map (Real.toNNReal ∘ S)
  let ν₂ : Measure ℝ≥0 :=
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
      (Real.toNNReal ∘ cycleAdditiveLimit k f hf_cont)
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_real_toNNReal.measurable.comp_aemeasurable hS_meas)).mpr inferInstance
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_real_toNNReal.measurable.comp
        (measurable_cycleAdditiveLimit k f hf_cont)).aemeasurable).mpr inferInstance
  have hcont_exp (t : ℝ) : Continuous (fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hν_eq : ν₁ = ν₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hL : ∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂ν₁ = ∫ ω, Real.exp (-t * S ω) ∂P := by
      dsimp only [ν₁]
      rw [integral_map (continuous_real_toNNReal.measurable.comp_aemeasurable hS_meas)
        (hcont_exp t).aestronglyMeasurable]
      refine integral_congr_ae (hS_nonneg.mono fun ω hω ↦ ?_)
      simp [Real.coe_toNNReal _ hω]
    have hR : ∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂ν₂ =
        ∫ μ, Real.exp (-t * cycleAdditiveLimit k f hf_cont μ)
          ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
      dsimp only [ν₂]
      rw [integral_map (continuous_real_toNNReal.measurable.comp
          (measurable_cycleAdditiveLimit k f hf_cont)).aemeasurable
          (hcont_exp t).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
      simp [Real.coe_toNNReal _ (cycleAdditiveLimit_nonneg hf_cont hf_nonneg μ)]
    rw [hL, hR, integral_exp_neg_cycleAdditiveLimit θ k f hf_cont hf_nonneg ht]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · exact hS_lap t ht_pos
  have hmap₁ : P.map S = ν₁.map NNReal.toReal := by
    dsimp only [ν₁]
    rw [AEMeasurable.map_map_of_aemeasurable NNReal.continuous_coe.measurable.aemeasurable
      (continuous_real_toNNReal.measurable.comp_aemeasurable hS_meas)]
    refine Measure.map_congr (hS_nonneg.mono fun ω hω ↦ ?_)
    simp [Real.coe_toNNReal _ hω]
  have hmap₂ : (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
      (cycleAdditiveLimit k f hf_cont) = ν₂.map NNReal.toReal := by
    dsimp only [ν₂]
    rw [Measure.map_map NNReal.continuous_coe.measurable
      (continuous_real_toNNReal.measurable.comp (measurable_cycleAdditiveLimit k f hf_cont))]
    refine Measure.map_congr (ae_of_all _ fun μ ↦ ?_)
    simp [Real.coe_toNNReal _ (cycleAdditiveLimit_nonneg hf_cont hf_nonneg μ)]
  rw [hmap₁, hmap₂, hν_eq]

/-- Convergence in distribution of `cycleAdditiveStat n k f` to any nonnegative random variable `S`
sharing the limiting Poisson Laplace transform. -/
theorem tendstoInDistribution_cycleAdditiveStat_of_laplace_eq {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (k : ℕ) (f : (m : ℕ) → CycleLevel m → ℝ)
    (hf_cont : ∀ m ∈ Finset.Icc 1 k, Continuous (f m))
    (hf_nonneg : ∀ m ∈ Finset.Icc 1 k, ∀ u, 0 ≤ f m u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS_meas : AEMeasurable S P) (hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S ω)
    (hS_lap : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (-t * S ω) ∂P =
        Real.exp (- ∑ m ∈ Finset.Icc 1 k, (θ m : ℝ) *
          ∫ x in cycleLevelSet m, (1 - Real.exp (-t * cycleLevelExtend (f m) x)) ∂volume)) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        cycleAdditiveStat n.1 k f σ)
      (Filter.comap Subtype.val atTop) S
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1)))) P where
  forall_aemeasurable :=
    (tendstoInDistribution_cycleAdditiveStat hθ k f hf_cont).forall_aemeasurable
  aemeasurable_limit := hS_meas
  tendsto := by
    have hlaw := (hasLaw_of_laplace_eq_cycleAdditiveLimit θ k f hf_cont hf_nonneg hS_meas
      hS_nonneg hS_lap).map_eq
    have hlim_eq : (⟨P.map S, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
          (cycleAdditiveLimit k f hf_cont), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hlaw
    rw [hlim_eq]
    exact (tendstoInDistribution_cycleAdditiveStat hθ k f hf_cont).tendsto

end AdditiveStatistics

section CycleElementSums

/-- Sum $S_n^{(k)}$ of all 1-based elements $(i + 1) \in \{1, \dots, n\}$ lying in $k$-cycles of
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n)$. -/
def cycleElemSum (n k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ.cycleLength i = k), (i.val + 1)

/-- Definitional unfolding of `cycleElemSum`. -/
theorem cycleElemSum_def (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleElemSum n k σ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ.cycleLength i = k), (i.val + 1) := rfl

/-- On `Fin 0`, `cycleElemSum` vanishes. -/
@[simp]
theorem cycleElemSum_zero (k : ℕ) (σ : Equiv.Perm (Fin 0)) : cycleElemSum 0 k σ = 0 := by
  simp [cycleElemSum_def]

/-- Rewriting `cycleElemSum n k σ` as a double sum over canonical $k$-cycle tuples ($0 < k$). -/
theorem cycleElemSum_eq_sum_canonCycleTuples (n : ℕ) {k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) :
    cycleElemSum n k σ =
      ∑ c ∈ (canonCycleTuples σ hk).attach, ∑ a : Fin k, ((c.1 a).val + 1) := by
  classical
  rw [cycleElemSum_def]
  have hattach : (∑ c ∈ (canonCycleTuples σ hk).attach, ∑ a : Fin k, ((c.1 a).val + 1)) =
      ∑ p : Σ c : {c // c ∈ canonCycleTuples σ hk}, Fin k, ((p.1.1 p.2).val + 1) := by
    rw [Fintype.sum_sigma, Finset.univ_eq_attach]
  rw [hattach]
  refine (Finset.sum_bij (s := Finset.univ)
    (t := Finset.univ.filter (fun i : Fin n ↦ σ.cycleLength i = k))
    (fun p _ ↦ p.1.1 p.2) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ hp ↦ ?_) (fun i hi ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  · have hcan := ((mem_canonCycleTuples_iff σ hk p.1.1).mp p.1.2).1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← σ.card_cycleOrbit (p.1.1 p.2), ← hcan.image_eq_cycleOrbit p.2,
      Finset.card_image_of_injective _ hcan.1, Finset.card_univ, Fintype.card_fin]
  · have hcan₁ := (mem_canonCycleTuples_iff σ hk p₁.1.1).mp p₁.1.2
    have hcan₂ := (mem_canonCycleTuples_iff σ hk p₂.1.1).mp p₂.1.2
    rcases eq_or_ne p₁.1 p₂.1 with hc | hc
    · obtain ⟨c₁, h1⟩ := p₁
      obtain ⟨c₂, h2⟩ := p₂
      dsimp only at hc hp ⊢
      subst hc
      congr 1
      exact hcan₁.1.1 hp
    · have hne : (⟨k, p₁.1.1⟩ : Σ m, Fin m → Fin n) ≠ ⟨k, p₂.1.1⟩ := by
        intro heq
        have hc' : p₁.1.1 = p₂.1.1 := by simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
        exact hc (Subtype.ext hc')
      exact False.elim (Set.disjoint_left.mp (hcan₁.disjoint_of_ne hcan₂ hne) ⟨p₁.2, rfl⟩
        ⟨p₂.2, hp.symm⟩)
  · have hi_len : σ.cycleLength i = k := (Finset.mem_filter.mp hi).2
    let o := σ.cycleOrbit i
    have ho_ne : o.Nonempty := ⟨i, σ.self_mem_cycleOrbit i⟩
    let x₀ : Fin n := o.min' ho_ne
    have hx₀_same : σ.SameCycle i x₀ := Equiv.Perm.mem_cycleOrbit_iff.mp (o.min'_mem ho_ne)
    have hx₀_len : σ.cycleLength x₀ = k := hx₀_same.cycleLength_eq.symm.trans hi_len
    have hx₀_per : (σ ^ k) x₀ = x₀ := hx₀_len ▸ Equiv.Perm.pow_cycleLength_apply σ x₀
    let tup : Fin k → Fin n := fun a ↦ (σ ^ a.val) x₀
    have htup_can : IsCanonCycleTuple σ hk tup := by
      refine ⟨⟨fun a₁ a₂ ha ↦ ?_, fun a ↦ ?_⟩, fun a ↦ ?_⟩
      · by_contra hne
        wlog hlt : a₁.val < a₂.val generalizing a₁ a₂
        · exact this a₂ a₁ ha.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
        have hfix : (σ ^ (a₂.val - a₁.val)) x₀ = x₀ :=
          (σ ^ a₁.val).injective (by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]; exact ha.symm)
        have hdvd := (Equiv.Perm.pow_apply_eq_self_iff_cycleLength_dvd σ x₀ _).mp hfix
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
        have ha2 := a₂.isLt
        omega
      · change σ ((σ ^ a.val) x₀) = (σ ^ ((a.val + 1) % k)) x₀
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hlast : a.val + 1 = k
        · rw [hlast, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hx₀_per]
        · rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
      · refine o.min'_le _ ?_
        have hmem : (σ ^ a.val) x₀ ∈ σ.cycleOrbit x₀ :=
          Equiv.Perm.mem_cycleOrbit_iff.mpr ⟨a.val, rfl⟩
        rwa [Equiv.Perm.cycleOrbit_eq_iff_sameCycle.mpr hx₀_same.symm] at hmem
    have htup_mem : tup ∈ canonCycleTuples σ hk := (mem_canonCycleTuples_iff σ hk tup).mpr htup_can
    obtain ⟨m, -, hm⟩ := hx₀_same.symm.exists_pow_eq''
    let a : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hm_eq : (σ ^ (m % k)) x₀ = (σ ^ m) x₀ := by
      conv_rhs => rw [← Nat.mod_add_div m k, pow_add, Equiv.Perm.mul_apply, pow_mul,
        Function.IsFixedPt.perm_pow hx₀_per (m / k)]
    exact ⟨⟨⟨tup, htup_mem⟩, a⟩, Finset.mem_univ _, hm_eq.trans hm.2⟩

/-- Coordinate-sum test function $f_k(\boldsymbol{x}) = \sum_{a=1}^k x_a$ on level $k$ and `0` on
all other levels. -/
def cycleSumCoord (k m : ℕ) (u : CycleLevel m) : ℝ :=
  if m = k then ∑ a : Fin m, u.1 a else 0

/-- Definitional unfolding of `cycleSumCoord`. -/
theorem cycleSumCoord_def (k m : ℕ) (u : CycleLevel m) :
    cycleSumCoord k m u = if m = k then ∑ a : Fin m, u.1 a else 0 := rfl

/-- On level `k`, `cycleSumCoord k k u` equals `∑ a : Fin k, u.1 a`. -/
@[simp]
theorem cycleSumCoord_self (k : ℕ) (u : CycleLevel k) :
    cycleSumCoord k k u = ∑ a : Fin k, u.1 a := by
  rw [cycleSumCoord_def, ite_eq_left rfl]

/-- Off level `k`, `cycleSumCoord k m u` vanishes. -/
theorem cycleSumCoord_of_ne {k m : ℕ} (h : m ≠ k) (u : CycleLevel m) :
    cycleSumCoord k m u = 0 := by
  rw [cycleSumCoord_def, ite_eq_right h]

/-- `cycleSumCoord k m` is continuous on `CycleLevel m`. -/
@[fun_prop]
theorem continuous_cycleSumCoord (k m : ℕ) : Continuous (cycleSumCoord k m) := by
  by_cases h : m = k
  · subst h
    rw [show cycleSumCoord m m = fun u : CycleLevel m ↦ ∑ a : Fin m, u.1 a from
      funext (cycleSumCoord_self m)]
    fun_prop
  · rw [show cycleSumCoord k m = fun _ : CycleLevel m ↦ (0 : ℝ) from
      funext (cycleSumCoord_of_ne h)]
    exact continuous_const

/-- `cycleSumCoord k m` is nonnegative on `CycleLevel m`. -/
theorem cycleSumCoord_nonneg (k m : ℕ) (u : CycleLevel m) : 0 ≤ cycleSumCoord k m u := by
  by_cases h : m = k
  · subst h
    rw [cycleSumCoord_self]
    by_cases hm0 : 0 < m
    · exact Finset.sum_nonneg fun a _ ↦ ((mem_cycleLevelSet_iff hm0 u.1).mp u.2).1 a |>.1
    · have : m = 0 := by omega
      subst this
      simp
  · rw [cycleSumCoord_of_ne h]

/-- Limiting random variable $S^{(k)} = \int_{\mathbb{X}} f_k\,d\mu$ for the normalized sum of
elements in $k$-cycles, where $f_k(\boldsymbol{x}) = \sum_{a=1}^k x_a$ on $\mathbb{X}_k$ and `0`
elsewhere. -/
def cycleSumLimit (k : ℕ) (μ : LocallyFiniteMeasure CycleSpace) : ℝ :=
  cycleAdditiveLimit k (cycleSumCoord k) (fun m _ ↦ continuous_cycleSumCoord k m) μ

/-- Definitional unfolding of `cycleSumLimit`. -/
theorem cycleSumLimit_def (k : ℕ) (μ : LocallyFiniteMeasure CycleSpace) :
    cycleSumLimit k μ =
      cycleAdditiveLimit k (cycleSumCoord k) (fun m _ ↦ continuous_cycleSumCoord k m) μ := rfl

/-- `cycleSumLimit k` is vaguely continuous on `LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop]
theorem continuous_cycleSumLimit (k : ℕ) : Continuous (cycleSumLimit k) :=
  continuous_cycleAdditiveLimit k (cycleSumCoord k) (fun m _ ↦ continuous_cycleSumCoord k m)

/-- `cycleSumLimit k` is Borel measurable on `LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop]
theorem measurable_cycleSumLimit (k : ℕ) : Measurable (cycleSumLimit k) :=
  (continuous_cycleSumLimit k).measurable

/-- Nonnegativity of `cycleSumLimit k`. -/
theorem cycleSumLimit_nonneg (k : ℕ) (μ : LocallyFiniteMeasure CycleSpace) :
    0 ≤ cycleSumLimit k μ :=
  cycleAdditiveLimit_nonneg (fun m _ ↦ continuous_cycleSumCoord k m)
    (fun m _ ↦ cycleSumCoord_nonneg k m) μ

private lemma cycleElemSum_div_eq_cycleAdditiveStat (n : ℕ) {k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) :
    (cycleElemSum n k σ : ℝ) / (n : ℝ) = cycleAdditiveStat n k (cycleSumCoord k) σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [cycleAdditiveStat_def, dite_eq_left hn]
    have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
    rw [Finset.sum_eq_single ⟨k, hk_mem⟩]
    · simp only [cycleSumCoord, ↓reduceIte, normCyclePoint_apply]
      have hdiv : (∑ c ∈ (canonCycleTuples σ hk).attach,
            ∑ a : Fin k, (((c.1 a).val + 1 : ℕ) : ℝ) / (n : ℝ)) =
          ((∑ c ∈ (canonCycleTuples σ hk).attach, ∑ a : Fin k, ((c.1 a).val + 1) : ℕ) : ℝ) /
            (n : ℝ) := by
        simp_rw [← Finset.sum_div, Nat.cast_sum]
      rw [hdiv, ← cycleElemSum_eq_sum_canonCycleTuples n hk σ]
    · intro m _ hmk
      have hne : m.1 ≠ k := fun h ↦ hmk (Subtype.ext h)
      simp [cycleSumCoord, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_attach _ _))

/-- Distributional limit for normalized $k$-cycle element sums: for `0 < k`,
$S_n^{(k)} / n \xrightarrow{d} S^{(k)}$ along positive normalizations
`0 < cycleWeightNorm θ n`. -/
theorem tendstoInDistribution_cycleElemSum_div {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        (cycleElemSum n.1 k σ : ℝ) / (n.1 : ℝ))
      (Filter.comap Subtype.val atTop)
      (cycleSumLimit k)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hadd := tendstoInDistribution_cycleAdditiveStat hθ k (cycleSumCoord k)
    (fun m _ ↦ continuous_cycleSumCoord k m)
  have heq : (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
      cycleAdditiveStat n.1 k (cycleSumCoord k) σ) =
      fun n σ ↦ (cycleElemSum n.1 k σ : ℝ) / (n.1 : ℝ) := by
    ext n σ
    exact (cycleElemSum_div_eq_cycleAdditiveStat n.1 hk σ).symm
  have hlim : cycleAdditiveLimit k (cycleSumCoord k) (fun m _ ↦ continuous_cycleSumCoord k m) =
      cycleSumLimit k := funext fun μ ↦ (cycleSumLimit_def k μ).symm
  simpa only [heq, hlim] using hadd

/-- Direct $\mathbb{N}$-indexed distributional limit for $S_n^{(k)} / n$ when every
normalization `cycleWeightNorm θ n` is strictly positive. -/
theorem tendstoInDistribution_cycleElemSum_div_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun σ : Equiv.Perm (Fin n) ↦ (cycleElemSum n k σ : ℝ) / (n : ℝ))
      atTop
      (cycleSumLimit k)
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleElemSum_div hθ hk).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

private lemma isCompact_unitCube_euclidean (k : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ j : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) ⁻¹' Set.Icc 0 1 by ext x; simp]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt k, fun x hx ↦ ?_⟩
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin k, ‖x j‖ ^ (2 : ℕ)
        = ∑ j : Fin k, |x j| ^ (2 : ℕ) := Finset.sum_congr rfl fun j _ ↦ by simp
      _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hj := hx j
          rw [abs_of_nonneg hj.1]
          nlinarith [hj.1, hj.2]
      _ = k := by simp

private lemma volume_restrict_unitCube_eq_pi_uniformMeasure (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) =
      Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1 := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hinter : Set.univ.pi s ∩ (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) =
      Set.univ.pi fun i : Fin k ↦ s i ∩ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, (h2 i).1, (h2 i).2⟩,
      fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ ⟨(h i).2.1, (h i).2.2⟩⟩⟩
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  exact measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc.symm)

private lemma exp_neg_sum_cycleSumCoord_eq (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (- ∑ m ∈ Finset.Icc 1 k, (θ m : ℝ) *
        ∫ x in cycleLevelSet m,
          (1 - Real.exp (-t * cycleLevelExtend (cycleSumCoord k m) x)) ∂volume) =
      Real.exp (((θ k : ℝ) / (k : ℝ)) * (((1 - Real.exp (-t)) / t) ^ k - 1)) := by
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  have hsum : (∑ m ∈ Finset.Icc 1 k, (θ m : ℝ) * ∫ x in cycleLevelSet m,
        (1 - Real.exp (-t * cycleLevelExtend (cycleSumCoord k m) x)) ∂volume) =
      (θ k : ℝ) * ∫ x in cycleLevelSet k, (1 - Real.exp (-t * ∑ a : Fin k, x a)) ∂volume := by
    rw [Finset.sum_eq_single k]
    · congr 1
      refine setIntegral_congr_fun (measurableSet_cycleLevelSet k) fun x hx ↦ ?_
      simp [hx, cycleSumCoord]
    · intro m _ hmk
      have hzero : ∀ x ∈ cycleLevelSet m,
          1 - Real.exp (-t * cycleLevelExtend (cycleSumCoord k m) x) = 0 := fun x hx ↦ by
        simp [hx, cycleSumCoord, hmk]
      rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot hk_mem)
  rw [hsum]
  let g : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ 1 - Real.exp (-t * ∑ a : Fin k, x a)
  let cubeE : Set (EuclideanSpace ℝ (Fin k)) :=
    {x : EuclideanSpace ℝ (Fin k) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}
  have hg_cont : Continuous g := by fun_prop
  have hg_symm (j : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
      g (WithLp.toLp 2 (WithLp.ofLp x ∘ Equiv.swap ⟨0, hk⟩ j)) = g x := by
    dsimp only [g]
    congr 3
    exact Fintype.sum_equiv (Equiv.swap ⟨0, hk⟩ j) _ _ fun _ ↦ rfl
  have hg_int : IntegrableOn g cubeE volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_unitCube_euclidean k)
  rw [setIntegral_cycleLevelSet_of_permInvariant hk g hg_symm hg_int]
  let eLp : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  have heLp_symm : MeasurePreserving eLp.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let cubePi : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have hcube_eq : cubeE = eLp.symm ⁻¹' cubePi := by
    ext x
    simp only [cubeE, cubePi, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    rfl
  have hcube_int : ∫ x in cubeE, g x ∂volume =
      ∫ x in cubePi, (1 - Real.exp (-t * ∑ a : Fin k, x a)) ∂(volume : Measure (Fin k → ℝ)) := by
    rw [hcube_eq]
    have hcomp := heLp_symm.setIntegral_preimage_emb eLp.symm.measurableEmbedding
      (fun x : Fin k → ℝ ↦ 1 - Real.exp (-t * ∑ a : Fin k, x a)) cubePi
    simpa [g, eLp] using hcomp
  rw [hcube_int, volume_restrict_unitCube_eq_pi_uniformMeasure]
  let Ppi : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1
  have hsum_law : Ppi.map (fun x : Fin k → ℝ ↦ ∑ a : Fin k, x a) = irwinHallMeasure k := by
    simpa only [Fintype.card_fin] using map_sum_pi_uniformMeasure_zero_one (ι := Fin k)
  have hexp_int : Integrable (fun x : Fin k → ℝ ↦ Real.exp (-t * ∑ a : Fin k, x a)) Ppi := by
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 ?_
    have hcoord (a : Fin k) : ∀ᵐ x ∂Ppi, x a ∈ Set.Ioc (0 : ℝ) 1 :=
      (measurePreserving_eval (fun _ : Fin k ↦ uniformMeasure 0 1) a).quasiMeasurePreserving.ae
        ae_mem_Ioc_uniformMeasure
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    have hsum_nn : 0 ≤ ∑ a : Fin k, x a := Finset.sum_nonneg fun a _ ↦ (hx a).1.le
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hsum_nn
  have hpi_eval :
      ∫ x, (1 - Real.exp (-t * ∑ a : Fin k, x a)) ∂Ppi = 1 - ((1 - Real.exp (-t)) / t) ^ k := by
    rw [integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul]
    congr 1
    have hmap : ∫ x, Real.exp (-t * ∑ a : Fin k, x a) ∂Ppi =
        ∫ y, Real.exp (-t * y) ∂(irwinHallMeasure k) := by
      rw [← hsum_law, integral_map (by fun_prop) (by fun_prop)]
    rw [hmap]
    change mgf id (irwinHallMeasure k) (-t) = ((1 - Real.exp (-t)) / t) ^ k
    rw [mgf_id_irwinHallMeasure k (neg_ne_zero.mpr ht.ne')]
    congr 1
    field_simp [ht.ne']
    ring
  rw [hpi_eval]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk0]
  ring

/-- Laplace transform of `cycleSumLimit k`: for `0 < k` and `0 < t`,
$\mathbb{E}\exp(-t S^{(k)}) = \exp\bigl(\frac{\theta_k}{k}(((1 - e^{-t})/t)^k - 1)\bigr)$. -/
theorem integral_exp_neg_cycleSumLimit (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) :
    ∫ μ, Real.exp (-t * cycleSumLimit k μ)
        ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) =
      Real.exp (((θ k : ℝ) / (k : ℝ)) * (((1 - Real.exp (-t)) / t) ^ k - 1)) := by
  have hlim : cycleSumLimit k = cycleAdditiveLimit k (cycleSumCoord k)
      (fun m _ ↦ continuous_cycleSumCoord k m) := funext fun μ ↦ cycleSumLimit_def k μ
  rw [hlim, integral_exp_neg_cycleAdditiveLimit θ k (cycleSumCoord k)
    (fun m _ ↦ continuous_cycleSumCoord k m) (fun m _ ↦ cycleSumCoord_nonneg k m) ht.le]
  exact exp_neg_sum_cycleSumCoord_eq θ hk ht

/-- Laplace uniqueness characterization for `cycleSumLimit k`: any nonnegative random variable `S`
whose Laplace transform matches $\exp\bigl(\frac{\theta_k}{k}(((1 - e^{-t})/t)^k - 1)\bigr)$ for all
`0 < t` has the same law as `cycleSumLimit k` under `cyclePoissonLaw θ`. -/
theorem hasLaw_of_laplace_eq_cycleSumLimit (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS_meas : AEMeasurable S P) (hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S ω)
    (hS_lap : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (-t * S ω) ∂P =
        Real.exp (((θ k : ℝ) / (k : ℝ)) * (((1 - Real.exp (-t)) / t) ^ k - 1))) :
    HasLaw S ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
      (cycleSumLimit k)) P := by
  have hS_lap' : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (-t * S ω) ∂P =
        Real.exp (- ∑ m ∈ Finset.Icc 1 k, (θ m : ℝ) *
          ∫ x in cycleLevelSet m,
            (1 - Real.exp (-t * cycleLevelExtend (cycleSumCoord k m) x)) ∂volume) :=
    fun t ht ↦ (hS_lap t ht).trans (exp_neg_sum_cycleSumCoord_eq θ hk ht).symm
  exact hasLaw_of_laplace_eq_cycleAdditiveLimit θ k (cycleSumCoord k)
    (fun m _ ↦ continuous_cycleSumCoord k m) (fun m _ ↦ cycleSumCoord_nonneg k m)
    hS_meas hS_nonneg hS_lap'

/-- Convergence in distribution $S_n^{(k)} / n \xrightarrow{d} S$ to any nonnegative random
variable `S` having Laplace transform
$\exp\bigl(\frac{\theta_k}{k}(((1 - e^{-t})/t)^k - 1)\bigr)$. -/
theorem tendstoInDistribution_cycleElemSum_div_of_laplace_eq {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 0 < k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS_meas : AEMeasurable S P) (hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S ω)
    (hS_lap : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (-t * S ω) ∂P =
        Real.exp (((θ k : ℝ) / (k : ℝ)) * (((1 - Real.exp (-t)) / t) ^ k - 1))) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1)) ↦
        (cycleElemSum n.1 k σ : ℝ) / (n.1 : ℝ))
      (Filter.comap Subtype.val atTop) S
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1)))) P where
  forall_aemeasurable := (tendstoInDistribution_cycleElemSum_div hθ hk).forall_aemeasurable
  aemeasurable_limit := hS_meas
  tendsto := by
    have hlaw := (hasLaw_of_laplace_eq_cycleSumLimit θ hk hS_meas hS_nonneg hS_lap).map_eq
    have hlim_eq : (⟨P.map S, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map
          (cycleSumLimit k), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hlaw
    rw [hlim_eq]
    exact (tendstoInDistribution_cycleElemSum_div hθ hk).tendsto

private lemma ae_nonneg_compoundPoissonMeasure_uniform (r : ℝ≥0) :
    ∀ᵐ x ∂compoundPoissonMeasure r (uniformMeasure 0 1), 0 ≤ x := by
  rw [ae_iff]
  have hneg : {x : ℝ | ¬ 0 ≤ x} = Set.Iio (0 : ℝ) := by ext x; simp
  rw [hneg, compoundPoissonMeasure_apply_eq_tsum]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have hzero : (uniformMeasure 0 1).convolutionPower n (Set.Iio 0) = 0 := by
    rw [← irwinHallMeasure_def]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_mem_Icc_irwinHallMeasure n))
    intro hmem
    exact (not_le_of_gt hx) hmem.1
  rw [hzero, mul_zero]

/-- Compound Poisson law of `cycleSumLimit 1`: for `k = 1`, `cycleSumLimit 1` under
`cyclePoissonLaw θ` has law `compoundPoissonMeasure (θ 1) (uniformMeasure 0 1)`. -/
theorem map_cycleSumLimit_one_eq_compoundPoissonMeasure (θ : ℕ → ℝ≥0) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map (cycleSumLimit 1) =
      compoundPoissonMeasure (θ 1) (uniformMeasure 0 1) := by
  have hcp_lap : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (-t * id ω) ∂compoundPoissonMeasure (θ 1) (uniformMeasure 0 1) =
        Real.exp (((θ 1 : ℝ) / ((1 : ℕ) : ℝ)) * (((1 - Real.exp (-t)) / t) ^ 1 - 1)) := by
    intro t ht
    have ht_mem : -t ∈ integrableExpSet (AddMonoidHom.id ℝ)
        (compoundPoissonMeasure (θ 1) (uniformMeasure 0 1)) := by
      rw [integrableExpSet_compoundPoissonMeasure (θ 1) measurable_id]
      split_ifs
      · exact Set.mem_univ _
      · exact integrableExpSet_id_uniformMeasure ▸ Set.mem_univ _
    have hmgf := mgf_compoundPoissonMeasure (θ 1) measurable_id ht_mem
    change ∫ x, Real.exp (-t * x) ∂compoundPoissonMeasure (θ 1) (uniformMeasure 0 1) = _
    rw [show (∫ x, Real.exp (-t * x) ∂compoundPoissonMeasure (θ 1) (uniformMeasure 0 1)) =
        mgf (AddMonoidHom.id ℝ) (compoundPoissonMeasure (θ 1) (uniformMeasure 0 1)) (-t) from rfl,
      hmgf]
    congr 1
    change (θ 1 : ℝ) * (mgf id (uniformMeasure 0 1) (-t) - 1) = _
    rw [mgf_id_uniformMeasure zero_lt_one (neg_ne_zero.mpr ht.ne')]
    simp only [mul_zero, Real.exp_zero, sub_zero, mul_one, pow_one, Nat.cast_one, div_one]
    field_simp [ht.ne']
    ring
  have hlaw := hasLaw_of_laplace_eq_cycleSumLimit θ zero_lt_one aemeasurable_id
    (ae_nonneg_compoundPoissonMeasure_uniform (θ 1)) hcp_lap
  simpa using hlaw.map_eq.symm

private lemma cdf_convolutionPower_uniform_zero_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cdf ((uniformMeasure 0 1).convolutionPower n) x =
      ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
        ((-1 : ℝ) ^ j * (n.choose j : ℝ) / (n.factorial : ℝ)) * (x - j) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Measure.convolutionPower_zero, cdf_eq_real, Measure.real,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
    simp only [Set.mem_Iic, hx, ↓reduceIte, Pi.one_apply, ENNReal.toReal_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos _)))
  · rw [← irwinHallMeasure_def, cdf_irwinHallMeasure_eq hn x, Finset.sum_div]
    let termMax (j : ℕ) : ℝ :=
      ((-1 : ℝ) ^ j * (n.choose j : ℝ) / (n.factorial : ℝ)) * max (x - j) 0 ^ n
    have hlhs : (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * max (x - j) 0 ^ n / (n.factorial : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), termMax j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [termMax]
      ring
    rw [hlhs]
    have h1 : ∑ j ∈ Finset.range (n + 1), termMax j =
        ∑ j ∈ Finset.range (max n ⌊x⌋₊ + 1), termMax j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_
      have hj_gt : n < j := by
        rw [Finset.mem_range] at hj_not
        omega
      simp [termMax, Nat.choose_eq_zero_of_lt hj_gt]
    have h2 : ∑ j ∈ Finset.range (max n ⌊x⌋₊ + 1), termMax j =
        ∑ j ∈ Finset.range (⌊x⌋₊ + 1), termMax j := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_).symm
      have hj_gt : ⌊x⌋₊ < j := by
        rw [Finset.mem_range] at hj_not
        omega
      have hx_lt : x < (j : ℝ) := Nat.lt_of_floor_lt hj_gt
      have hmax0 : max (x - (j : ℝ)) 0 = 0 := max_eq_right (by linarith)
      simp [termMax, hmax0, zero_pow hn.ne']
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ x :=
      (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp only [termMax]
    rw [max_eq_left (sub_nonneg.mpr hj_le)]

private lemma hasSum_bessel_term (r : ℝ) (hr : 0 ≤ r) (x : ℝ) (j : ℕ) (hj : (j : ℝ) ≤ x) :
    HasSum (fun n : ℕ ↦ (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
        (((-1 : ℝ) ^ j * (n.choose j : ℝ) / (n.factorial : ℝ)) * (x - j) ^ n))
      (Real.exp (-r) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        (r * (x - j)) ^ ((j : ℝ) / 2) * Real.besselI (j : ℝ) (2 * Real.sqrt (r * (x - j)))) := by
  let u : ℝ := r * (x - j)
  have hu : 0 ≤ u := mul_nonneg hr (sub_nonneg.mpr hj)
  have hinj : Function.Injective (fun m : ℕ ↦ j + m) := fun a b h ↦ by
    dsimp only at h
    omega
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hn_lt : n < j := by
      by_contra hle
      exact hn ⟨n - j, Nat.add_sub_of_le (not_lt.mp hle)⟩
    simp [Nat.choose_eq_zero_of_lt hn_lt]
  · have hbess := (Real.hasSum_besselI_natCast j (2 * Real.sqrt u)).mul_left
      (Real.exp (-r) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * u ^ ((j : ℝ) / 2))
    have hmul : (Real.exp (-r) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * u ^ ((j : ℝ) / 2)) *
        Real.besselI (j : ℝ) (2 * Real.sqrt u) =
        Real.exp (-r) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * u ^ ((j : ℝ) / 2) *
          Real.besselI (j : ℝ) (2 * Real.sqrt u) := by ring
    rw [hmul] at hbess
    refine hbess.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hch : ((j + m).choose j : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ) =
        ((j + m).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j m)
      rw [Nat.add_sub_cancel_left, mul_right_comm] at hnat
      exact_mod_cast hnat
    have hpow_u : u ^ ((j : ℝ) / 2) * (Real.sqrt u) ^ (2 * m + j) = u ^ (m + j) := by
      rcases eq_or_lt_of_le hu with hu0 | hu_pos
      · rw [← hu0]
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · simp [hm_pos.ne']
        · have hj2 : ((j : ℝ) / 2) ≠ 0 := by positivity
          have hmj : m + j ≠ 0 := by omega
          simp [Real.zero_rpow hj2, zero_pow hmj]
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) (2 * m + j),
          ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
        have hexp : (j : ℝ) / 2 + 1 / 2 * ((2 * m + j : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
    have h2 : 2 * Real.sqrt u / 2 = Real.sqrt u := by ring
    have hjm_f : ((j + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_f : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_f : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_j : m + j = j + m := add_comm m j
    rw [h2]
    calc (Real.exp (-r) * r ^ (j + m) / ((j + m).factorial : ℝ)) *
          (((-1 : ℝ) ^ j * ((j + m).choose j : ℝ) / ((j + m).factorial : ℝ)) *
            (x - j) ^ (j + m))
        = Real.exp (-r) * ((-1 : ℝ) ^ j * u ^ (m + j)) /
            ((j.factorial : ℝ) * (m.factorial : ℝ) * ((j + m).factorial : ℝ)) := by
          have hu_pow : u ^ (m + j) = r ^ (j + m) * (x - j) ^ (j + m) := by
            dsimp only [u]; rw [mul_pow, hm_j]
          rw [hu_pow, ← hch]
          field_simp [hjm_f, hj_f, hm_f]
      _ = Real.exp (-r) * ((-1 : ℝ) ^ j * (u ^ ((j : ℝ) / 2) * (Real.sqrt u) ^ (2 * m + j))) /
            ((j.factorial : ℝ) * (m.factorial : ℝ) * ((j + m).factorial : ℝ)) := by
          rw [hpow_u]
      _ = (Real.exp (-r) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * u ^ ((j : ℝ) / 2)) *
            ((Real.sqrt u) ^ (2 * m + j) / ((m.factorial : ℝ) * ((m + j).factorial : ℝ))) := by
          rw [hm_j]; ring

/-- Modified Bessel cumulative distribution function of `cycleSumLimit 1`: for `0 ≤ x`,
$\mathbb{P}\{S^{(1)} \le x\} = \mathrm{e}^{-\theta_1} \sum_{j=0}^{\lfloor x \rfloor}
\frac{(-1)^j}{j!} (\theta_1 (x - j))^{j/2} I_j(2\sqrt{\theta_1 (x - j)})$. -/
theorem cdf_cycleSumLimit_one (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map (cycleSumLimit 1)) x =
      Real.exp (-(θ 1 : ℝ)) *
        ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((θ 1 : ℝ) * (x - j)) ^ ((j : ℝ) / 2) *
            Real.besselI (j : ℝ) (2 * Real.sqrt ((θ 1 : ℝ) * (x - j))) := by
  rw [map_cycleSumLimit_one_eq_compoundPoissonMeasure]
  have hcp := hasSum_cdf_compoundPoissonMeasure (θ 1) (uniformMeasure 0 1) x
  have hcp_eq : HasSum (fun n : ℕ ↦
      ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
        (Real.exp (-(θ 1 : ℝ)) * (θ 1 : ℝ) ^ n / (n.factorial : ℝ)) *
          (((-1 : ℝ) ^ j * (n.choose j : ℝ) / (n.factorial : ℝ)) * (x - j) ^ n))
      (cdf (compoundPoissonMeasure (θ 1) (uniformMeasure 0 1)) x) := by
    refine hcp.congr_fun fun n ↦ ?_
    rw [cdf_convolutionPower_uniform_zero_one n hx, Finset.mul_sum]
  have hrhs_sum : HasSum (fun n : ℕ ↦
      ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
        (Real.exp (-(θ 1 : ℝ)) * (θ 1 : ℝ) ^ n / (n.factorial : ℝ)) *
          (((-1 : ℝ) ^ j * (n.choose j : ℝ) / (n.factorial : ℝ)) * (x - j) ^ n))
      (∑ j ∈ Finset.range (⌊x⌋₊ + 1),
        Real.exp (-(θ 1 : ℝ)) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
          ((θ 1 : ℝ) * (x - j)) ^ ((j : ℝ) / 2) *
          Real.besselI (j : ℝ) (2 * Real.sqrt ((θ 1 : ℝ) * (x - j)))) := by
    refine hasSum_sum fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ x :=
      (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact hasSum_bessel_term (θ 1 : ℝ) (NNReal.coe_nonneg _) x j hj_le
  rw [hcp_eq.unique hrhs_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `x < 0`, the CDF of `cycleSumLimit 1` under `cyclePoissonLaw θ` vanishes. -/
theorem cdf_cycleSumLimit_one_of_neg (θ : ℕ → ℝ≥0) {x : ℝ} (hx : x < 0) :
    cdf ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map (cycleSumLimit 1)) x =
      0 := by
  rw [cdf_eq_real, map_measureReal_apply (measurable_cycleSumLimit 1) measurableSet_Iic]
  have hemp : cycleSumLimit 1 ⁻¹' Set.Iic x = ∅ := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (cycleSumLimit_nonneg 1 μ)
  rw [hemp, measureReal_empty]

/-- Real-measure `Set.Iic x` modified Bessel formula for the pushforward of `cycleSumLimit 1` for
`0 ≤ x`. -/
theorem map_cycleSumLimit_one_real_Iic (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    ((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).map (cycleSumLimit 1)).real
        (Set.Iic x) =
      Real.exp (-(θ 1 : ℝ)) *
        ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((θ 1 : ℝ) * (x - j)) ^ ((j : ℝ) / 2) *
            Real.besselI (j : ℝ) (2 * Real.sqrt ((θ 1 : ℝ) * (x - j))) := by
  rw [← cdf_eq_real]
  exact cdf_cycleSumLimit_one θ hx

/-- Sample-space sublevel probability formula for `cycleSumLimit 1` for `0 ≤ x`. -/
theorem cyclePoissonLaw_real_cycleSumLimit_one_le (θ : ℕ → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)).real
        {μ | cycleSumLimit 1 μ ≤ x} =
      Real.exp (-(θ 1 : ℝ)) *
        ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((θ 1 : ℝ) * (x - j)) ^ ((j : ℝ) / 2) *
            Real.besselI (j : ℝ) (2 * Real.sqrt ((θ 1 : ℝ) * (x - j))) := by
  rw [← map_cycleSumLimit_one_real_Iic θ hx,
    map_measureReal_apply (measurable_cycleSumLimit 1) measurableSet_Iic]
  rfl

end CycleElementSums

section ConcreteModels

/-- Specialization of normalized $k$-cycle element-sum convergence to uniform random permutations
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem tendstoInDistribution_cycleElemSum_div_uniform {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun σ : Equiv.Perm (Fin n) ↦ (cycleElemSum n k σ : ℝ) / (n : ℝ))
      atTop
      (cycleSumLimit k)
      (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := (measurable_cycleSumLimit k).aemeasurable
  tendsto := by
    have h := (tendstoInDistribution_cycleElemSum_div_nat cycleWeightStable_const_one
      (fun n ↦ by simp) hk).tendsto
    simpa only [toMeasure_cycleWeightedProbMeasure, cycleWeightedMeasure_const_one]
      using h

/-- Specialization of normalized $k$-cycle element-sum convergence to Ewens random permutations
with parameter `0 < c`. -/
theorem tendstoInDistribution_cycleElemSum_div_ewens {c : ℝ≥0} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun σ : Equiv.Perm (Fin n) ↦ (cycleElemSum n k σ : ℝ) / (n : ℝ))
      atTop
      (cycleSumLimit k)
      (fun n ↦ (cycleWeightedProbMeasure (fun _ ↦ c) n
        ((cycleWeightStable_ewens hc).1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  tendstoInDistribution_cycleElemSum_div_nat (cycleWeightStable_ewens hc).2
    (cycleWeightStable_ewens hc).1 hk

/-- Specialization of the Laplace transform of `cycleSumLimit k` to uniform weights `θ _ = 1`. -/
theorem integral_exp_neg_cycleSumLimit_uniform {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    ∫ μ, Real.exp (-t * cycleSumLimit k μ)
        ∂(cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) =
      Real.exp ((1 / (k : ℝ)) * (((1 - Real.exp (-t)) / t) ^ k - 1)) := by
  simpa using integral_exp_neg_cycleSumLimit (fun _ ↦ 1) hk ht

/-- Specialization of the Laplace transform of `cycleSumLimit k` to Ewens weights `θ _ = c`. -/
theorem integral_exp_neg_cycleSumLimit_ewens (c : ℝ≥0) {k : ℕ} (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) :
    ∫ μ, Real.exp (-t * cycleSumLimit k μ)
        ∂(cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) =
      Real.exp (((c : ℝ) / (k : ℝ)) * (((1 - Real.exp (-t)) / t) ^ k - 1)) :=
  integral_exp_neg_cycleSumLimit (fun _ ↦ c) hk ht

/-- Specialization of the modified Bessel CDF of `cycleSumLimit 1` to uniform weights `θ _ = 1`. -/
theorem cdf_cycleSumLimit_one_uniform {x : ℝ} (hx : 0 ≤ x) :
    cdf ((cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)).map
        (cycleSumLimit 1)) x =
      Real.exp (-1) *
        ∑ j ∈ Finset.range (⌊x⌋₊ + 1),
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
            (x - j) ^ ((j : ℝ) / 2) *
            Real.besselI (j : ℝ) (2 * Real.sqrt (x - j)) := by
  simpa using cdf_cycleSumLimit_one (fun _ ↦ 1) hx

end ConcreteModels

end Papers.arxiv_2309_10721
