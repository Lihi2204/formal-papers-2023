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
public import Papers.arxiv_2309_10721.IntegerPointMeasure

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Level Restriction, Cycle-Count Vector Limit, and Level Integer Point Measures

Level-by-level restriction of cycle point processes from
$\mathbb{X} = \bigcup_{k=1}^\infty \mathbb{X}_k$ to $\mathbb{X}_k$ (Remark `\ref{rmk:restrict}`),
the multivariate Poisson limit for cycle-count vectors `\eqref{eq:limcounts}`, and the bridge from
single-level cycle point measures $\Psi_n^{(k)}$ and $\Psi^{(k)}$ to
`IntegerPointMeasure (CycleLevel k)`.

## Main declarations

- `CycleSpace.levelProj`, `CycleSpace.levelProj_levelEmbed`,
  `CycleSpace.levelEmbed_levelProj`, `restrictCycleLevel`,
  `liftCycleLevelFun`, `integral_restrictCycleLevel`,
  `continuous_restrictCycleLevel`,
  `measurable_restrictCycleLevel`: level projection and continuous level
  restriction.
- `iIndepFun_restrictCycleLevel_cyclePoissonLaw`,
  `isPoissonRandomMeasure_restrictCycleLevel`,
  `hasLaw_restrictCycleLevel_univ`,
  `tendsto_cycleLevelPointMeasure`,
  `tendstoInDistribution_cycleLevelPointMeasure`,
  `tendsto_cycleLevelPointMeasure_nat`,
  `tendstoInDistribution_cycleLevelPointMeasure_nat`: Remark `\ref{rmk:restrict}`.
- `tendstoInDistribution_cycleCount_pi`,
  `tendstoInDistribution_cycleCount_pi_nat`,
  `tendstoInDistribution_cycleCount_finset`,
  `tendstoInDistribution_cycleCount_fin`,
  `iIndepFun_cycleCount_cyclePoissonLaw`,
  `hasLaw_cycleCount_cyclePoissonLaw`,
  `hasLaw_cycleCount_pi_cyclePoissonLaw`: Eq. `\eqref{eq:limcounts}`.
- `cycleLevelIntPointMeasure`,
  `tendstoInDistribution_cycleLevelPointMeasure_integer`,
  `atomsList_cycleLevelIntPointMeasure`: specialization of
  `IntegerPointMeasure` to `CycleLevel k`.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):
- Remark `\ref{rmk:restrict}`: `restrictCycleLevel`,
  `iIndepFun_restrictCycleLevel_cyclePoissonLaw`,
  `isPoissonRandomMeasure_restrictCycleLevel`,
  `hasLaw_restrictCycleLevel_univ`,
  `tendsto_cycleLevelPointMeasure`,
  `tendstoInDistribution_cycleLevelPointMeasure`.
- Eq. `\eqref{eq:limcounts}`: `tendstoInDistribution_cycleCount_pi`,
  `tendstoInDistribution_cycleCount_pi_nat`,
  `tendstoInDistribution_cycleCount_finset`,
  `iIndepFun_cycleCount_cyclePoissonLaw`,
  `hasLaw_cycleCount_cyclePoissonLaw`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2309_10721

open scoped CycleDiscrete

section LevelRestriction

/-- Range of `CycleSpace.levelEmbed k hk` equals `CycleSpace.levelSet k`. -/
theorem CycleSpace.range_levelEmbed (k : ℕ) (hk : 0 < k) :
    Set.range (CycleSpace.levelEmbed k hk) = CycleSpace.levelSet k := by
  ext x; simp only [Set.mem_range, CycleSpace.mem_levelSet_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ CycleSpace.level_levelEmbed k hk u, fun hx ↦ ?_⟩
  rcases x with ⟨kx, hkx, cx, hcx⟩; dsimp only at hx; subst hx; exact ⟨⟨cx, hcx⟩, rfl⟩

/-- Canonical projection from `CycleSpace` onto `CycleLevel k`, returning `0` off level `k`. -/
def CycleSpace.levelProj (k : ℕ) (hk : 0 < k) (x : CycleSpace) : CycleLevel k :=
  if hx : x.level = k then
    ⟨WithLp.toLp 2 (fun j : Fin k ↦ x.coords (j.cast hx.symm)), by
      rw [mem_cycleLevelSet_iff hk]
      have hmem := (mem_cycleLevelSet_iff x.level_pos x.coords).mp x.mem_level
      refine ⟨fun j ↦ hmem.1 _, fun j ↦ ?_⟩
      change x.coords (Fin.cast hx.symm ⟨0, hk⟩) ≤ x.coords (j.cast hx.symm)
      rw [show Fin.cast hx.symm ⟨0, hk⟩ = ⟨0, x.level_pos⟩ from Fin.ext rfl]; exact hmem.2 _⟩
  else ⟨0, (mem_cycleLevelSet_iff hk 0).mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩⟩

/-- Definitional unfolding of `CycleSpace.levelProj`. -/
theorem CycleSpace.levelProj_def (k : ℕ) (hk : 0 < k) (x : CycleSpace) :
    CycleSpace.levelProj k hk x =
      if hx : x.level = k then
        ⟨WithLp.toLp 2 (fun j : Fin k ↦ x.coords (j.cast hx.symm)), by
          rw [mem_cycleLevelSet_iff hk]
          have hmem := (mem_cycleLevelSet_iff x.level_pos x.coords).mp x.mem_level
          refine ⟨fun j ↦ hmem.1 _, fun j ↦ ?_⟩
          change x.coords (Fin.cast hx.symm ⟨0, hk⟩) ≤ x.coords (j.cast hx.symm)
          rw [show Fin.cast hx.symm ⟨0, hk⟩ = ⟨0, x.level_pos⟩ from Fin.ext rfl]; exact hmem.2 _⟩
      else ⟨0, (mem_cycleLevelSet_iff hk 0).mpr
        ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩⟩ := rfl

/-- Projecting an embedded level-`k` point recovers the original point. -/
@[simp]
theorem CycleSpace.levelProj_levelEmbed (k : ℕ) (hk : 0 < k) (u : CycleLevel k) :
    CycleSpace.levelProj k hk (CycleSpace.levelEmbed k hk u) = u := by
  simp only [CycleSpace.levelProj, CycleSpace.level_levelEmbed, ↓reduceDIte]
  ext j; simp [CycleSpace.coords_levelEmbed]

/-- Re-embedding the level-`k` projection of a point in level `k` recovers that point. -/
theorem CycleSpace.levelEmbed_levelProj (k : ℕ) (hk : 0 < k) {x : CycleSpace}
    (hx : x.level = k) : CycleSpace.levelEmbed k hk (CycleSpace.levelProj k hk x) = x := by
  have h1 : (CycleSpace.levelEmbed k hk (CycleSpace.levelProj k hk x)).level = k :=
    CycleSpace.level_levelEmbed k hk _
  rw [CycleSpace.ext_iff]; refine ⟨h1.trans hx.symm, fun j ↦ ?_⟩
  simp only [CycleSpace.coords_levelEmbed, CycleSpace.levelProj, dite_eq_left hx]
  change x.coords (Fin.cast hx.symm (Fin.cast h1 j)) = x.coords (Fin.cast (h1.trans hx.symm) j)
  exact congrArg x.coords (Fin.ext rfl)

private lemma continuous_levelProj (k : ℕ) (hk : 0 < k) :
    Continuous (CycleSpace.levelProj k hk) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x.level = k
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ ?_⟩
    have hy_lev : y.level = k := by
      by_contra hne
      linarith [CycleSpace.one_le_dist_of_level_ne (hx ▸ hne), hy.trans_le (min_le_right ε 1)]
    have hdist : dist (CycleSpace.levelProj k hk y) (CycleSpace.levelProj k hk x) = dist y x := by
      rw [← (CycleSpace.isometry_levelEmbed k hk).dist_eq,
        CycleSpace.levelEmbed_levelProj k hk hy_lev, CycleSpace.levelEmbed_levelProj k hk hx]
    exact hdist ▸ hy.trans_le (min_le_left ε 1)
  · refine (continuousAt_const (y := ⟨0, (mem_cycleLevelSet_iff hk 0).mpr
        ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩⟩)).congr ?_
    filter_upwards [(CycleSpace.isClopen_levelSet k).isClosed.isOpen_compl.mem_nhds
      (by simpa [CycleSpace.mem_levelSet_iff] using hx)] with y hy
    simp [CycleSpace.levelProj, dite_eq_right (CycleSpace.mem_levelSet_iff.not.mp hy)]

/-- Pullback of a locally finite measure on `CycleSpace` along `CycleSpace.levelEmbed k hk` is
finite. -/
theorem isFiniteMeasure_comap_levelEmbed (k : ℕ) (hk : 0 < k)
    (μ : LocallyFiniteMeasure CycleSpace) :
    IsFiniteMeasure ((μ : Measure CycleSpace).comap (CycleSpace.levelEmbed k hk)) := ⟨by
  rw [(CycleSpace.measurableEmbedding_levelEmbed k hk).comap_apply, Set.image_univ,
    CycleSpace.range_levelEmbed k hk]
  exact (CycleSpace.isCompact_levelSet k).measure_lt_top⟩

/-- Restriction of a locally finite measure on `CycleSpace` to level $\mathbb{X}_k$
(`CycleLevel k`), defined by pulling back along `CycleSpace.levelEmbed k hk`. -/
def restrictCycleLevel (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    LocallyFiniteMeasure (CycleLevel k) :=
  ⟨(μ : Measure CycleSpace).comap (CycleSpace.levelEmbed k hk),
    (isFiniteMeasure_comap_levelEmbed k hk μ).toIsLocallyFiniteMeasure⟩

/-- Definitional unfolding of `restrictCycleLevel`. -/
theorem restrictCycleLevel_def (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace) :
    restrictCycleLevel k hk μ =
      ⟨(μ : Measure CycleSpace).comap (CycleSpace.levelEmbed k hk),
        (restrictCycleLevel k hk μ).2⟩ := rfl

/-- Restricted level-$k$ measures `restrictCycleLevel k hk μ` are finite. -/
instance instIsFiniteMeasureRestrictCycleLevel (k : ℕ) (hk : 0 < k)
    (μ : LocallyFiniteMeasure CycleSpace) :
    IsFiniteMeasure (restrictCycleLevel k hk μ : Measure (CycleLevel k)) :=
  isFiniteMeasure_comap_levelEmbed k hk μ

@[simp, grind =] theorem restrictCycleLevel_apply (k : ℕ) (hk : 0 < k)
    (μ : LocallyFiniteMeasure CycleSpace) (B : Set (CycleLevel k)) :
    (restrictCycleLevel k hk μ : Measure (CycleLevel k)) B =
      (μ : Measure CycleSpace) (CycleSpace.levelEmbed k hk '' B) :=
  (CycleSpace.measurableEmbedding_levelEmbed k hk).comap_apply (μ : Measure CycleSpace) B

/-- Total mass of `restrictCycleLevel k hk μ` equals `μ` applied to `CycleSpace.levelSet k`. -/
theorem restrictCycleLevel_univ (k : ℕ) (hk : 0 < k)
    (μ : LocallyFiniteMeasure CycleSpace) :
    (restrictCycleLevel k hk μ : Measure (CycleLevel k)) Set.univ =
      (μ : Measure CycleSpace) (CycleSpace.levelSet k) := by
  rw [restrictCycleLevel_apply, Set.image_univ, CycleSpace.range_levelEmbed k hk]

/-- Restricting the multi-level cycle point measure $\Psi_n$ to level $k$ yields $\Psi_n^{(k)}$. -/
theorem restrictCycleLevel_cyclePointMeasure (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    restrictCycleLevel k hk (cyclePointMeasure n σ) = cycleLevelPointMeasure n k hk σ := by
  classical
  ext B hB; rw [restrictCycleLevel_apply, cyclePointMeasure_apply n σ
    ((CycleSpace.measurableEmbedding_levelEmbed k hk).measurableSet_image.mpr hB),
    cycleLevelPointMeasure_apply n k hk σ hB]
  split_ifs with hn
  · have hzero {l : ℕ} (hl : 0 < l) (hlk : l ≠ k) : ((canonCycleTuples σ hl).attach.filter fun tup ↦
        normCycleSpace n hn hl tup.1 ((mem_canonCycleTuples_iff σ hl tup.1).mp tup.2).2 ∈
          CycleSpace.levelEmbed k hk '' B) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro tup _ ⟨u, -, hu_eq⟩
      have hlev := congrArg CycleSpace.level hu_eq
      rw [CycleSpace.level_levelEmbed, level_normCycleSpace] at hlev; exact hlk hlev.symm
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single ⟨k, Finset.mem_Icc.mpr ⟨hk, hkn⟩⟩]
      · refine congrArg Nat.cast (Finset.card_bij (fun tup _ ↦ tup) (fun tup htup ↦ ?_)
          (fun _ _ _ _ h ↦ h) (fun tup htup ↦ ⟨tup, ?_, rfl⟩))
        · obtain ⟨u, hu, hu_eq⟩ := by
            have := (Finset.mem_filter.mp htup).2; rwa [normCycleSpace_def] at this
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (CycleSpace.levelEmbed_injective k hk hu_eq) ▸ hu⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [normCycleSpace_def]; exact ⟨_, (Finset.mem_filter.mp htup).2, rfl⟩⟩
      · intro l _ hl; rw [hzero (Finset.mem_Icc.mp l.2).1 (fun h ↦ hl (Subtype.ext h)),
          Finset.card_empty, Nat.cast_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ _))
    · have hc0 : canonCycleTuples σ hk = ∅ := Finset.card_eq_zero.mp (by
        rw [card_canonCycleTuples σ hk,
          cycleCount_eq_zero_of_lt σ (by rw [Fintype.card_fin]; omega)])
      have hfilt0 : ((canonCycleTuples σ hk).attach.filter fun tup ↦
          normCyclePoint n hn hk tup.1 ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2 ∈ B) =
          ∅ := Finset.filter_eq_empty_iff.mpr fun tup _ ↦
        absurd tup.2 (Finset.eq_empty_iff_forall_notMem.mp hc0 tup.1)
      rw [hfilt0, Finset.card_empty, Nat.cast_zero]; exact Finset.sum_eq_zero fun l _ ↦ by
        rw [hzero (Finset.mem_Icc.mp l.2).1 (by have := (Finset.mem_Icc.mp l.2).2; omega),
          Finset.card_empty, Nat.cast_zero]
  · rfl

/-- Lift a compactly supported continuous function `f : C_c(CycleLevel k, ℝ)` to
`C_c(CycleSpace, ℝ)`, supported on `CycleSpace.levelSet k`. -/
def liftCycleLevelFun (k : ℕ) (hk : 0 < k) (f : C_c(CycleLevel k, ℝ)) : C_c(CycleSpace, ℝ) where
  toFun := fun x ↦ if x.level = k then f (CycleSpace.levelProj k hk x) else 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro x; by_cases hx : x.level = k
    · refine ((f.continuous.comp (continuous_levelProj k hk)).continuousAt).congr ?_
      filter_upwards [(CycleSpace.isClopen_levelSet k).isOpen.mem_nhds
        (CycleSpace.mem_levelSet_iff.mpr hx)] with y hy; simp [CycleSpace.mem_levelSet_iff.mp hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(CycleSpace.isClopen_levelSet k).isClosed.isOpen_compl.mem_nhds
        (by simpa [CycleSpace.mem_levelSet_iff] using hx)] with y hy
      simp [CycleSpace.mem_levelSet_iff.not.mp hy]
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (CycleSpace.isCompact_levelSet k) fun x hx ↦ by
      rw [Function.mem_support] at hx; rw [CycleSpace.mem_levelSet_iff]
      by_contra hne; exact hx (by simp [hne])

/-- Definitional unfolding of `liftCycleLevelFun`. -/
theorem liftCycleLevelFun_def (k : ℕ) (hk : 0 < k) (f : C_c(CycleLevel k, ℝ)) (x : CycleSpace) :
    liftCycleLevelFun k hk f x = if x.level = k then f (CycleSpace.levelProj k hk x) else 0 := rfl

@[simp] theorem liftCycleLevelFun_levelEmbed (k : ℕ) (hk : 0 < k) (f : C_c(CycleLevel k, ℝ))
    (u : CycleLevel k) : liftCycleLevelFun k hk f (CycleSpace.levelEmbed k hk u) = f u := by
  rw [liftCycleLevelFun_def, CycleSpace.level_levelEmbed, ite_eq_left rfl,
    CycleSpace.levelProj_levelEmbed]

/-- Outside level `k`, `liftCycleLevelFun k hk f` vanishes. -/
theorem liftCycleLevelFun_of_ne (k : ℕ) (hk : 0 < k) (f : C_c(CycleLevel k, ℝ)) {x : CycleSpace}
    (hx : x.level ≠ k) : liftCycleLevelFun k hk f x = 0 := by
  rw [liftCycleLevelFun_def, ite_eq_right hx]

/-- Topological support of `liftCycleLevelFun k hk f` is contained in `CycleSpace.levelSet k`. -/
theorem tsupport_liftCycleLevelFun_subset (k : ℕ) (hk : 0 < k) (f : C_c(CycleLevel k, ℝ)) :
    tsupport (liftCycleLevelFun k hk f) ⊆ CycleSpace.levelSet k := by
  refine closure_minimal (fun x hx ↦ ?_) (CycleSpace.isClopen_levelSet k).isClosed
  rw [Function.mem_support] at hx; rw [CycleSpace.mem_levelSet_iff]
  by_contra hne; exact hx (liftCycleLevelFun_of_ne k hk f hne)

/-- Integration identity for `restrictCycleLevel`: integrating `f : C_c(CycleLevel k, ℝ)` against
`restrictCycleLevel k hk μ` equals integrating `liftCycleLevelFun k hk f` against `μ`. -/
theorem integral_restrictCycleLevel (k : ℕ) (hk : 0 < k) (μ : LocallyFiniteMeasure CycleSpace)
    (f : C_c(CycleLevel k, ℝ)) :
    ∫ u, f u ∂(restrictCycleLevel k hk μ : Measure (CycleLevel k)) =
      ∫ x, liftCycleLevelFun k hk f x ∂(μ : Measure CycleSpace) := by
  let g : CycleSpace → ℝ := fun x ↦ liftCycleLevelFun k hk f x
  have hg : AEStronglyMeasurable g
      ((restrictCycleLevel k hk μ : Measure (CycleLevel k)).map (CycleSpace.levelEmbed k hk)) :=
    (liftCycleLevelFun k hk f).continuous.aestronglyMeasurable
  have heq : (f : CycleLevel k → ℝ) = fun u ↦ g (CycleSpace.levelEmbed k hk u) :=
    funext fun u ↦ (liftCycleLevelFun_levelEmbed k hk f u).symm
  rw [show ∫ u, f u ∂(restrictCycleLevel k hk μ : Measure (CycleLevel k)) =
      ∫ u, g (CycleSpace.levelEmbed k hk u) ∂(restrictCycleLevel k hk μ : Measure (CycleLevel k))
    from congrArg (fun h : CycleLevel k → ℝ ↦ ∫ u, h u ∂_) heq,
    (MeasureTheory.integral_map (CycleSpace.measurable_levelEmbed k hk).aemeasurable hg).symm]
  change ∫ x, g x ∂(((μ : Measure CycleSpace).comap (CycleSpace.levelEmbed k hk)).map
    (CycleSpace.levelEmbed k hk)) = _
  rw [(CycleSpace.measurableEmbedding_levelEmbed k hk).map_comap, CycleSpace.range_levelEmbed k hk]
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    liftCycleLevelFun_of_ne k hk f (CycleSpace.mem_levelSet_iff.not.mp hx)

/-- Level restriction `restrictCycleLevel k hk` is vaguely continuous on
`LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop] theorem continuous_restrictCycleLevel (k : ℕ) (hk : 0 < k) :
    Continuous (restrictCycleLevel k hk) := by
  rw [continuous_induced_rng, continuous_pi_iff]; intro f
  change Continuous (fun μ : LocallyFiniteMeasure CycleSpace ↦
    ∫ u, f u ∂(restrictCycleLevel k hk μ : Measure (CycleLevel k)))
  simp_rw [integral_restrictCycleLevel]
  exact LocallyFiniteMeasure.continuous_integral (liftCycleLevelFun k hk f)

/-- Level restriction `restrictCycleLevel k hk` is Borel measurable on
`LocallyFiniteMeasure CycleSpace`. -/
@[fun_prop] theorem measurable_restrictCycleLevel (k : ℕ) (hk : 0 < k) :
    Measurable (restrictCycleLevel k hk) := (continuous_restrictCycleLevel k hk).measurable

private lemma iIndepFun_restrictCycleLevel_gen {ι : Type*} (θ : ℕ → ℝ≥0) (l : ι → ℕ)
    (hl : ∀ i, 0 < l i) (hl_inj : Function.Injective l) :
    iIndepFun
      (fun (i : ι) (μ : LocallyFiniteMeasure CycleSpace) ↦ restrictCycleLevel (l i) (hl i) μ)
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hind := (isPoissonRandomMeasure_cyclePoissonLaw θ).iIndepFun_restrict
    (A := fun i : ι ↦ CycleSpace.levelSet (l i))
    (fun i ↦ (CycleSpace.isClopen_levelSet (l i)).isOpen.measurableSet)
    (fun i j hij ↦ CycleSpace.pairwise_disjoint_levelSet (hl_inj.ne hij))
  let Φ (i : ι) (ν : Measure CycleSpace) : LocallyFiniteMeasure (CycleLevel (l i)) :=
    Measure.toLocallyFiniteMeasure (CycleLevel (l i)) (ν.comap (CycleSpace.levelEmbed (l i) (hl i)))
  have hΦ_meas (i : ι) : Measurable (Φ i) := by
    refine (Measure.measurable_toLocallyFiniteMeasure (CycleLevel (l i))).comp
      (Measure.measurable_measure.mpr fun B hB ↦ ?_)
    have himg : MeasurableSet (CycleSpace.levelEmbed (l i) (hl i) '' B) :=
      (CycleSpace.measurableEmbedding_levelEmbed (l i) (hl i)).measurableSet_image.mpr hB
    rw [show (fun ν : Measure CycleSpace ↦ ν.comap (CycleSpace.levelEmbed (l i) (hl i)) B) =
        fun ν : Measure CycleSpace ↦ ν (CycleSpace.levelEmbed (l i) (hl i) '' B) from
      funext fun ν ↦ (CycleSpace.measurableEmbedding_levelEmbed (l i) (hl i)).comap_apply ν B]
    exact Measure.measurable_coe himg
  refine (hind.comp Φ hΦ_meas).congr fun i ↦ EventuallyEq.of_eq (funext fun μ ↦ ?_)
  dsimp only [Function.comp_apply, Φ]
  have heq : ((μ : Measure CycleSpace).restrict (CycleSpace.levelSet (l i))).comap
        (CycleSpace.levelEmbed (l i) (hl i)) =
      (restrictCycleLevel (l i) (hl i) μ : Measure (CycleLevel (l i))) := by
    ext B hB
    rw [(CycleSpace.measurableEmbedding_levelEmbed (l i) (hl i)).comap_apply,
      Measure.restrict_apply' (CycleSpace.isClopen_levelSet (l i)).isOpen.measurableSet,
      restrictCycleLevel_apply, Set.inter_eq_self_of_subset_left (by
        rintro _ ⟨u, _, rfl⟩
        exact CycleSpace.mem_levelSet_iff.mpr (CycleSpace.level_levelEmbed _ _ u))]
  rw [heq, Measure.toLocallyFiniteMeasure_of_isLocallyFiniteMeasure]; rfl

/-- Mutual independence across levels: the restricted point processes $\Psi^{(k)}$ ($k \ge 1$) are
mutually independent under `cyclePoissonLaw θ`. -/
theorem iIndepFun_restrictCycleLevel_cyclePoissonLaw (θ : ℕ → ℝ≥0) :
    iIndepFun (fun (k : ℕ) (μ : LocallyFiniteMeasure CycleSpace) ↦
        restrictCycleLevel (k + 1) (Nat.succ_pos k) μ)
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  iIndepFun_restrictCycleLevel_gen θ (· + 1) Nat.succ_pos (fun _ _ h ↦ Nat.succ.inj h)

/-- `ℕ+`-indexed mutual independence of the restricted point processes across positive levels under
`cyclePoissonLaw θ`. -/
theorem iIndepFun_restrictCycleLevel_pnat_cyclePoissonLaw (θ : ℕ → ℝ≥0) :
    iIndepFun (fun (k : ℕ+) (μ : LocallyFiniteMeasure CycleSpace) ↦ restrictCycleLevel k.1 k.2 μ)
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  iIndepFun_restrictCycleLevel_gen θ PNat.val (fun k ↦ k.2) Subtype.val_injective

private lemma preimage_levelProj_inter_levelSet {k : ℕ} (hk : 0 < k) (B : Set (CycleLevel k)) :
    CycleSpace.levelProj k hk ⁻¹' B ∩ CycleSpace.levelSet k = CycleSpace.levelEmbed k hk '' B := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, CycleSpace.mem_levelSet_iff, Set.mem_image]
  exact ⟨fun ⟨hxB, hxk⟩ ↦ ⟨CycleSpace.levelProj k hk x, hxB,
      CycleSpace.levelEmbed_levelProj k hk hxk⟩,
    fun ⟨u, huB, hu_eq⟩ ↦ hu_eq ▸ ⟨by simpa [CycleSpace.levelProj_levelEmbed] using huB,
      CycleSpace.level_levelEmbed k hk u⟩⟩

/-- Restricted Poisson law on $\mathbb{X}_k$: for `0 < k`, under `cyclePoissonLaw θ`,
`restrictCycleLevel k hk` is a homogeneous Poisson random measure on `CycleLevel k` with intensity
`(θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap Subtype.val)`. -/
theorem isPoissonRandomMeasure_restrictCycleLevel (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))
      (fun μ ↦ (restrictCycleLevel k hk μ : Measure (CycleLevel k)))
      ((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
        (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))) := by
  have hrm := ((isPoissonRandomMeasure_cyclePoissonLaw θ).restrict
    (CycleSpace.isClopen_levelSet k).isOpen.measurableSet).map
    (continuous_levelProj k hk).measurable
  have hmeas_eq : (fun μ : LocallyFiniteMeasure CycleSpace ↦
        ((μ : Measure CycleSpace).restrict (CycleSpace.levelSet k)).map
          (CycleSpace.levelProj k hk)) =
      fun μ ↦ (restrictCycleLevel k hk μ : Measure (CycleLevel k)) := by
    funext μ; ext B hB
    rw [Measure.map_apply (continuous_levelProj k hk).measurable hB,
      Measure.restrict_apply' (CycleSpace.isClopen_levelSet k).isOpen.measurableSet,
      restrictCycleLevel_apply, preimage_levelProj_inter_levelSet hk B]
  have hint_eq : ((cycleSpaceIntensity θ).restrict (CycleSpace.levelSet k)).map
        (CycleSpace.levelProj k hk) =
      (θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
        (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k))) := by
    ext B hB
    rw [Measure.map_apply (continuous_levelProj k hk).measurable hB,
      Measure.restrict_apply' (CycleSpace.isClopen_levelSet k).isOpen.measurableSet,
      smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply,
      preimage_levelProj_inter_levelSet hk B, cycleSpaceIntensity_apply θ
        ((CycleSpace.measurableEmbedding_levelEmbed k hk).measurableSet_image.mpr hB)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [tsum_eq_single m]
    · congr 2; ext x; simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨a, ⟨v, hvB, hv_eq⟩, ha_eq⟩ ↦
          ⟨a, CycleSpace.levelEmbed_injective (m + 1) hk hv_eq ▸ hvB, ha_eq⟩,
        fun ⟨a, ha, ha_eq⟩ ↦ ⟨a, ⟨a, ha, rfl⟩, ha_eq⟩⟩
    · intro j hj
      have hemp : CycleSpace.levelEmbed (j + 1) (Nat.succ_pos j) ⁻¹'
          (CycleSpace.levelEmbed (m + 1) hk '' B) = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, -, hv_eq⟩; have hlev := congrArg CycleSpace.level hv_eq
        rw [CycleSpace.level_levelEmbed, CycleSpace.level_levelEmbed] at hlev
        exact hj (Nat.succ.inj hlev.symm)
      simp [hemp]
  rwa [hmeas_eq, hint_eq] at hrm

private lemma cycleLevelIntensity_univ (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    ((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))) Set.univ =
      (θ k : ℝ≥0∞) / (k : ℝ≥0∞) := by
  rw [smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe (measurableSet_cycleLevelSet k)).comap_apply,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    volume_cycleLevelSet k hk, div_eq_mul_inv]

/-- Total count law on level `k`: under `cyclePoissonLaw θ`, the integer count
`⌊((restrictCycleLevel k hk μ : Measure (CycleLevel k)) Set.univ).toNNReal⌋₊` has law
`poissonMeasure (θ k / (k : ℝ≥0))`. -/
theorem hasLaw_restrictCycleLevel_univ (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    HasLaw (fun μ : LocallyFiniteMeasure CycleSpace ↦
        ⌊((restrictCycleLevel k hk μ : Measure (CycleLevel k)) Set.univ).toNNReal⌋₊)
      (poissonMeasure (θ k / (k : ℝ≥0)))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hfin : ((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))) Set.univ < ∞ := by
    rw [cycleLevelIntensity_univ θ hk]
    exact ENNReal.div_lt_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr hk.ne')
  have hlaw := (isPoissonRandomMeasure_restrictCycleLevel θ hk).hasLaw_natFloor
    MeasurableSet.univ hfin
  have hrate : (((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))) Set.univ).toNNReal =
      θ k / (k : ℝ≥0) := by rw [cycleLevelIntensity_univ θ hk, ENNReal.toNNReal_div]; simp
  rwa [hrate] at hlaw

/-- Vague convergence $\Psi_n^{(k)} \xrightarrow{vd} \Psi^{(k)}$: for each `0 < k`,
`cycleLevelPointMeasure n k hk` converges vaguely in distribution to the pushforward of
`cyclePoissonLaw θ` under `restrictCycleLevel k hk`. -/
theorem tendsto_cycleLevelPointMeasure {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : {m : ℕ // 0 < cycleWeightNorm θ m} ↦
        ProbabilityMeasure.map (cycleWeightedProbMeasure θ n.1 n.2)
          (cycleLevelPointMeasure n.1 k hk)) (Filter.comap Subtype.val atTop)
      (𝓝 (ProbabilityMeasure.map (cyclePoissonLaw θ) (restrictCycleLevel k hk))) := by
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_cyclePointMeasure hθ) (continuous_restrictCycleLevel k hk)
  refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (((cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))).map
      (cyclePointMeasure n.1)).map (restrictCycleLevel k hk)) =
    (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))).map
      (cycleLevelPointMeasure n.1 k hk)
  rw [Measure.map_map (measurable_restrictCycleLevel k hk) (measurable_cyclePointMeasure n.1)]
  congr 1; funext σ; exact restrictCycleLevel_cyclePointMeasure n.1 k hk σ

/-- `TendstoInDistribution` form of single-level vague convergence
$\Psi_n^{(k)} \xrightarrow{vd} \Psi^{(k)}$ along `Filter.comap Subtype.val atTop`. -/
theorem tendstoInDistribution_cycleLevelPointMeasure {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m})
        (σ : Equiv.Perm (Fin n.1)) ↦ cycleLevelPointMeasure n.1 k hk σ)
      (Filter.comap Subtype.val atTop) (restrictCycleLevel k hk)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) where
  forall_aemeasurable n := (measurable_cycleLevelPointMeasure n.1 k hk).aemeasurable
  aemeasurable_limit := (measurable_restrictCycleLevel k hk).aemeasurable
  tendsto := (tendsto_cycleLevelPointMeasure hθ hk).congr fun _ ↦
    ProbabilityMeasure.toMeasure_injective rfl

/-- Direct $\mathbb{N}$-indexed vague convergence $\Psi_n^{(k)} \xrightarrow{vd} \Psi^{(k)}$
when every normalization $h_n$ is strictly positive. -/
theorem tendsto_cycleLevelPointMeasure_nat {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ)
    (hpos : ∀ n, 0 < cycleWeightNorm θ n) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map (cycleWeightedProbMeasure θ n (hpos n))
        (cycleLevelPointMeasure n k hk))
      atTop (𝓝 (ProbabilityMeasure.map (cyclePoissonLaw θ) (restrictCycleLevel k hk))) :=
  (tendsto_cycleLevelPointMeasure hθ hk).comp ((tendsto_comap_iff (f := fun n : ℕ ↦
    (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

/-- Direct $\mathbb{N}$-indexed `TendstoInDistribution` form of single-level vague convergence
$\Psi_n^{(k)} \xrightarrow{vd} \Psi^{(k)}$ when every normalization $h_n$ is strictly positive. -/
theorem tendstoInDistribution_cycleLevelPointMeasure_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution (fun n : ℕ ↦ cycleLevelPointMeasure n k hk) atTop
      (restrictCycleLevel k hk)
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleLevelPointMeasure hθ hk).comp_tendsto ((tendsto_comap_iff
    (f := fun n : ℕ ↦ (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr
      tendsto_id)

end LevelRestriction

section CycleCountVectorLimit

/-- Indicator of `CycleSpace.levelSet k` as a compactly supported continuous function
`C_c(CycleSpace, ℝ)`. -/
def levelIndicatorFun (k : ℕ) : C_c(CycleSpace, ℝ) where
  toFun := (CycleSpace.levelSet k).indicator (fun _ ↦ (1 : ℝ))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ CycleSpace.levelSet k
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [(CycleSpace.isClopen_levelSet k).isOpen.mem_nhds hx] with y hy; simp [hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(CycleSpace.isClopen_levelSet k).isClosed.isOpen_compl.mem_nhds hx]
        with y hy; exact (Set.indicator_of_notMem hy _).symm
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (CycleSpace.isCompact_levelSet k) ?_
    intro x hx; rw [Function.mem_support] at hx
    by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)

/-- Pointwise evaluation of `levelIndicatorFun`. -/
theorem levelIndicatorFun_apply (k : ℕ) (x : CycleSpace) :
    levelIndicatorFun k x = if x.level = k then (1 : ℝ) else 0 := by
  change (CycleSpace.levelSet k).indicator (fun _ ↦ (1 : ℝ)) x = _
  by_cases hx : x.level = k
  · rw [Set.indicator_of_mem (CycleSpace.mem_levelSet_iff.mpr hx), ite_eq_left hx]
  · rw [Set.indicator_of_notMem (CycleSpace.mem_levelSet_iff.not.mpr hx), ite_eq_right hx]

/-- Integrating `levelIndicatorFun k` against `μ` recovers the real mass of `levelSet k`. -/
theorem integral_levelIndicatorFun (k : ℕ) (μ : LocallyFiniteMeasure CycleSpace) :
    ∫ x, levelIndicatorFun k x ∂(μ : Measure CycleSpace) =
      (μ : Measure CycleSpace).real (CycleSpace.levelSet k) := by
  change ∫ x, (CycleSpace.levelSet k).indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure CycleSpace) = _
  rw [MeasureTheory.integral_indicator (CycleSpace.isClopen_levelSet k).isOpen.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one]

private lemma floor_add_half_natCast (m : ℕ) : ⌊(m : ℝ) + 1 / 2⌋₊ = m := by
  rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith

/-- Infinite count-vector limit in $\mathbb{Z}_+^\infty$: under `CycleWeightStable θ`,
the full cycle-count vector `(cycleCount σ k.1)_{k ∈ ℕ+}` converges in distribution in `(ℕ+ → ℕ)`
to `(⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊)_{k ∈ ℕ+}` under
`cyclePoissonLaw θ`. -/
theorem tendstoInDistribution_cycleCount_pi {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1))
          (k : ℕ+) ↦ cycleCount σ k.1)
      (Filter.comap Subtype.val atTop)
      (fun (μ : LocallyFiniteMeasure CycleSpace) (k : ℕ+) ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hae_int : ∀ᵐ (μ : LocallyFiniteMeasure CycleSpace)
      ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)),
      (μ : Measure CycleSpace).IsIntegerValued :=
    (isPoissonRandomMeasure_cyclePoissonLaw θ).ae_isIntegerValued
  let g : LocallyFiniteMeasure CycleSpace → (ℕ+ → ℕ) := fun μ k ↦
    ⌊(μ : Measure CycleSpace).real (CycleSpace.levelSet k.1) + 1 / 2⌋₊
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun k ↦ Nat.measurable_floor.comp
    (by simp_rw [← integral_levelIndicatorFun]
        exact ((LocallyFiniteMeasure.continuous_integral
          (levelIndicatorFun k.1)).add continuous_const).measurable)
  have hg_cont : ∀ᵐ (μ : LocallyFiniteMeasure CycleSpace)
      ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)), ContinuousAt g μ := by
    filter_upwards [hae_int] with μ hμ_int
    rw [continuousAt_pi]; intro k
    obtain ⟨m, hm⟩ := hμ_int.exists_eq_natCast
      (CycleSpace.isClopen_levelSet k.1).isOpen.measurableSet
      (CycleSpace.isCompact_levelSet k.1).measure_lt_top
    have hreal : (μ : Measure CycleSpace).real (CycleSpace.levelSet k.1) = m := by
      simp [Measure.real, hm]
    have hcont_k : Continuous fun ν : LocallyFiniteMeasure CycleSpace ↦
        (ν : Measure CycleSpace).real (CycleSpace.levelSet k.1) := by
      simp_rw [← integral_levelIndicatorFun]
      exact LocallyFiniteMeasure.continuous_integral (levelIndicatorFun k.1)
    have hnhds : {ν : LocallyFiniteMeasure CycleSpace |
        |(ν : Measure CycleSpace).real (CycleSpace.levelSet k.1) - (m : ℝ)| < 1 / 2} ∈ 𝓝 μ :=
      hcont_k.continuousAt.preimage_mem_nhds
        (by rw [hreal]; exact Metric.ball_mem_nhds (m : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    rw [ContinuousAt, show g μ k = m from by
      dsimp only [g]; rw [hreal]; exact floor_add_half_natCast m]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnhds] with ν hν
    obtain ⟨h1, h2⟩ := abs_lt.mp hν
    have hnn : 0 ≤ (ν : Measure CycleSpace).real (CycleSpace.levelSet k.1) + 1 / 2 := by
      linarith [measureReal_nonneg (μ := (ν : Measure CycleSpace)) (s := CycleSpace.levelSet k.1)]
    dsimp only [g]; symm; rw [Nat.floor_eq_iff hnn]
    exact ⟨by cases m with | zero => simpa using hnn | succ => linarith, by linarith⟩
  have hcomp := (tendstoInDistribution_cyclePointMeasure hθ).comp_of_ae_continuousAt hg_meas
    (by simpa only [Measure.map_id] using hg_cont)
  have hlim_ae : g =ᵐ[(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))]
      fun μ k ↦ ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊ := by
    filter_upwards [hae_int] with μ hμ_int; funext k
    obtain ⟨m, hm⟩ := hμ_int.exists_eq_natCast
      (CycleSpace.isClopen_levelSet k.1).isOpen.measurableSet
      (CycleSpace.isCompact_levelSet k.1).measure_lt_top
    dsimp only [g]
    rw [Measure.real, hm, ENNReal.toReal_natCast, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    exact floor_add_half_natCast m
  exact hcomp.congr' (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun n ↦ EventuallyEq.of_eq <| funext fun σ ↦ funext fun k ↦ by
      dsimp only [Function.comp_apply, g]
      rw [cyclePointMeasure_real_levelSet n.1 σ k.2, floor_add_half_natCast]) hlim_ae

/-- Direct $\mathbb{N}$-indexed count-vector convergence in `(ℕ+ → ℕ)` when every normalization
$h_n$ is strictly positive. -/
theorem tendstoInDistribution_cycleCount_pi_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ+) ↦ cycleCount σ k.1) atTop
      (fun (μ : LocallyFiniteMeasure CycleSpace) (k : ℕ+) ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊)
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleCount_pi hθ).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr tendsto_id)

/-- Finite-dimensional projection of the multivariate cycle-count limit onto any finset
`S : Finset ℕ+`. -/
theorem tendstoInDistribution_cycleCount_finset {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (S : Finset ℕ+) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1))
          (k : S) ↦ cycleCount σ k.1.1)
      (Filter.comap Subtype.val atTop)
      (fun (μ : LocallyFiniteMeasure CycleSpace) (k : S) ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1.1)).toNNReal⌋₊)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleCount_pi hθ).continuous_comp
    (continuous_pi fun (k : S) ↦ continuous_apply k.1)

/-- Finite-dimensional projection of the multivariate cycle-count limit onto `Fin K → ℕ` (cycle
lengths `1, ..., K`). -/
theorem tendstoInDistribution_cycleCount_fin {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (K : ℕ) :
    TendstoInDistribution
      (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m}) (σ : Equiv.Perm (Fin n.1))
          (j : Fin K) ↦ cycleCount σ (j.1 + 1))
      (Filter.comap Subtype.val atTop)
      (fun (μ : LocallyFiniteMeasure CycleSpace) (j : Fin K) ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet (j.1 + 1))).toNNReal⌋₊)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  let proj : (ℕ+ → ℕ) → (Fin K → ℕ) := fun x j ↦ x ⟨j.1 + 1, Nat.succ_pos j.1⟩
  have hproj : Continuous proj :=
    continuous_pi fun j ↦ continuous_apply (⟨j.1 + 1, Nat.succ_pos j.1⟩ : PNat)
  exact (tendstoInDistribution_cycleCount_pi hθ).continuous_comp hproj

/-- Limiting cycle counts `(fun μ (k : ℕ+) ↦ ⌊((μ : Measure CycleSpace) (levelSet k.1)).toNNReal⌋₊)`
are mutually independent under `cyclePoissonLaw θ`. -/
theorem iIndepFun_cycleCount_cyclePoissonLaw (θ : ℕ → ℝ≥0) :
    iIndepFun (fun (k : ℕ+) (μ : LocallyFiniteMeasure CycleSpace) ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊)
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hind := (iIndepFun_restrictCycleLevel_pnat_cyclePoissonLaw θ).comp
    (fun (k : ℕ+) (ν : LocallyFiniteMeasure (CycleLevel k.1)) ↦
      ⌊((ν : Measure (CycleLevel k.1)) Set.univ).toNNReal⌋₊)
    fun k ↦ Nat.measurable_floor.comp (((Measure.measurable_coe MeasurableSet.univ).comp
      LocallyFiniteMeasure.measurable_toMeasure).ennreal_toNNReal)
  refine hind.congr fun k ↦ EventuallyEq.of_eq (funext fun μ ↦ ?_)
  simp [Function.comp_apply, CycleSpace.range_levelEmbed]

/-- Marginal Poisson law of the limiting $k$-cycle count under `cyclePoissonLaw θ`: has law
`poissonMeasure (θ k.1 / (k.1 : ℝ≥0))`. -/
theorem hasLaw_cycleCount_cyclePoissonLaw (θ : ℕ → ℝ≥0) (k : ℕ+) :
    HasLaw (fun μ : LocallyFiniteMeasure CycleSpace ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊)
      (poissonMeasure (θ k.1 / (k.1 : ℝ≥0)))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  simpa only [restrictCycleLevel_univ] using hasLaw_restrictCycleLevel_univ θ k.2

/-- Joint product Poisson law of the limiting count vector `(Z_k)_{k ≥ 1}` under
`cyclePoissonLaw θ`. -/
theorem hasLaw_cycleCount_pi_cyclePoissonLaw (θ : ℕ → ℝ≥0) :
    HasLaw (fun (μ : LocallyFiniteMeasure CycleSpace) (k : ℕ+) ↦
        ⌊((μ : Measure CycleSpace) (CycleSpace.levelSet k.1)).toNNReal⌋₊)
      (Measure.infinitePi fun k : ℕ+ ↦ poissonMeasure (θ k.1 / (k.1 : ℝ≥0)))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (iIndepFun_cycleCount_cyclePoissonLaw θ).hasLaw_infinitePi (hasLaw_cycleCount_cyclePoissonLaw θ)
    (measurable_pi_iff.mpr fun (k : ℕ+) ↦ Nat.measurable_floor.comp (((Measure.measurable_coe
      (CycleSpace.isClopen_levelSet k.1).isOpen.measurableSet).comp
        LocallyFiniteMeasure.measurable_toMeasure).ennreal_toNNReal)).aemeasurable

end CycleCountVectorLimit

section CycleLevelIntegerBridge

/-- Every finite-$n$ single-level point measure $\Psi_n^{(k)}$ is integer-valued. -/
theorem isIntegerValued_cycleLevelPointMeasure (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    (cycleLevelPointMeasure n k hk σ : Measure (CycleLevel k)).IsIntegerValued := by
  rw [Measure.isIntegerValued_def]
  exact fun _ hB _ ↦ cycleLevelPointMeasure_exists_natCast n k hk σ hB

/-- Finite-$n$ single-level cycle point measure $\Psi_n^{(k)}$ bundled as an
`IntegerPointMeasure (CycleLevel k)`. -/
def cycleLevelIntPointMeasure (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    IntegerPointMeasure (CycleLevel k) :=
  ⟨cycleLevelPointMeasure n k hk σ, isIntegerValued_cycleLevelPointMeasure n k hk σ⟩

/-- Definitional unfolding of `cycleLevelIntPointMeasure`. -/
theorem cycleLevelIntPointMeasure_def (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    cycleLevelIntPointMeasure n k hk σ =
      ⟨cycleLevelPointMeasure n k hk σ, isIntegerValued_cycleLevelPointMeasure n k hk σ⟩ := rfl

@[simp] theorem toLocallyFiniteMeasure_cycleLevelIntPointMeasure (n k : ℕ) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) : ((cycleLevelIntPointMeasure n k hk σ :
      IntegerPointMeasure (CycleLevel k)) : LocallyFiniteMeasure (CycleLevel k)) =
      cycleLevelPointMeasure n k hk σ := rfl

@[simp] theorem totalMass_cycleLevelIntPointMeasure (n k : ℕ) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) : (cycleLevelIntPointMeasure n k hk σ).totalMass = cycleCount σ k := by
  rw [IntegerPointMeasure.totalMass_def, IntegerPointMeasure.val_eq_toLocallyFiniteMeasure,
    toLocallyFiniteMeasure_cycleLevelIntPointMeasure, cycleLevelPointMeasure_univ]; simp

/-- `cycleLevelIntPointMeasure n k hk` is measurable on `Equiv.Perm (Fin n)`. -/
@[fun_prop] theorem measurable_cycleLevelIntPointMeasure (n k : ℕ) (hk : 0 < k) :
    Measurable (cycleLevelIntPointMeasure n k hk) := Measurable.of_discrete

/-- Almost every realization of `restrictCycleLevel k hk` under `cyclePoissonLaw θ` is
integer-valued. -/
theorem ae_isIntegerValued_restrictCycleLevel (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ μ ∂(cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)),
      (restrictCycleLevel k hk μ : Measure (CycleLevel k)).IsIntegerValued := by
  have : IsFiniteMeasure ((θ k : ℝ≥0∞) • ((volume : Measure (EuclideanSpace ℝ (Fin k))).comap
      (Subtype.val : CycleLevel k → EuclideanSpace ℝ (Fin k)))) := ⟨by
    rw [cycleLevelIntensity_univ θ hk]
    exact ENNReal.div_lt_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr hk.ne')⟩
  exact (isPoissonRandomMeasure_restrictCycleLevel θ hk).ae_isIntegerValued

/-- Convergence in distribution of `cycleLevelIntPointMeasure n.1 k hk` in
`IntegerPointMeasure (CycleLevel k)` along `Filter.comap Subtype.val atTop`. -/
theorem tendstoInDistribution_cycleLevelPointMeasure_integer {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution (fun (n : {m : ℕ // 0 < cycleWeightNorm θ m})
        (σ : Equiv.Perm (Fin n.1)) ↦ cycleLevelIntPointMeasure n.1 k hk σ)
      (Filter.comap Subtype.val atTop) (fun μ ↦ toIntegerPointMeasure (restrictCycleLevel k hk μ))
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have ht := tendstoInDistribution_integerPointMeasure
    (tendstoInDistribution_cycleLevelPointMeasure hθ hk)
    (fun n ↦ ae_of_all _ fun σ ↦ isIntegerValued_cycleLevelPointMeasure n.1 k hk σ)
    (ae_isIntegerValued_restrictCycleLevel θ hk)
  refine ht.congr' (fun n ↦ (measurable_cycleLevelIntPointMeasure n.1 k hk).aemeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun σ ↦ ?_) EventuallyEq.rfl
  dsimp only [Function.comp_apply]
  rw [toIntegerPointMeasure_of_isIntegerValued _
    (isIntegerValued_cycleLevelPointMeasure n.1 k hk σ)]; rfl

/-- Direct $\mathbb{N}$-indexed convergence in distribution of `cycleLevelIntPointMeasure n k hk`
when every normalization $h_n$ is strictly positive. -/
theorem tendstoInDistribution_cycleLevelPointMeasure_integer_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n)
    {k : ℕ} (hk : 0 < k) :
    TendstoInDistribution (fun n : ℕ ↦ cycleLevelIntPointMeasure n k hk) atTop
      (fun μ ↦ toIntegerPointMeasure (restrictCycleLevel k hk μ))
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cycleLevelPointMeasure_integer hθ hk).comp_tendsto ((tendsto_comap_iff
    (f := fun n : ℕ ↦ (⟨n, hpos n⟩ : {m : ℕ // 0 < cycleWeightNorm θ m}))).mpr
      tendsto_id)

/-- For `0 < n`, `atomsList f` of `cycleLevelIntPointMeasure n k hk σ` equals the `Multiset.sort`
of `f (normCyclePoint ...)` over `canonCycleTuples σ hk`. -/
theorem atomsList_cycleLevelIntPointMeasure {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) (f : CycleLevel k → ℝ) :
    (cycleLevelIntPointMeasure n k hk σ).atomsList f =
      ((canonCycleTuples σ hk).attach.val.map fun tup ↦
        f (normCyclePoint n hn hk tup.1 ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2)).sort
        (· ≤ ·) := by
  refine IntegerPointMeasure.atomsList_eq_sort_map_of_eq_sum_dirac (canonCycleTuples σ hk).attach
    (fun tup ↦ normCyclePoint n hn hk tup.1 ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2)
    f (cycleLevelIntPointMeasure n k hk σ) ?_
  rw [IntegerPointMeasure.val_eq_toLocallyFiniteMeasure,
    toLocallyFiniteMeasure_cycleLevelIntPointMeasure, cycleLevelPointMeasure_def, dite_eq_left hn]

/-- `List.mergeSort` form of `atomsList_cycleLevelIntPointMeasure` for `0 < n`. -/
theorem atomsList_cycleLevelIntPointMeasure_mergeSort {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) (f : CycleLevel k → ℝ) :
    (cycleLevelIntPointMeasure n k hk σ).atomsList f =
      (((canonCycleTuples σ hk).attach.toList.map fun tup ↦
        f (normCyclePoint n hn hk tup.1
          ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2))).mergeSort (· ≤ ·) := by
  rw [← Multiset.coe_sort, ← Multiset.map_coe, Finset.coe_toList]
  exact atomsList_cycleLevelIntPointMeasure hn hk σ f

@[simp] theorem atomsList_cycleLevelIntPointMeasure_zero (k : ℕ) (hk : 0 < k)
    (σ : Equiv.Perm (Fin 0)) (f : CycleLevel k → ℝ) :
    (cycleLevelIntPointMeasure 0 k hk σ).atomsList f = [] := by
  have heq : cycleLevelIntPointMeasure 0 k hk σ = 0 := by
    apply IntegerPointMeasure.toLocallyFiniteMeasure_injective
    rw [toLocallyFiniteMeasure_cycleLevelIntPointMeasure, cycleLevelPointMeasure_zero,
      IntegerPointMeasure.toLocallyFiniteMeasure_zero]
  rw [heq, IntegerPointMeasure.atomsList_zero]

end CycleLevelIntegerBridge
end Papers.arxiv_2309_10721
