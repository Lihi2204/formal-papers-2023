module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import Papers.arxiv_2310_00350.LimitingDiagram.ExpectedLimit

import PaperLib.Dynamics.Ergodic.TempelmanErgodic.AveragingExamples
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.MaximalPointwise
import PaperLib.Probability.PointProcess.StationaryPalm.Shift
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Almost-Sure Ergodic Vague Limit of $k$-Cluster Persistence Diagrams

Proves the almost-sure ergodic half of Theorem 6.5 (`thm:limit_pd`, `main.tex:542–551`): for every
stationary ergodic point process $\mathcal{P}$ in $\mathbb{R}^d$ with finite intensity (in
particular with all finite moments) and every $k \in \mathbb{N}$, the rescaled empirical
$k$-cluster persistence diagram measures $L^{-d} \xi^{(k)}(\mathcal{P} \cap Q_L)$ converge vaguely
almost surely in `LocallyFiniteMeasure PersistenceHalfPlane` as $L \to \infty$ to the canonical
deterministic limit `limitingKClusterDiagramMeasure P k`.

The proof proceeds in five stages:
1. Joint measurability of `PointConfig.shift` on `EuclideanSpace ℝ (Fin d)` and the resulting
   `IsMeasurePreservingAddAction` instance for every stationary configuration law `P`.
2. Tempelman's pointwise ergodic theorem on the growing closed cubes `closedCube d (n + 1)`.
3. Almost-sure point-density convergence and vanishing boundary-shell densities via finite-sum
   integration over shifted unit cubes.
4. Almost-sure convergence of windowed persistent Betti densities
   $L^{-d} \beta_0^{r, s}((\omega \cap Q_L)^{(k)}) \to \hat{\beta}_k(r, s)$ via continuous
   offset-averaged tiling by eroded subcubes, Minkowski-halo stability, and continuous-scale
   interpolation.
5. Almost-sure vague convergence of `scaledKClusterDiagramMeasure d k L ω` by intersecting the
   countable family of rational off-diagonal rectangle limits and applying the unified vague
   criterion `tendsto_of_eventually_mass_le_of_tendsto_rects_eq`.

## Main declarations

- `Papers.arxiv_2310_00350.measurable_uncurry_pointConfig_shift`,
  `Papers.arxiv_2310_00350.isMeasurePreservingAddAction_pointConfig_shift`:
  joint measurability and measure-preserving action of spatial shifts on Euclidean `PointConfig`.
- `Papers.arxiv_2310_00350.isPointwiseAveragingSetSeq_closedCube`,
  `Papers.arxiv_2310_00350.ae_tendsto_addActionSetAvg_closedCube`:
  Tempelman pointwise ergodic theorem along `closedCube d n` for ergodic stationary point
  processes.
- `Papers.arxiv_2310_00350.ae_tendsto_windowCount_closedCube_div`,
  `Papers.arxiv_2310_00350.ae_tendsto_windowCount_boxShell_div_zero`:
  almost-sure point density convergence and vanishing boundary-shell density.
- `Papers.arxiv_2310_00350.ae_tendsto_windowKClusterBetti_closedCube_div`,
  `Papers.arxiv_2310_00350.ae_tendsto_windowKClusterBetti_centeredBox_div`:
  integer-scale and continuous-scale almost-sure persistent Betti density convergence.
- `Papers.arxiv_2310_00350.tendsto_scaledKClusterDiagramMeasure_ae`,
  `Papers.arxiv_2310_00350.tendsto_scaledKClusterDiagramMeasure_ae_of_hasAllFiniteMoments`:
  almost-sure vague convergence of rescaled $k$-cluster persistence diagrams (`thm:limit_pd`,
  Part 2).

## Source correspondence

- `main.tex` Section 6.2 (lines 542–551), Theorem 6.5 (`thm:limit_pd`), ergodic almost-sure vague
  limit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Bornology Filter Function MeasureTheory Metric PaperLib.MeasureTheory ProbabilityTheory Set
  TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Joint Measurability and Tempelman Ergodic Theorem for `PointConfig.shift` -/

section ShiftActionAndTempelman

/-- Translating a window by `v` preserves point counts via `PointConfig.shift v`. -/
private lemma ncard_inter_vadd_eq_shift {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (ω.pts ∩ (v +ᵥ S)).ncard = ((ω.shift v).pts ∩ S).ncard := by
  have hset : (ω.shift v).pts ∩ S = (fun y ↦ y - v) '' (ω.pts ∩ (v +ᵥ S)) := by
    ext z
    simp only [mem_inter_iff, PointConfig.mem_pts_shift, mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨hzω, hzS⟩ ↦ ⟨z + v, ⟨hzω, z, hzS, add_comm v z⟩, add_sub_cancel_right z v⟩,
      fun ⟨y, ⟨hyω, w, hwS, hwy⟩, hyz⟩ ↦ by
        have hy : y = z + v := eq_add_of_sub_eq hyz
        exact ⟨hy ▸ hyω, add_left_cancel (hwy.trans (hy.trans (add_comm z v))) ▸ hwS⟩⟩
  rw [hset, (sub_left_injective (b := v)).injOn.ncard_image]

/-- Joint measurability of spatial shifts `(v, ω) ↦ ω.shift v` on
`PointConfig (EuclideanSpace ℝ (Fin d))`. -/
theorem measurable_uncurry_pointConfig_shift (d : ℕ) :
    Measurable (Function.uncurry
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d)))) := by
  have hcover : (⋃ n : ℕ, closedCube d n) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_subset_halfOpenCube_of_isBounded (isBounded_singleton (x := x))
    exact ⟨n, halfOpenCube_subset_closedCube d n (hn rfl)⟩
  have hshift_ind := Measure.measurable_indicator_forall_lt_top_shift
    (G := EuclideanSpace ℝ (Fin d)) (E := closedCube d) (measurableSet_closedCube d) hcover
  have hcomp : Measurable (PointConfig.toMeasure ∘
      Function.uncurry (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (PointConfig.toMeasure ∘
        Function.uncurry (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
          PointConfig (EuclideanSpace ℝ (Fin d)) →
          PointConfig (EuclideanSpace ℝ (Fin d)))) =
        (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦
          {q : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) |
            ∀ n, q.2 (closedCube d n) < ∞}.indicator (fun q ↦ q.2.shift q.1) p) ∘
        Prod.map id PointConfig.toMeasure := by
      funext ⟨x, ω⟩
      have hmem : ∀ n : ℕ, ω.toMeasure (closedCube d n) < ∞ := fun n ↦ by
        rw [PointConfig.toMeasure_apply _ (measurableSet_closedCube d n),
          ← (ω.finite_inter (isBounded_closedCube d n)).cast_ncard_eq, ENat.toENNReal_coe]
        exact ENNReal.natCast_lt_top _
      simp only [Function.comp_apply, Function.uncurry_apply_pair, Prod.map_apply, id_eq]
      rw [Set.indicator_of_mem hmem, PointConfig.toMeasure_shift]
    rw [heq]
    exact hshift_ind.comp (measurable_id.prodMap PointConfig.measurable_toMeasure)
  intro A hA
  rw [eq_comap_toMeasure_instMeasurableSpacePointConfig] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact hcomp hB

/-- Every stationary law `P` on `PointConfig (EuclideanSpace ℝ (Fin d))` defines a jointly
measurable measure-preserving additive action of `EuclideanSpace ℝ (Fin d)` via
`PointConfig.shift`. -/
theorem isMeasurePreservingAddAction_pointConfig_shift {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (hstat : IsStationaryConfigLaw P) :
    IsMeasurePreservingAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P :=
  ⟨PointConfig.shift_zero,
    fun g h ω ↦ by rw [add_comm, PointConfig.shift_add],
    measurable_uncurry_pointConfig_shift d,
    fun g ↦ ⟨PointConfig.measurable_shift g, isStationaryConfigLaw_iff.mp hstat g⟩⟩

/-- `fun n : ℕ ↦ closedCube d (n + 1)` is a Tempelman pointwise averaging set sequence for
Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isPointwiseAveragingSetSeq_closedCube (d : ℕ) :
    IsPointwiseAveragingSetSeq.{0, 0}
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun n : ℕ ↦ closedCube d (n + 1)) := by
  refine isPointwiseAveragingSetSeq_of_convex_ball_subset_euclidean
    (c := fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (r := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
    (fun _ _ hij ↦ monotone_closedCube d (Nat.add_le_add_right hij 1))
    (fun n ↦ by rw [← centeredBox_two_mul_nat]; exact convex_centeredBox d _)
    (fun n ↦ measurableSet_closedCube d (n + 1))
    (fun n ↦ isBounded_closedCube d (n + 1))
    (fun n ↦ by
      rw [← centeredBox_two_mul_nat]
      have hdiv : (2 * ((n + 1 : ℕ) : ℝ)) / 2 = ((n + 1 : ℕ) : ℝ) := by ring
      simpa only [hdiv] using ball_zero_subset_centeredBox d (2 * ((n + 1 : ℕ) : ℝ)))
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- **Tempelman pointwise ergodic theorem on `closedCube d n`**: for any stationary ergodic point
process `P` on `EuclideanSpace ℝ (Fin d)` and any `P`-integrable observable `f`, the spatial
averages over `closedCube d n` converge `P`-a.e. to `∫ ω', f ω' ∂P`. -/
theorem ae_tendsto_addActionSetAvg_closedCube {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    {f : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      addActionSetAvg volume (closedCube d n) PointConfig.shift f ω)
      atTop (𝓝 (∫ ω', f ω' ∂P)) := by
  have h := (isPointwiseAveragingSetSeq_closedCube d).tendsto_integral_of_isErgodicAddAction
    (isMeasurePreservingAddAction_pointConfig_shift hstat) herg hf
  filter_upwards [h] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).mp hω

/-- Explicit formula relating `addActionSetAvg volume (closedCube d n)` to the unnormalized set
integral for `n ≥ 1`. -/
private lemma setIntegral_closedCube_eq_mul_addActionSetAvg {d n : ℕ} (hn : 1 ≤ n)
    (f : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ∫ x in closedCube d n, f (ω.shift x) ∂volume =
      (2 * (n : ℝ)) ^ d * addActionSetAvg volume (closedCube d n) PointConfig.shift f ω := by
  have hpos : (0 : ℝ) < (2 * (n : ℝ)) ^ d := by positivity
  rw [addActionSetAvg_def, setAverage_eq, smul_eq_mul, Measure.real_def, volume_closedCube,
    Subadditive.cubeVol_apply, ENNReal.toReal_ofReal hpos.le,
    mul_inv_cancel_left₀ hpos.ne']

end ShiftActionAndTempelman

/-! ### 2. Almost-Sure Point Density Convergence and Vanishing Shell Density -/

section PointDensityAndShells

/-- Shifted unit-box indicator set `{x | ∀ i, p i - 1 < x i ∧ x i ≤ p i}` corresponding to
`p ∈ x +ᵥ halfOpenUnitCube d`. -/
private def revUnitBox {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, p i - 1 < x i ∧ x i ≤ p i}

private lemma mem_revUnitBox_iff {d : ℕ} {p x : EuclideanSpace ℝ (Fin d)} :
    x ∈ revUnitBox p ↔ p - x ∈ halfOpenUnitCube d := by
  simp only [revUnitBox, mem_ofPred_eq, mem_halfOpenUnitCube, PiLp.sub_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith

private lemma revUnitBox_eq_preimage {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    revUnitBox p =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        Set.univ.pi (fun i : Fin d ↦ Set.Ioc (p i - 1) (p i)) := by
  ext x
  simp only [revUnitBox, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioc]

private lemma measurableSet_revUnitBox {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (revUnitBox p) := by
  rw [revUnitBox_eq_preimage]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)

private lemma volume_revUnitBox {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    volume (revUnitBox p) = 1 := by
  rw [revUnitBox_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioc]

/-- Sandwich inequality comparing the cube integral of shifted unit-cube counts against point
counts in `closedCube d (M - 1)` and `closedCube d (M + 1)`. -/
private lemma integral_shift_unitCube_sandwich {d M : ℕ} (hM : 1 ≤ M)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    ((ω.pts ∩ closedCube d (M - 1)).ncard : ℝ) ≤
      ∫ x in closedCube d M, (((ω.shift x).pts ∩ halfOpenUnitCube d).ncard : ℝ) ∂volume ∧
    ∫ x in closedCube d M, (((ω.shift x).pts ∩ halfOpenUnitCube d).ncard : ℝ) ∂volume ≤
      ((ω.pts ∩ closedCube d (M + 1)).ncard : ℝ) := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin d)) := ω.windowFinset (isBounded_closedCube d (M + 1))
  have hpt_eq : ∀ x ∈ closedCube d M,
      (((ω.shift x).pts ∩ halfOpenUnitCube d).ncard : ℝ) =
        ∑ p ∈ F, (revUnitBox p).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x hx
    have hset : (ω.shift x).pts ∩ halfOpenUnitCube d =
        (fun y ↦ y - x) '' ((F.filter fun p ↦ x ∈ revUnitBox p : Finset _) : Set _) := by
      ext y
      simp only [mem_inter_iff, PointConfig.mem_pts_shift, mem_image, Finset.mem_coe,
        Finset.mem_filter, F, PointConfig.mem_windowFinset, mem_revUnitBox_iff]
      constructor
      · rintro ⟨hyω, hyU⟩
        refine ⟨y + x, ⟨⟨hyω, mem_closedCube.mpr fun i ↦ ?_⟩, ?_⟩, add_sub_cancel_right y x⟩
        · have hxi := mem_closedCube.mp hx i
          have hyi := mem_halfOpenUnitCube.mp hyU i
          simp only [PiLp.add_apply, Nat.cast_add, Nat.cast_one]
          constructor <;> linarith
        · simpa [add_sub_cancel_right] using hyU
      · rintro ⟨p, ⟨⟨hpω, _⟩, hpU⟩, rfl⟩
        exact ⟨by simpa [sub_add_cancel] using hpω, hpU⟩
    rw [hset, (sub_left_injective (b := x)).injOn.ncard_image, Set.ncard_coe_finset,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : x ∈ revUnitBox p <;> simp [hp]
  have hint_term (p : EuclideanSpace ℝ (Fin d)) :
      IntegrableOn ((revUnitBox p).indicator (fun _ ↦ (1 : ℝ))) (closedCube d M) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := (isBounded_closedCube d M).measure_lt_top.ne)).mono'
      (measurable_const.indicator (measurableSet_revUnitBox p)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ revUnitBox p <;> simp [hx])
  have hint_eq :
      ∫ x in closedCube d M, (((ω.shift x).pts ∩ halfOpenUnitCube d).ncard : ℝ) ∂volume =
        ∑ p ∈ F, volume.real (revUnitBox p ∩ closedCube d M) := by
    rw [setIntegral_congr_fun (measurableSet_closedCube d M) hpt_eq,
      integral_finsetSum _ fun p _ ↦ hint_term p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [setIntegral_indicator (measurableSet_revUnitBox p), setIntegral_const, smul_eq_mul,
      mul_one, inter_comm]
  rw [hint_eq]
  constructor
  · let F₀ : Finset (EuclideanSpace ℝ (Fin d)) := ω.windowFinset (isBounded_closedCube d (M - 1))
    have hF₀_sub : F₀ ⊆ F := fun p hp ↦ by
      rw [PointConfig.mem_windowFinset] at hp ⊢
      exact ⟨hp.1, monotone_closedCube d (by omega) hp.2⟩
    rw [← congrArg (Nat.cast : ℕ → ℝ)
      (ω.card_windowFinset_eq_ncard (isBounded_closedCube d (M - 1)))]
    calc
      (F₀.card : ℝ) = ∑ _p ∈ F₀, (1 : ℝ) := by simp
      _ = ∑ p ∈ F₀, volume.real (revUnitBox p ∩ closedCube d M) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpM : p ∈ closedCube d (M - 1) := ((PointConfig.mem_windowFinset _ _).mp hp).2
        have hsub : revUnitBox p ⊆ closedCube d M := fun x hx ↦ mem_closedCube.mpr fun i ↦ by
          have hpi := mem_closedCube.mp hpM i
          have hxi := hx i
          rw [Nat.cast_sub hM, Nat.cast_one] at hpi
          constructor <;> linarith
        rw [inter_eq_left.mpr hsub, Measure.real_def, volume_revUnitBox, ENNReal.toReal_one]
      _ ≤ ∑ p ∈ F, volume.real (revUnitBox p ∩ closedCube d M) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF₀_sub fun _ _ _ ↦ measureReal_nonneg
  · rw [← congrArg (Nat.cast : ℕ → ℝ)
      (ω.card_windowFinset_eq_ncard (isBounded_closedCube d (M + 1)))]
    calc
      ∑ p ∈ F, volume.real (revUnitBox p ∩ closedCube d M) ≤ ∑ _p ∈ F, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hle : volume (revUnitBox p ∩ closedCube d M) ≤ 1 :=
          (measure_mono inter_subset_left).trans_eq (volume_revUnitBox p)
        simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle
      _ = (F.card : ℝ) := by simp

private lemma tendsto_nat_sub_div_self (c : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - c : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 - (c : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (c + 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by have : 1 ≤ N := (by omega); positivity
  rw [Nat.cast_sub (by omega)]
  field_simp [hNpos.ne']

private lemma tendsto_nat_add_div_self (c : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N + c : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 + (c : ℝ) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  push_cast
  field_simp [hNpos.ne']

/-- **Almost-sure point density convergence**: for any stationary ergodic point process `P` on
`EuclideanSpace ℝ (Fin d)` with finite intensity,
`(ω.pts ∩ closedCube d N).ncard / (2 * N)^d → λ_P` almost surely as `N → ∞`. -/
theorem ae_tendsto_windowCount_closedCube_div {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      ((ω.pts ∩ closedCube d N).ncard : ℝ) / (2 * (N : ℝ)) ^ d)
      atTop (𝓝 (∫⁻ ω', ((ω'.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal) := by
  let h₀ : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun ω ↦ ((ω.pts ∩ halfOpenUnitCube d).ncard : ℝ)
  have hh₀_int : Integrable h₀ P :=
    integrable_windowCount_real hstat hfin (isBounded_halfOpenUnitCube d)
      (measurableSet_halfOpenUnitCube d)
  have hh₀_exp : ∫ ω', h₀ ω' ∂P =
      (∫⁻ ω', ((ω'.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal := by
    rw [integral_windowCount_real hstat hfin (isBounded_halfOpenUnitCube d)
      (measurableSet_halfOpenUnitCube d), Measure.real_def, volume_halfOpenUnitCube,
      ENNReal.toReal_one, mul_one]
  have havg := ae_tendsto_addActionSetAvg_closedCube hstat herg hh₀_int
  rw [hh₀_exp] at havg
  filter_upwards [havg] with ω hω
  let lam : ℝ := (∫⁻ ω', ((ω'.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal
  have hsub_t : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ by omega⟩
  have hlo_lim : Tendsto (fun N : ℕ ↦
      (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ d *
        addActionSetAvg volume (closedCube d (N - 1)) PointConfig.shift h₀ ω)
      atTop (𝓝 lam) := by
    simpa only [Function.comp_def, one_pow, one_mul] using
      ((tendsto_nat_sub_div_self 1).pow d).mul (hω.comp hsub_t)
  have hhi_lim : Tendsto (fun N : ℕ ↦
      (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ d *
        addActionSetAvg volume (closedCube d (N + 1)) PointConfig.shift h₀ ω)
      atTop (𝓝 lam) := by
    simpa only [Function.comp_def, one_pow, one_mul] using
      ((tendsto_nat_add_div_self 1).pow d).mul (hω.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hsand := (integral_shift_unitCube_sandwich (by omega : 1 ≤ N - 1) ω).2
    rw [Nat.sub_add_cancel (by omega),
      setIntegral_closedCube_eq_mul_addActionSetAvg (by omega) h₀ ω] at hsand
    have hpos : (0 : ℝ) < (2 * (N : ℝ)) ^ d := by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [le_div_iff₀ hpos, mul_right_comm, ← mul_pow,
      show (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (2 * (N : ℝ)) = 2 * ((N - 1 : ℕ) : ℝ) by
        field_simp [hNpos.ne']]
    exact hsand
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hsand := (integral_shift_unitCube_sandwich (by omega : 1 ≤ N + 1) ω).1
    rw [Nat.add_sub_cancel N 1,
      setIntegral_closedCube_eq_mul_addActionSetAvg (by omega) h₀ ω] at hsand
    have hpos : (0 : ℝ) < (2 * (N : ℝ)) ^ d := by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_iff₀ hpos, mul_right_comm, ← mul_pow,
      show (((N + 1 : ℕ) : ℝ) / (N : ℝ)) * (2 * (N : ℝ)) = 2 * ((N + 1 : ℕ) : ℝ) by
        field_simp [hNpos.ne']]
    exact hsand

/-- Deterministic consequence of cube point-density convergence: every fixed-thickness boundary
shell `boxShell d N T` has vanishing density as `N → ∞`. -/
private lemma tendsto_windowCount_boxShell_div_zero_of_tendsto_density {d : ℕ} {lam : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hdens : Tendsto (fun N : ℕ ↦ ((ω.pts ∩ closedCube d N).ncard : ℝ) / (2 * (N : ℝ)) ^ d)
      atTop (𝓝 lam)) (T : ℝ) :
    Tendsto (fun N : ℕ ↦
      ((ω.pts ∩ boxShell d (N : ℝ) T).ncard : ℝ) / (2 * (N : ℝ)) ^ d) atTop (𝓝 0) := by
  let K : ℕ := ⌈T⌉₊ + 1
  have hKT : T < (K : ℝ) := by
    have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : (K : ℝ) = (⌈T⌉₊ : ℝ) + 1 := by simp [K]
    linarith
  have hsub_t : Tendsto (fun N : ℕ ↦ N - K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K, fun N hN ↦ by omega⟩
  have hupper_lim : Tendsto (fun N : ℕ ↦
      ((ω.pts ∩ closedCube d N).ncard : ℝ) / (2 * (N : ℝ)) ^ d -
        (((N - K : ℕ) : ℝ) / (N : ℝ)) ^ d *
          (((ω.pts ∩ closedCube d (N - K)).ncard : ℝ) / (2 * ((N - K : ℕ) : ℝ)) ^ d))
      atTop (𝓝 0) := by
    have hprod : Tendsto (fun N : ℕ ↦
        (((N - K : ℕ) : ℝ) / (N : ℝ)) ^ d *
          (((ω.pts ∩ closedCube d (N - K)).ncard : ℝ) / (2 * ((N - K : ℕ) : ℝ)) ^ d))
        atTop (𝓝 lam) := by
      simpa only [Function.comp_def, one_pow, one_mul] using
        ((tendsto_nat_sub_div_self K).pow d).mul (hdens.comp hsub_t)
    simpa only [sub_self] using hdens.sub hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (K + 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by have : 1 ≤ N := (by omega); positivity
  have hNKpos : (0 : ℝ) < ((N - K : ℕ) : ℝ) := by
    have : 1 ≤ N - K := by omega
    positivity
  have hshell_sub : boxShell d (N : ℝ) T ⊆ closedCube d N \ closedCube d (N - K) := by
    intro x hx
    obtain ⟨hxN, i, hi⟩ := mem_boxShell.mp hx
    refine ⟨mem_closedCube.mpr hxN, fun hxNK ↦ ?_⟩
    have habs : |x i| ≤ ((N - K : ℕ) : ℝ) := abs_le.mpr (mem_closedCube.mp hxNK i)
    rw [Nat.cast_sub (by omega)] at habs
    linarith
  have hsub_inter : ω.pts ∩ closedCube d (N - K) ⊆ ω.pts ∩ closedCube d N :=
    Set.inter_subset_inter_right ω.pts (monotone_closedCube d (Nat.sub_le N K))
  have hdiff_eq : ω.pts ∩ (closedCube d N \ closedCube d (N - K)) =
      (ω.pts ∩ closedCube d N) \ (ω.pts ∩ closedCube d (N - K)) := by
    ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  have hfinN : (ω.pts ∩ closedCube d N).Finite := ω.finite_inter (isBounded_closedCube d N)
  have hadd_card : ((ω.pts ∩ closedCube d N) \ (ω.pts ∩ closedCube d (N - K))).ncard +
      (ω.pts ∩ closedCube d (N - K)).ncard = (ω.pts ∩ closedCube d N).ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (hfinN.subset sdiff_subset)
      (hfinN.subset hsub_inter), Set.sdiff_union_of_subset hsub_inter]
  have hle_diff : (ω.pts ∩ boxShell d (N : ℝ) T).ncard ≤
      ((ω.pts ∩ closedCube d N) \ (ω.pts ∩ closedCube d (N - K))).ncard := by
    rw [← hdiff_eq]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hshell_sub)
      (hfinN.subset (Set.inter_subset_inter_right ω.pts sdiff_subset))
  have hncard_le : ((ω.pts ∩ boxShell d (N : ℝ) T).ncard : ℝ) ≤
      ((ω.pts ∩ closedCube d N).ncard : ℝ) - ((ω.pts ∩ closedCube d (N - K)).ncard : ℝ) := by
    have h1 : ((ω.pts ∩ boxShell d (N : ℝ) T).ncard : ℝ) +
        ((ω.pts ∩ closedCube d (N - K)).ncard : ℝ) ≤
        ((ω.pts ∩ closedCube d N).ncard : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hle_diff _).trans_eq hadd_card
    linarith
  have hfactor :
      (((N - K : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (((ω.pts ∩ closedCube d (N - K)).ncard : ℝ) / (2 * ((N - K : ℕ) : ℝ)) ^ d) =
      ((ω.pts ∩ closedCube d (N - K)).ncard : ℝ) / (2 * (N : ℝ)) ^ d := by
    rw [div_pow, mul_pow, mul_pow]
    field_simp [(pow_pos hNpos d).ne', (pow_pos hNKpos d).ne']
  rw [hfactor, ← sub_div]
  exact div_le_div_of_nonneg_right hncard_le (by positivity)

/-- Almost-sure vanishing of fixed-thickness boundary-shell point density for stationary ergodic
point processes with finite intensity. -/
theorem ae_tendsto_windowCount_boxShell_div_zero {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞) (T : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      ((ω.pts ∩ boxShell d (N : ℝ) T).ncard : ℝ) / (2 * (N : ℝ)) ^ d) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_windowCount_closedCube_div hstat herg hfin] with ω hω
  exact tendsto_windowCount_boxShell_div_zero_of_tendsto_density hω T

end PointDensityAndShells

/-! ### 3. Continuous-Averaged Tiling and Almost-Sure Persistent Betti Density -/

section BettiErgodicLimit

/-- Lattice grid vector `2 * m • j` in `EuclideanSpace ℝ (Fin d)`. -/
private def gridVec (d m : ℕ) (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (2 * (m : ℝ)) * (j i : ℝ)

private lemma gridVec_apply (d m : ℕ) (j : Fin d → ℤ) (i : Fin d) :
    gridVec d m j i = (2 * (m : ℝ)) * (j i : ℝ) := rfl

private lemma mem_latticeIndexFinset_of_add_gridVec_mem {d m N : ℕ} (hm : 1 ≤ m) (hNm : m ≤ N)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ halfOpenCube d m) {j : Fin d → ℤ}
    (hj : u + gridVec d m j ∈ halfOpenCube d (N - m)) :
    j ∈ latticeIndexFinset d N := by
  rw [mem_latticeIndexFinset]
  intro i
  have hui := mem_halfOpenCube.mp hu i
  have hji := mem_halfOpenCube.mp hj i
  simp only [PiLp.add_apply, gridVec_apply, Nat.cast_sub hNm] at hji
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.trans hNm
  constructor
  · by_contra hlt
    push Not at hlt
    have hj_le : (j i : ℝ) ≤ -(N : ℝ) - 1 := by
      have : j i ≤ -(N : ℤ) - 1 := by omega
      exact_mod_cast this
    nlinarith
  · by_contra hge
    push Not at hge
    have hj_ge : (N : ℝ) ≤ (j i : ℝ) := by exact_mod_cast hge
    nlinarith

private lemma pairwise_disjoint_gridVec_vadd_halfOpenCube (d m : ℕ) :
    Pairwise (Disjoint on fun j : Fin d → ℤ ↦ gridVec d m j +ᵥ halfOpenCube d m) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨u₁, hu₁, hx₁⟩ ⟨u₂, hu₂, hx₂⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have heq : (gridVec d m j₁ + u₁) i = (gridVec d m j₂ + u₂) i := by
    simpa [vadd_eq_add] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (hx₁.trans hx₂.symm)
  simp only [PiLp.add_apply, gridVec_apply] at heq
  have h1 := mem_halfOpenCube.mp hu₁ i
  have h2 := mem_halfOpenCube.mp hu₂ i
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hstep : (j₁ i : ℝ) + 1 ≤ (j₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hstep : (j₂ i : ℝ) + 1 ≤ (j₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith

private lemma halfOpenCube_subset_biUnion_gridVec_vadd {d m N : ℕ} (hm : 1 ≤ m) (hNm : m ≤ N) :
    halfOpenCube d (N - m) ⊆
      ⋃ j ∈ latticeIndexFinset d N, gridVec d m j +ᵥ halfOpenCube d m := by
  intro x hx
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let j : Fin d → ℤ := fun i ↦ ⌊(x i + (m : ℝ)) / (2 * (m : ℝ))⌋
  let u : EuclideanSpace ℝ (Fin d) := x - gridVec d m j
  have hu : u ∈ halfOpenCube d m := mem_halfOpenCube.mpr fun i ↦ by
    have hfl1 : (j i : ℝ) ≤ (x i + (m : ℝ)) / (2 * (m : ℝ)) := Int.floor_le _
    have hfl2 : (x i + (m : ℝ)) / (2 * (m : ℝ)) < (j i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hm_pos] at hfl1
    rw [div_lt_iff₀ hm_pos] at hfl2
    simp only [u, PiLp.sub_apply, gridVec_apply]
    constructor <;> linarith
  have hadd : u + gridVec d m j = x := sub_add_cancel x (gridVec d m j)
  have hj : j ∈ latticeIndexFinset d N :=
    mem_latticeIndexFinset_of_add_gridVec_mem hm hNm hu (hadd.symm ▸ hx)
  exact mem_iUnion₂.mpr ⟨j, hj, u, hu, by dsimp only; rw [vadd_eq_add, add_comm, hadd]⟩

/-- Periodization integral identity: integrating the sum of indicator-restricted grid shifts over
`u ∈ halfOpenCube d m` equals the integral over `closedCube d (N - m)`. -/
private lemma integral_halfOpenCube_sum_gridVec_indicator {d m N : ℕ} (hm : 1 ≤ m) (hNm : m ≤ N)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IntegrableOn φ (closedCube d (N - m)) volume) :
    ∫ u in halfOpenCube d m,
        (∑ j ∈ latticeIndexFinset d N,
          (halfOpenCube d (N - m)).indicator φ (u + gridVec d m j)) ∂volume =
      ∫ x in closedCube d (N - m), φ x ∂volume := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := (halfOpenCube d (N - m)).indicator φ
  have hψ_int : Integrable ψ volume :=
    (hφ.mono_set (halfOpenCube_subset_closedCube d (N - m))).integrable_indicator
      (measurableSet_halfOpenCube d _)
  rw [integral_finsetSum _ fun j _ ↦ (hψ_int.comp_add_right (gridVec d m j)).integrableOn]
  have hterm_eq (j : Fin d → ℤ) :
      ∫ u in halfOpenCube d m, ψ (u + gridVec d m j) ∂volume =
        ∫ x in (gridVec d m j +ᵥ halfOpenCube d m), ψ x ∂volume := by
    rw [← integral_indicator (measurableSet_halfOpenCube d m),
      ← integral_indicator ((measurableSet_halfOpenCube d m).const_vadd (gridVec d m j))]
    have hind : (halfOpenCube d m).indicator (fun u ↦ ψ (u + gridVec d m j)) =
        fun u ↦ (gridVec d m j +ᵥ halfOpenCube d m).indicator ψ (u + gridVec d m j) := by
      funext u
      have hmem : u + gridVec d m j ∈ gridVec d m j +ᵥ halfOpenCube d m ↔
          u ∈ halfOpenCube d m := by
        simp only [mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨z, hz, hzu⟩ ↦
            add_left_cancel (hzu.trans (add_comm u (gridVec d m j))) ▸ hz,
          fun hu ↦ ⟨u, hu, add_comm (gridVec d m j) u⟩⟩
      by_cases hu : u ∈ halfOpenCube d m
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
    rw [hind, integral_add_right_eq_self]
  simp_rw [hterm_eq]
  rw [← integral_biUnion_finset (latticeIndexFinset d N)
    (fun j _ ↦ (measurableSet_halfOpenCube d m).const_vadd (gridVec d m j))
    ((pairwise_disjoint_gridVec_vadd_halfOpenCube d m).set_pairwise _)
    (fun j _ ↦ hψ_int.integrableOn)]
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ j ∈ latticeIndexFinset d N, gridVec d m j +ᵥ halfOpenCube d m
  have hUm : MeasurableSet U := MeasurableSet.biUnion (latticeIndexFinset d N).countable_toSet
    fun j _ ↦ (measurableSet_halfOpenCube d m).const_vadd (gridVec d m j)
  rw [← integral_indicator hUm]
  have hindU : U.indicator ψ = ψ := funext fun x ↦ by
    by_cases hx : x ∈ halfOpenCube d (N - m)
    · rw [Set.indicator_of_mem (halfOpenCube_subset_biUnion_gridVec_vadd hm hNm hx)]
    · by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
      · simp only [ψ]
        rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hx]
  rw [hindU, integral_indicator (measurableSet_halfOpenCube d (N - m))]
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.mpr (halfOpenCube_subset_closedCube d _), measure_empty],
    volume_closedCube_sdiff_halfOpenCube d (N - m)⟩

/-- Pointwise tiling approximation bound for a single configuration `ω`, tile half-side `m`,
outer cube half-side `N`, and offset `u ∈ halfOpenCube d m`. -/
private lemma abs_windowKClusterBetti_sub_tiling_le {d k R₀ m N : ℕ} {r s : ℝ≥0} (hrs : r ≤ s)
    (hsR₀ : (s : ℝ) < (R₀ : ℝ)) (hm : 2 * R₀ + 1 ≤ m) (hN : 4 * m + R₀ ≤ N)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ halfOpenCube d m) :
    let S_m : Set (EuclideanSpace ℝ (Fin d)) :=
      closedCube d (m + R₀) \ closedCube d (m - 2 * R₀)
    |(windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ) -
      ∑ j ∈ latticeIndexFinset d N,
        (halfOpenCube d (N - m)).indicator
          (fun x ↦ (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs
            (ω.shift x) : ℝ)) (u + gridVec d m j)| ≤
      2 * (∑ j ∈ latticeIndexFinset d N,
        (halfOpenCube d (N - m)).indicator
          (fun x ↦ (((ω.shift x).pts ∩ S_m).ncard : ℝ)) (u + gridVec d m j)) +
      2 * ((ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard : ℝ) := by
  classical
  intro S_m
  let J : Finset (Fin d → ℤ) :=
    (latticeIndexFinset d N).filter fun j ↦ u + gridVec d m j ∈ halfOpenCube d (N - m)
  let C (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
    (u + gridVec d m j) +ᵥ closedCube d (m - R₀)
  let A : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j ∈ J, C j
  have hCb (j : Fin d → ℤ) : IsBounded (C j) :=
    isBounded_vadd _ (isBounded_closedCube d (m - R₀))
  have hAb : IsBounded A := (isBounded_biUnion_finset J).mpr fun j _ ↦ hCb j
  have hA_sub : A ⊆ closedCube d N := by
    intro x hx
    obtain ⟨j, hj, z, hz, rfl⟩ := mem_iUnion₂.mp hx
    have hj' : u + gridVec d m j ∈ halfOpenCube d (N - m) := (Finset.mem_filter.mp hj).2
    refine mem_closedCube.mpr fun i ↦ ?_
    have h1 := mem_halfOpenCube.mp hj' i
    have h2 := mem_closedCube.mp hz i
    have hsub_le : ((m - R₀ : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m R₀)
    rw [Nat.cast_sub (by omega)] at h1
    simp only [PiLp.add_apply] at h1
    simp only [vadd_eq_add, PiLp.add_apply]
    constructor <;> linarith
  have hsep_aux : ∀ (j₁ j₂ : Fin d → ℤ), j₁ ≠ j₂ →
      ∀ x ∈ C j₁, ∀ y ∈ C j₂, (s : ℝ) < dist x y := by
    intro j₁ j₂ hne x hx y hy
    rcases hx with ⟨z₁, hz₁, rfl⟩
    rcases hy with ⟨z₂, hz₂, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    wlog hlt : j₁ i < j₂ i generalizing j₁ j₂ z₁ z₂
    · rw [dist_comm]
      exact this j₂ j₁ hne.symm z₂ hz₂ z₁ hz₁ hi.symm (lt_of_le_of_ne (not_lt.mp hlt) hi.symm)
    have h1 := mem_closedCube.mp hz₁ i
    have h2 := mem_closedCube.mp hz₂ i
    rw [Nat.cast_sub (by omega)] at h1 h2
    have hstep : (j₁ i : ℝ) + 1 ≤ (j₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    let x₁ : EuclideanSpace ℝ (Fin d) := (u + gridVec d m j₁) +ᵥ z₁
    let x₂ : EuclideanSpace ℝ (Fin d) := (u + gridVec d m j₂) +ᵥ z₂
    have hcoord : abs ((x₂ - x₁) i) ≤ dist x₁ x₂ := by
      rw [dist_comm]
      simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x₂ - x₁) i
    have hdiff_ge : 2 * (R₀ : ℝ) ≤ (x₂ - x₁) i := by
      simp only [x₁, x₂, vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, gridVec_apply]
      nlinarith
    have h2R₀ : (s : ℝ) < 2 * (R₀ : ℝ) := by linarith [s.coe_nonneg]
    exact h2R₀.trans_le (hdiff_ge.trans ((le_abs_self _).trans hcoord))
  have hbetti_A :
      (windowKClusterBetti ((isBounded_closedCube d N).subset hA_sub) k r s hrs ω : ℝ) =
        ∑ j ∈ latticeIndexFinset d N,
          (halfOpenCube d (N - m)).indicator
            (fun x ↦ (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs
              (ω.shift x) : ℝ)) (u + gridVec d m j) := by
    have h1 : windowKClusterBetti ((isBounded_closedCube d N).subset hA_sub) k r s hrs ω =
        ∑ j ∈ J, windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs
          (ω.shift (u + gridVec d m j)) := by
      calc
        windowKClusterBetti ((isBounded_closedCube d N).subset hA_sub) k r s hrs ω
            = windowKClusterBetti hAb k r s hrs ω :=
          windowKClusterBetti_congr_set _ hAb rfl k hrs ω
        _ = ∑ j ∈ J, windowKClusterBetti (hCb j) k r s hrs ω :=
          windowKClusterBetti_biUnion_eq_sum J C hCb k hrs
            (fun j₁ _ j₂ _ hne ↦ hsep_aux j₁ j₂ hne) ω
        _ = ∑ j ∈ J, windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs
              (ω.shift (u + gridVec d m j)) :=
          Finset.sum_congr rfl fun j _ ↦
            windowKClusterBetti_vadd_eq_shift (isBounded_closedCube d (m - R₀))
              (u + gridVec d m j) k hrs ω
    rw [h1, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : u + gridVec d m j ∈ halfOpenCube d (N - m) <;> simp [hj]
  have hhalo_sub :
      closedCube d N ∩ minkowskiHalo (closedCube d N \ A) (s : ℝ) ⊆
        boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ) ∪
          ⋃ j ∈ J, (u + gridVec d m j) +ᵥ S_m := by
    rintro x ⟨hxN, hxhalo⟩
    obtain ⟨y, ⟨_, hyNotA⟩, hxy⟩ := mem_minkowskiHalo.mp hxhalo
    by_cases hxsh : x ∈ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)
    · exact Or.inl hxsh
    · right
      have hx_in : ∀ i : Fin d, |x i| < (N : ℝ) - ((3 * m + R₀ : ℕ) : ℝ) := fun i ↦ by
        by_contra hge
        push Not at hge
        exact hxsh (mem_boxShell.mpr ⟨mem_closedCube.mp hxN, i, hge⟩)
      have hcoord_xy (i : Fin d) : |x i - y i| < (R₀ : ℝ) := by
        have h1 : |x i - y i| ≤ dist x y := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        exact (h1.trans hxy).trans_lt hsR₀
      have hy_in : ∀ i : Fin d, |y i| < (N : ℝ) - 3 * (m : ℝ) := fun i ↦ by
        have h1 := hx_in i
        have h2 := hcoord_xy i
        have htri : |y i| ≤ |x i| + |x i - y i| := by
          simpa [sub_sub_cancel] using abs_sub (x i) (x i - y i)
        push_cast at h1
        linarith
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by have : 1 ≤ m := (by omega); positivity
      let j : Fin d → ℤ := fun i ↦ ⌊(y i - u i + (m : ℝ)) / (2 * (m : ℝ))⌋
      have hy_tile : y - (u + gridVec d m j) ∈ halfOpenCube d m := mem_halfOpenCube.mpr fun i ↦ by
        have hfl1 : (j i : ℝ) ≤ (y i - u i + (m : ℝ)) / (2 * (m : ℝ)) := Int.floor_le _
        have hfl2 : (y i - u i + (m : ℝ)) / (2 * (m : ℝ)) < (j i : ℝ) + 1 := Int.lt_floor_add_one _
        rw [le_div_iff₀ hm_pos] at hfl1
        rw [div_lt_iff₀ hm_pos] at hfl2
        simp only [PiLp.sub_apply, PiLp.add_apply, gridVec_apply]
        constructor <;> linarith
      have hcenter_in : u + gridVec d m j ∈ halfOpenCube d (N - m) :=
        mem_halfOpenCube.mpr fun i ↦ by
          have h1 := abs_lt.mp (hy_in i)
          have h2 := mem_halfOpenCube.mp hy_tile i
          simp only [PiLp.sub_apply, PiLp.add_apply, gridVec_apply] at h2 ⊢
          rw [Nat.cast_sub (by omega)]
          constructor <;> linarith
      have hjJ : j ∈ J := Finset.mem_filter.mpr
        ⟨mem_latticeIndexFinset_of_add_gridVec_mem (by omega) (by omega) hu hcenter_in, hcenter_in⟩
      refine mem_iUnion₂.mpr ⟨j, hjJ, x - (u + gridVec d m j), ?_, add_sub_cancel _ _⟩
      refine ⟨mem_closedCube.mpr fun i ↦ ?_, fun hx_small ↦ hyNotA (mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩)⟩
      · have h1 := mem_halfOpenCube.mp hy_tile i
        have h2 := abs_lt.mp (hcoord_xy i)
        simp only [PiLp.sub_apply, PiLp.add_apply, gridVec_apply, Nat.cast_add] at h1 ⊢
        constructor <;> linarith
      · refine ⟨y - (u + gridVec d m j), mem_closedCube.mpr fun i ↦ ?_, add_sub_cancel _ _⟩
        have h1 := mem_closedCube.mp hx_small i
        have h2 := abs_lt.mp (hcoord_xy i)
        rw [Nat.cast_sub (by omega)] at h1 ⊢
        simp only [PiLp.sub_apply, PiLp.add_apply, gridVec_apply, Nat.cast_mul, Nat.cast_ofNat]
          at h1 ⊢
        constructor <;> linarith
  have hE_bdd : IsBounded (boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ) ∪
      ⋃ j ∈ J, (u + gridVec d m j) +ᵥ S_m) :=
    (isBounded_boxShell d _ _).union ((isBounded_biUnion_finset J).mpr fun j _ ↦
      isBounded_vadd _ ((isBounded_closedCube d (m + R₀)).subset sdiff_subset))
  have hncard_union :
      (ω.pts ∩ (⋃ j ∈ J, (u + gridVec d m j) +ᵥ S_m)).ncard ≤
        ∑ j ∈ J, ((ω.shift (u + gridVec d m j)).pts ∩ S_m).ncard := by
    simp_rw [← ncard_inter_vadd_eq_shift]
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hstab_real :
      |(windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ) -
        (windowKClusterBetti ((isBounded_closedCube d N).subset hA_sub) k r s hrs ω : ℝ)| ≤
      2 * ((ω.pts ∩ (closedCube d N ∩ minkowskiHalo (closedCube d N \ A) (s : ℝ))).ncard : ℝ) := by
    exact_mod_cast abs_windowKClusterBetti_sub_of_subset (isBounded_closedCube d N) hA_sub k hrs ω
  have hncard_halo :
      ((ω.pts ∩ (closedCube d N ∩ minkowskiHalo (closedCube d N \ A) (s : ℝ))).ncard : ℝ) ≤
        ((ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard : ℝ) +
          ∑ j ∈ J, (((ω.shift (u + gridVec d m j)).pts ∩ S_m).ncard : ℝ) := by
    have h1 : (ω.pts ∩ (closedCube d N ∩ minkowskiHalo (closedCube d N \ A) (s : ℝ))).ncard ≤
        (ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard +
          (ω.pts ∩ ⋃ j ∈ J, (u + gridVec d m j) +ᵥ S_m).ncard := by
      calc
        (ω.pts ∩ (closedCube d N ∩ minkowskiHalo (closedCube d N \ A) (s : ℝ))).ncard
            ≤ (ω.pts ∩ (boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ) ∪
                ⋃ j ∈ J, (u + gridVec d m j) +ᵥ S_m)).ncard :=
          Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hhalo_sub) (ω.finite_inter hE_bdd)
        _ ≤ (ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard +
              (ω.pts ∩ ⋃ j ∈ J, (u + gridVec d m j) +ᵥ S_m).ncard := by
          rw [Set.inter_union_distrib_left]; exact Set.ncard_union_le _ _
    exact_mod_cast h1.trans (Nat.add_le_add_left hncard_union _)
  have hsum_ind_g :
      ∑ j ∈ J, (((ω.shift (u + gridVec d m j)).pts ∩ S_m).ncard : ℝ) =
        ∑ j ∈ latticeIndexFinset d N,
          (halfOpenCube d (N - m)).indicator
            (fun x ↦ (((ω.shift x).pts ∩ S_m).ncard : ℝ)) (u + gridVec d m j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : u + gridVec d m j ∈ halfOpenCube d (N - m) <;> simp [hj]
  rw [← hbetti_A]
  rw [hsum_ind_g] at hncard_halo
  linarith

/-- Orbit slice `x ↦ f (ω.shift x)` of a bounded window observable is integrable on every
`closedCube d M`. -/
private lemma integrableOn_shift_of_measurable_of_le_ncard {d M L : ℕ}
    {f : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_le : ∀ ω, f ω ≤ ((ω.pts ∩ closedCube d L).ncard : ℝ))
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ f (ω.shift x)) (closedCube d M) volume := by
  have hmeas_slice : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ f (ω.shift x) :=
    hf_meas.comp ((measurable_uncurry_pointConfig_shift d).comp
      (measurable_id.prodMk measurable_const))
  refine (integrableOn_const (C := ((ω.pts ∩ closedCube d (M + L)).ncard : ℝ))
    (hs := (isBounded_closedCube d M).measure_lt_top.ne)).mono'
    hmeas_slice.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedCube d M)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]
  refine (hf_le (ω.shift x)).trans ?_
  rw [← ncard_inter_vadd_eq_shift]
  have hsub : x +ᵥ closedCube d L ⊆ closedCube d (M + L) := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_closedCube.mpr fun i ↦ ?_
    have h1 := mem_closedCube.mp hx i
    have h2 := mem_closedCube.mp hz i
    simp only [vadd_eq_add, PiLp.add_apply, Nat.cast_add]
    constructor <;> linarith
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hsub)
    (ω.finite_inter (isBounded_closedCube d (M + L)))

/-- Integrated continuous-averaged tiling inequality for `windowKClusterBetti` on `closedCube d N`
comparing against the spatial averages `addActionSetAvg` of the tile observable `f_m` and tile
boundary count `g_m`. -/
private lemma abs_windowKClusterBetti_div_sub_avg_le {d k R₀ m N : ℕ} {r s : ℝ≥0} (hrs : r ≤ s)
    (hsR₀ : (s : ℝ) < (R₀ : ℝ)) (hm : 2 * R₀ + 1 ≤ m) (hN : 4 * m + R₀ ≤ N)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    let f_m : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun ω' ↦ (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs ω' : ℝ)
    let S_m : Set (EuclideanSpace ℝ (Fin d)) :=
      closedCube d (m + R₀) \ closedCube d (m - 2 * R₀)
    let g_m : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun ω' ↦ ((ω'.pts ∩ S_m).ncard : ℝ)
    |(windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ) / (2 * (N : ℝ)) ^ d -
      (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift f_m ω /
          (2 * (m : ℝ)) ^ d)| ≤
      2 * (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift g_m ω /
          (2 * (m : ℝ)) ^ d) +
      2 * (((ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard : ℝ) /
        (2 * (N : ℝ)) ^ d) := by
  intro f_m S_m g_m
  have hSb : IsBounded S_m := (isBounded_closedCube d (m + R₀)).subset sdiff_subset
  have hSm : MeasurableSet S_m :=
    (measurableSet_closedCube d (m + R₀)).diff (measurableSet_closedCube d (m - 2 * R₀))
  have hf_meas : Measurable f_m :=
    measurable_from_nat.comp (measurable_windowKClusterBetti (isBounded_closedCube d (m - R₀))
      (measurableSet_closedCube d (m - R₀)) k hrs)
  have hg_meas : Measurable g_m := by
    simpa [g_m, windowCount_def, Function.comp_def] using
      measurable_from_nat.comp (measurable_windowCount_of_isBounded hSb hSm)
  have hf_int : IntegrableOn (fun x ↦ f_m (ω.shift x)) (closedCube d (N - m)) volume :=
    integrableOn_shift_of_measurable_of_le_ncard hf_meas (fun _ ↦ Nat.cast_nonneg _)
      (fun ω' ↦ by
        dsimp only [f_m]
        exact_mod_cast windowKClusterBetti_le_ncard (isBounded_closedCube d (m - R₀)) k hrs ω') ω
  have hg_int : IntegrableOn (fun x ↦ g_m (ω.shift x)) (closedCube d (N - m)) volume :=
    integrableOn_shift_of_measurable_of_le_ncard hg_meas (fun _ ↦ Nat.cast_nonneg _)
      (fun ω' ↦ by
        dsimp only [g_m]
        exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right ω'.pts sdiff_subset)
          (ω'.finite_inter (isBounded_closedCube d (m + R₀)))) ω
  let C_N : ℝ := (windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ)
  let E_N : ℝ := ((ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard : ℝ)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    ∑ j ∈ latticeIndexFinset d N,
      (halfOpenCube d (N - m)).indicator (fun x ↦ f_m (ω.shift x)) (u + gridVec d m j)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    ∑ j ∈ latticeIndexFinset d N,
      (halfOpenCube d (N - m)).indicator (fun x ↦ g_m (ω.shift x)) (u + gridVec d m j)
  have hF_int : IntegrableOn F (halfOpenCube d m) volume :=
    integrable_finsetSum _ fun j _ ↦
      (((hf_int.mono_set (halfOpenCube_subset_closedCube d (N - m))).integrable_indicator
        (measurableSet_halfOpenCube d (N - m))).comp_add_right (gridVec d m j)).integrableOn
  have hG_int : IntegrableOn G (halfOpenCube d m) volume :=
    integrable_finsetSum _ fun j _ ↦
      (((hg_int.mono_set (halfOpenCube_subset_closedCube d (N - m))).integrable_indicator
        (measurableSet_halfOpenCube d (N - m))).comp_add_right (gridVec d m j)).integrableOn
  have hconst_int (c : ℝ) : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c)
      (halfOpenCube d m) volume :=
    integrableOn_const (C := c) (hs := (isBounded_halfOpenCube d m).measure_lt_top.ne)
  have hint_abs :
      |∫ u in halfOpenCube d m, (C_N - F u) ∂volume| ≤
        ∫ u in halfOpenCube d m, (2 * G u + 2 * E_N) ∂volume := by
    calc
      |∫ u in halfOpenCube d m, (C_N - F u) ∂volume|
          ≤ ∫ u in halfOpenCube d m, |C_N - F u| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ u in halfOpenCube d m, (2 * G u + 2 * E_N) ∂volume :=
        setIntegral_mono_on ((hconst_int C_N).sub hF_int).abs
          ((hG_int.const_mul 2).add (hconst_int (2 * E_N)))
          (measurableSet_halfOpenCube d m)
          (fun u hu ↦ abs_windowKClusterBetti_sub_tiling_le hrs hsR₀ hm hN ω hu)
  have hvol_m : volume.real (halfOpenCube d m) = (2 * (m : ℝ)) ^ d := by
    rw [Measure.real_def, volume_halfOpenCube, Subadditive.cubeVol_apply,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_sub (hconst_int C_N) hF_int, integral_add (hG_int.const_mul 2) (hconst_int _),
    integral_const_mul, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hvol_m,
    integral_halfOpenCube_sum_gridVec_indicator (by omega) (by omega) hf_int,
    integral_halfOpenCube_sum_gridVec_indicator (by omega) (by omega) hg_int,
    setIntegral_closedCube_eq_mul_addActionSetAvg (by omega) f_m ω,
    setIntegral_closedCube_eq_mul_addActionSetAvg (by omega) g_m ω] at hint_abs
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by have : 1 ≤ m := (by omega); positivity
  have hm_pos : (0 : ℝ) < (2 * (m : ℝ)) ^ d := by positivity
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by have : 1 ≤ N := (by omega); positivity
  have hN_pos : (0 : ℝ) < (2 * (N : ℝ)) ^ d := by positivity
  have hden_pos : (0 : ℝ) < (2 * (m : ℝ)) ^ d * (2 * (N : ℝ)) ^ d := mul_pos hm_pos hN_pos
  have hdiv :
      |((2 * (m : ℝ)) ^ d * C_N - (2 * ((N - m : ℕ) : ℝ)) ^ d *
          addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift f_m ω) /
        ((2 * (m : ℝ)) ^ d * (2 * (N : ℝ)) ^ d)| ≤
      (2 * ((2 * ((N - m : ℕ) : ℝ)) ^ d *
          addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift g_m ω) +
        (2 * (m : ℝ)) ^ d * (2 * E_N)) /
        ((2 * (m : ℝ)) ^ d * (2 * (N : ℝ)) ^ d) := by
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hint_abs hden_pos.le
  have hlhs_eq :
      ((2 * (m : ℝ)) ^ d * C_N - (2 * ((N - m : ℕ) : ℝ)) ^ d *
          addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift f_m ω) /
        ((2 * (m : ℝ)) ^ d * (2 * (N : ℝ)) ^ d) =
      C_N / (2 * (N : ℝ)) ^ d - (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift f_m ω /
          (2 * (m : ℝ)) ^ d) := by
    simp only [div_pow, mul_pow]
    field_simp [hm_pos.ne', hN_pos.ne', (pow_pos hm_rpos d).ne', (pow_pos hN_rpos d).ne']
  have hrhs_eq :
      (2 * ((2 * ((N - m : ℕ) : ℝ)) ^ d *
          addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift g_m ω) +
        (2 * (m : ℝ)) ^ d * (2 * E_N)) /
        ((2 * (m : ℝ)) ^ d * (2 * (N : ℝ)) ^ d) =
      2 * (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift g_m ω /
          (2 * (m : ℝ)) ^ d) + 2 * (E_N / (2 * (N : ℝ)) ^ d) := by
    simp only [div_pow, mul_pow]
    field_simp [hm_pos.ne', hN_pos.ne', (pow_pos hm_rpos d).ne', (pow_pos hN_rpos d).ne']
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- **Almost-sure integer-scale persistent Betti density convergence**: for every stationary ergodic
point process `P` on `EuclideanSpace ℝ (Fin d)` with finite intensity and every `k : ℕ`, `r ≤ s`,
`windowKClusterBetti (closedCube d N) ω / (2 * N)^d → limitingKClusterBetti P k r s hrs`
almost surely as `N → ∞`. -/
theorem ae_tendsto_windowKClusterBetti_closedCube_div {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ) / (2 * (N : ℝ)) ^ d)
      atTop (𝓝 (limitingKClusterBetti P k r s hrs)) := by
  let R₀ : ℕ := ⌈(s : ℝ)⌉₊ + 1
  have hsR₀ : (s : ℝ) < (R₀ : ℝ) := by
    have := Nat.le_ceil (s : ℝ); simp only [R₀, Nat.cast_add, Nat.cast_one]; linarith
  let lam : ℝ := (∫⁻ ω', ((ω'.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal
  let β : ℝ := limitingKClusterBetti P k r s hrs
  let f (m : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ :=
    (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs ω : ℝ)
  let S (m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    closedCube d (m + R₀) \ closedCube d (m - 2 * R₀)
  let g (m : ℕ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) : ℝ := ((ω.pts ∩ S m).ncard : ℝ)
  have hf_ae : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun N : ℕ ↦ addActionSetAvg volume (closedCube d N) PointConfig.shift (f m) ω)
        atTop (𝓝 (expectedClosedCubeBetti P k r s hrs (m - R₀))) := by
    rw [ae_all_iff]; intro m; rw [expectedClosedCubeBetti_def]
    exact ae_tendsto_addActionSetAvg_closedCube hstat herg
      (integrable_windowKClusterBetti hstat hfin (isBounded_closedCube d (m - R₀))
        (measurableSet_closedCube d (m - R₀)) k hrs)
  have hg_ae : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun N : ℕ ↦ addActionSetAvg volume (closedCube d N) PointConfig.shift (g m) ω)
        atTop (𝓝 (lam * volume.real (S m))) := by
    rw [ae_all_iff]; intro m
    have hSb : IsBounded (S m) := (isBounded_closedCube d (m + R₀)).subset sdiff_subset
    have hSm : MeasurableSet (S m) :=
      (measurableSet_closedCube d (m + R₀)).diff (measurableSet_closedCube d (m - 2 * R₀))
    simpa only [integral_windowCount_real hstat hfin hSb hSm] using
      ae_tendsto_addActionSetAvg_closedCube hstat herg
        (integrable_windowCount_real hstat hfin hSb hSm)
  have hf_exp_lim : Tendsto (fun m : ℕ ↦
      expectedClosedCubeBetti P k r s hrs (m - R₀) / (2 * (m : ℝ)) ^ d) atTop (𝓝 β) := by
    have hsub_t : Tendsto (fun m : ℕ ↦ m - R₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + R₀, fun m hm ↦ by omega⟩
    have hprod : Tendsto (fun m : ℕ ↦
        (((m - R₀ : ℕ) : ℝ) / (m : ℝ)) ^ d *
          (expectedClosedCubeBetti P k r s hrs (m - R₀) / Subadditive.cubeVol d (m - R₀)))
        atTop (𝓝 (1 ^ d * β)) :=
      ((tendsto_nat_sub_div_self R₀).pow d).mul
        ((tendsto_expectedClosedCubeBetti_div hstat hfin k hrs).comp hsub_t)
    rw [one_pow, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (R₀ + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by have : 1 ≤ m := (by omega); positivity
    have hmR_pos : (0 : ℝ) < ((m - R₀ : ℕ) : ℝ) := by have : 1 ≤ m - R₀ := (by omega); positivity
    rw [Subadditive.cubeVol_apply, div_pow, mul_pow, mul_pow]
    field_simp [(pow_pos hm_pos d).ne', (pow_pos hmR_pos d).ne']
  have hS_vol_lim : Tendsto (fun m : ℕ ↦
      2 * (lam * volume.real (S m) / (2 * (m : ℝ)) ^ d)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun m : ℕ ↦
        2 * lam * ((((m + R₀ : ℕ) : ℝ) / (m : ℝ)) ^ d -
          (((m - 2 * R₀ : ℕ) : ℝ) / (m : ℝ)) ^ d)) atTop (𝓝 0) := by
      simpa only [one_pow, sub_self, mul_zero] using
        (((tendsto_nat_add_div_self R₀).pow d).sub
          ((tendsto_nat_sub_div_self (2 * R₀)).pow d)).const_mul (2 * lam)
    refine hzero.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * R₀ + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by have : 1 ≤ m := (by omega); positivity
    have hvol_S : volume.real (S m) =
        (2 * ((m + R₀ : ℕ) : ℝ)) ^ d - (2 * ((m - 2 * R₀ : ℕ) : ℝ)) ^ d := by
      rw [Measure.real_def, measure_sdiff (monotone_closedCube d (by omega))
          (measurableSet_closedCube d (m - 2 * R₀)).nullMeasurableSet
          (isBounded_closedCube d (m - 2 * R₀)).measure_lt_top.ne,
        volume_closedCube, volume_closedCube, Subadditive.cubeVol_apply,
        Subadditive.cubeVol_apply, ENNReal.toReal_sub_of_le
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (by omega : 2 * (m - 2 * R₀) ≤ 2 * (m + R₀))) d))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [hvol_S, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
    field_simp [(pow_pos hm_pos d).ne']
  filter_upwards [ae_tendsto_windowCount_closedCube_div hstat herg hfin, hf_ae, hg_ae] with
    ω hdens hfω hgω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm_ge, hm_betti, hm_err⟩ := ((eventually_ge_atTop (2 * R₀ + 1)).and
    ((hf_exp_lim.eventually (Metric.ball_mem_nhds β (by linarith : 0 < ε / 3))).and
      (hS_vol_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 3))))).exists
  have hm_betti' : |expectedClosedCubeBetti P k r s hrs (m - R₀) / (2 * (m : ℝ)) ^ d - β| <
      ε / 3 := by simpa [Metric.mem_ball, Real.dist_eq] using hm_betti
  have hsub_N : Tendsto (fun N : ℕ ↦ N - m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m, fun N hN ↦ by omega⟩
  have hA_lim : Tendsto (fun N : ℕ ↦
      (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift (f m) ω /
          (2 * (m : ℝ)) ^ d))
      atTop (𝓝 (expectedClosedCubeBetti P k r s hrs (m - R₀) / (2 * (m : ℝ)) ^ d)) := by
    simpa only [Function.comp_def, one_pow, one_mul] using
      ((tendsto_nat_sub_div_self m).pow d).mul (((hfω m).comp hsub_N).div_const _)
  have hB_lim : Tendsto (fun N : ℕ ↦
      2 * (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift (g m) ω /
          (2 * (m : ℝ)) ^ d) +
      2 * (((ω.pts ∩ boxShell d (N : ℝ) ((3 * m + R₀ : ℕ) : ℝ)).ncard : ℝ) /
        (2 * (N : ℝ)) ^ d))
      atTop (𝓝 (2 * (lam * volume.real (S m) / (2 * (m : ℝ)) ^ d))) := by
    have hG_lim : Tendsto (fun N : ℕ ↦
        2 * (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
          (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift (g m) ω /
            (2 * (m : ℝ)) ^ d))
        atTop (𝓝 (2 * (lam * volume.real (S m) / (2 * (m : ℝ)) ^ d))) := by
      simpa only [Function.comp_def, one_pow, mul_one] using
        (((tendsto_nat_sub_div_self m).pow d).const_mul 2).mul (((hgω m).comp hsub_N).div_const _)
    simpa only [mul_zero, add_zero] using
      hG_lim.add ((tendsto_windowCount_boxShell_div_zero_of_tendsto_density hdens _).const_mul 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (4 * m + R₀)).and
    ((hA_lim.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 6))).and
      (hB_lim.eventually (gt_mem_nhds (by linarith :
        2 * (lam * volume.real (S m) / (2 * (m : ℝ)) ^ d) < ε / 2)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN_ge, hN_A, hN_B⟩ := hN₀ N hN
  have hN_A' : |(((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
      (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift (f m) ω /
        (2 * (m : ℝ)) ^ d) -
      expectedClosedCubeBetti P k r s hrs (m - R₀) / (2 * (m : ℝ)) ^ d| < ε / 6 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hN_A
  have htile := abs_windowKClusterBetti_div_sub_avg_le (k := k) hrs hsR₀ hm_ge hN_ge ω
  rw [Real.dist_eq]
  have htri1 := abs_sub_le
    ((windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ) / (2 * (N : ℝ)) ^ d)
    ((((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
      (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift (f m) ω /
        (2 * (m : ℝ)) ^ d)) β
  have htri2 := abs_sub_le
    ((((N - m : ℕ) : ℝ) / (N : ℝ)) ^ d *
      (addActionSetAvg volume (closedCube d (N - m)) PointConfig.shift (f m) ω /
        (2 * (m : ℝ)) ^ d))
    (expectedClosedCubeBetti P k r s hrs (m - R₀) / (2 * (m : ℝ)) ^ d) β
  linarith

private lemma tendsto_two_mul_floor_div :
    Tendsto (fun L : ℝ ↦ (2 * (⌊L / 2⌋₊ : ℝ)) / L) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun L : ℝ ↦ 1 - 2 / L) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hlt := Nat.sub_one_lt_floor (L / 2)
    rw [le_div_iff₀ hL, show (1 - 2 / L) * L = L - 2 by field_simp]; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hle := Nat.floor_le (by positivity : (0 : ℝ) ≤ L / 2)
    rw [div_le_iff₀ hL]; linarith

private lemma tendsto_two_mul_floor_add_one_div :
    Tendsto (fun L : ℝ ↦ (2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) / L) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ ↦ (2 * (⌊L / 2⌋₊ : ℝ)) / L + 2 / L) atTop (𝓝 (1 + 0)) :=
    tendsto_two_mul_floor_div.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  push_cast; field_simp [hL.ne']

/-- **Almost-sure continuous-scale persistent Betti density convergence**: for every stationary
ergodic point process `P` on `EuclideanSpace ℝ (Fin d)` with finite intensity and every `k : ℕ`,
`r ≤ s`, `L^{-d} * windowKClusterBetti (centeredBox d L) ω → limitingKClusterBetti P k r s hrs`
almost surely as `L → ∞`. -/
theorem ae_tendsto_windowKClusterBetti_centeredBox_div {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℝ ↦
      (L ^ d)⁻¹ * (windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ))
      atTop (𝓝 (limitingKClusterBetti P k r s hrs)) := by
  let R₀ : ℕ := ⌈(s : ℝ)⌉₊ + 1
  have hsR₀ : (s : ℝ) < (R₀ : ℝ) := by
    have := Nat.le_ceil (s : ℝ); simp only [R₀, Nat.cast_add, Nat.cast_one]; linarith
  filter_upwards [ae_tendsto_windowCount_closedCube_div hstat herg hfin,
    ae_tendsto_windowKClusterBetti_closedCube_div hstat herg hfin k hrs] with ω hdens hbetti
  have hfloor : Tendsto (fun L : ℝ ↦ ⌊L / 2⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * (N : ℝ), fun L hL ↦ Nat.le_floor (by linarith)⟩
  have hmain : Tendsto (fun L : ℝ ↦
      (L ^ d)⁻¹ * (windowKClusterBetti (isBounded_closedCube d ⌊L / 2⌋₊) k r s hrs ω : ℝ))
      atTop (𝓝 (limitingKClusterBetti P k r s hrs)) := by
    have hprod : Tendsto (fun L : ℝ ↦
        ((2 * (⌊L / 2⌋₊ : ℝ)) / L) ^ d *
          ((windowKClusterBetti (isBounded_closedCube d ⌊L / 2⌋₊) k r s hrs ω : ℝ) /
            (2 * (⌊L / 2⌋₊ : ℝ)) ^ d))
        atTop (𝓝 (1 ^ d * limitingKClusterBetti P k r s hrs)) :=
      (tendsto_two_mul_floor_div.pow d).mul (hbetti.comp hfloor)
    rw [one_pow, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    have hn_pos : (0 : ℝ) < (⌊L / 2⌋₊ : ℝ) := by
      have : 1 ≤ ⌊L / 2⌋₊ := Nat.floor_pos.mpr (by linarith); positivity
    have hL_pos : (0 : ℝ) < L := by linarith
    rw [div_pow]
    field_simp [(pow_pos hL_pos d).ne',
      (pow_pos (by positivity : (0 : ℝ) < 2 * (⌊L / 2⌋₊ : ℝ)) d).ne']
  have herr_lim : Tendsto (fun L : ℝ ↦
      2 * ((2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) / L) ^ d *
        (((ω.pts ∩ boxShell d ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ) ((2 + R₀ : ℕ) : ℝ)).ncard : ℝ) /
          (2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) ^ d)) atTop (𝓝 0) := by
    have hsh := (tendsto_windowCount_boxShell_div_zero_of_tendsto_density hdens
      ((2 + R₀ : ℕ) : ℝ)).comp ((tendsto_add_atTop_nat 1).comp hfloor)
    simpa only [Function.comp_def, one_pow, mul_one, mul_zero] using
      (((tendsto_two_mul_floor_add_one_div.pow d).const_mul 2).mul hsh)
  have hdiff_bound : ∀ᶠ L : ℝ in atTop,
      ‖(L ^ d)⁻¹ * (windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
        (L ^ d)⁻¹ * (windowKClusterBetti (isBounded_closedCube d ⌊L / 2⌋₊) k r s hrs ω : ℝ)‖ ≤
      2 * ((2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) / L) ^ d *
        (((ω.pts ∩ boxShell d ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ) ((2 + R₀ : ℕ) : ℝ)).ncard : ℝ) /
          (2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) ^ d) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
    set N := ⌊L / 2⌋₊
    have hL_pos : (0 : ℝ) < L := by linarith
    have hsub1 : closedCube d N ⊆ centeredBox d L := by
      rw [← centeredBox_two_mul_nat d N]
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ L / 2)
      exact monotone_centeredBox d (by linarith)
    have hsub2 : centeredBox d L ⊆ closedCube d (N + 1) := by
      rw [← centeredBox_two_mul_nat d (N + 1)]
      have := Nat.lt_floor_add_one (L / 2)
      exact monotone_centeredBox d (by push_cast at this ⊢; linarith)
    have hhalo_sub : centeredBox d L ∩ minkowskiHalo (centeredBox d L \ closedCube d N) (s : ℝ) ⊆
        boxShell d ((N + 1 : ℕ) : ℝ) ((2 + R₀ : ℕ) : ℝ) := by
      refine (inter_minkowskiHalo_sdiff_closedCube_subset N (s : ℝ)).trans ?_
      intro x hx
      rcases hx with ⟨hxL, hxNotN⟩ | hxsh
      · refine mem_boxShell.mpr ⟨mem_closedCube.mp (hsub2 hxL), ?_⟩
        simp only [mem_closedCube, not_forall] at hxNotN
        obtain ⟨i, hi⟩ := hxNotN
        have habs : (N : ℝ) < |x i| := by
          rw [lt_abs]; by_contra hnot; push Not at hnot; exact hi ⟨by linarith [hnot.2], hnot.1⟩
        exact ⟨i, by push_cast; linarith⟩
      · obtain ⟨hxN, i, hi⟩ := mem_boxShell.mp hxsh
        exact mem_boxShell.mpr
          ⟨mem_closedCube.mp (monotone_closedCube d (Nat.le_succ N) (mem_closedCube.mpr hxN)),
            i, by push_cast; linarith⟩
    have hstab_real :
        |(windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
          (windowKClusterBetti (isBounded_closedCube d N) k r s hrs ω : ℝ)| ≤
        2 * ((ω.pts ∩ boxShell d ((N + 1 : ℕ) : ℝ) ((2 + R₀ : ℕ) : ℝ)).ncard : ℝ) := by
      have h1 : |(windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
          (windowKClusterBetti ((isBounded_centeredBox d L).subset hsub1) k r s hrs ω : ℝ)| ≤
          2 * ((ω.pts ∩ (centeredBox d L ∩
            minkowskiHalo (centeredBox d L \ closedCube d N) (s : ℝ))).ncard : ℝ) := by
        exact_mod_cast abs_windowKClusterBetti_sub_of_subset (isBounded_centeredBox d L) hsub1
          k hrs ω
      rw [windowKClusterBetti_congr_set _ (isBounded_closedCube d N) rfl] at h1
      have h2 : ((ω.pts ∩ (centeredBox d L ∩
          minkowskiHalo (centeredBox d L \ closedCube d N) (s : ℝ))).ncard : ℝ) ≤
          ((ω.pts ∩ boxShell d ((N + 1 : ℕ) : ℝ) ((2 + R₀ : ℕ) : ℝ)).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hhalo_sub)
          (ω.finite_inter (isBounded_boxShell d _ _))
      linarith
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hN1_pos : (0 : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by positivity
    have hrhs_eq :
        2 * ((2 * ((N + 1 : ℕ) : ℝ)) / L) ^ d *
          (((ω.pts ∩ boxShell d ((N + 1 : ℕ) : ℝ) ((2 + R₀ : ℕ) : ℝ)).ncard : ℝ) /
            (2 * ((N + 1 : ℕ) : ℝ)) ^ d) =
        (L ^ d)⁻¹ * (2 * ((ω.pts ∩ boxShell d ((N + 1 : ℕ) : ℝ)
          ((2 + R₀ : ℕ) : ℝ)).ncard : ℝ)) := by
      rw [div_pow]; field_simp [(pow_pos hL_pos d).ne', (pow_pos hN1_pos d).ne']
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_left hstab_real (by positivity)
  simpa using (squeeze_zero_norm' hdiff_bound herr_lim).add hmain

end BettiErgodicLimit

/-! ### 4. Almost-Sure Vague Convergence (`thm:limit_pd`, Part 2) -/

section ErgodicVagueLimit

/-- Coerce a nonnegative rational to `ℝ≥0`. -/
private def ratNN (q : ℚ) (hq : 0 ≤ q) : ℝ≥0 :=
  ⟨(q : ℝ), by exact_mod_cast hq⟩

private lemma ratNN_le {q₁ q₂ : ℚ} (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (h : q₁ ≤ q₂) :
    ratNN q₁ h₁ ≤ ratNN q₂ h₂ :=
  NNReal.coe_le_coe.mp (Rat.cast_le.mpr h)

private lemma hpIocRect_eq_setOf (r₁ r₂ s₁ s₂ : ℝ≥0) :
    hpIocRect (r₁ : ℝ) (r₂ : ℝ) (s₁ : ℝ) (s₂ : ℝ) =
      {p : PersistenceHalfPlane | (r₁ : ℝ) < p.1.1 ∧ p.1.1 ≤ (r₂ : ℝ) ∧
        (s₁ : ℝ) < p.1.2 ∧ p.1.2 ≤ (s₂ : ℝ)} := by
  ext p; simp [mem_hpIocRect]

private lemma hpIicIocRect_eq_setOf (r s₁ s₂ : ℝ≥0) :
    hpIicIocRect (r : ℝ) (s₁ : ℝ) (s₂ : ℝ) =
      {p : PersistenceHalfPlane | p.1.1 ≤ (r : ℝ) ∧ (s₁ : ℝ) < p.1.2 ∧ p.1.2 ≤ (s₂ : ℝ)} := by
  ext p; simp [mem_hpIicIocRect]

/-- Vague convergence of `scaledKClusterDiagramMeasure d k L ω` as `L → ∞` is equivalent to vague
convergence of the explicit `ℝ≥0`-rescaled diagram measures
`(L ^ d)⁻¹.toNNReal • kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω`. -/
private lemma tendsto_scaledKClusterDiagramMeasure_iff_smul {d k : ℕ}
    (ω : PointConfig (EuclideanSpace ℝ (Fin d)))
    (μ : LocallyFiniteMeasure PersistenceHalfPlane) :
    Tendsto (fun L : ℝ ↦ scaledKClusterDiagramMeasure d k L ω) atTop (𝓝 μ) ↔
      Tendsto (fun L : ℝ ↦
        (L ^ d)⁻¹.toNNReal • kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω)
        atTop (𝓝 μ) := by
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto,
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun f ↦ tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [integral_scaledKClusterDiagramMeasure hL ω f, LocallyFiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg hL.le d))]

/-- **Theorem 6.5 (`thm:limit_pd`), almost-sure ergodic vague convergence (sharp finite-intensity
form)**: for every stationary ergodic point process `P` in `ℝ^d` with finite intensity and every
`k : ℕ`, `L^{-d} ξ^{(k)}(ω ∩ Q_L) → limitingKClusterDiagramMeasure P k` vaguely in
`LocallyFiniteMeasure PersistenceHalfPlane` for `P`-almost every `ω`. -/
theorem tendsto_scaledKClusterDiagramMeasure_ae {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℝ ↦ scaledKClusterDiagramMeasure d k L ω) atTop
      (𝓝 (limitingKClusterDiagramMeasure P k)) := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [limitingKClusterDiagramMeasure_dim_zero hstat hfin k,
      tendsto_scaledKClusterDiagramMeasure_iff_smul]
    simp only [kClusterWindowDiagramMeasure_dim_zero, smul_zero]
    exact tendsto_const_nhds
  · let lamENN : ℝ≥0∞ := ∫⁻ ω', ((ω'.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P
    let M₁ : ℝ≥0 := lamENN.toNNReal
    let M₂ : ℝ≥0 := M₁ + 1
    let L_Ioc (q₁ q₂ q₃ q₄ : ℚ) : ℝ :=
      if h : (0 : ℚ) < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ then
        let r₁ := ratNN q₁ h.1.le
        let r₂ := ratNN q₂ (h.1.trans h.2.1).le
        let s₁ := ratNN q₃ ((h.1.trans h.2.1).trans h.2.2.1).le
        let s₂ := ratNN q₄ (((h.1.trans h.2.1).trans h.2.2.1).trans h.2.2.2).le
        (limitingKClusterBetti P k r₂ s₁ (ratNN_le _ _ h.2.2.1.le) -
          limitingKClusterBetti P k r₁ s₁ (ratNN_le _ _ (h.2.1.trans h.2.2.1).le)) -
        (limitingKClusterBetti P k r₂ s₂ (ratNN_le _ _ (h.2.2.1.trans h.2.2.2).le) -
          limitingKClusterBetti P k r₁ s₂
            (ratNN_le _ _ ((h.2.1.trans h.2.2.1).trans h.2.2.2).le))
      else 0
    let L_Iic (q₂ q₃ q₄ : ℚ) : ℝ :=
      if h : (0 : ℚ) < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ then
        let r := ratNN q₂ h.1.le
        let s₁ := ratNN q₃ (h.1.trans h.2.1).le
        let s₂ := ratNN q₄ ((h.1.trans h.2.1).trans h.2.2).le
        limitingKClusterBetti P k r s₁ (ratNN_le _ _ h.2.1.le) -
          limitingKClusterBetti P k r s₂ (ratNN_le _ _ (h.2.1.trans h.2.2).le)
      else 0
    have hbetti_all : ∀ᵐ ω ∂P, ∀ q : {q : ℚ × ℚ // 0 ≤ q.1 ∧ q.1 ≤ q.2},
        Tendsto (fun L : ℝ ↦
          (L ^ d)⁻¹ * (windowKClusterBetti (isBounded_centeredBox d L) k
            (ratNN q.1.1 q.2.1) (ratNN q.1.2 (q.2.1.trans q.2.2))
            (ratNN_le _ _ q.2.2) ω : ℝ))
          atTop (𝓝 (limitingKClusterBetti P k
            (ratNN q.1.1 q.2.1) (ratNN q.1.2 (q.2.1.trans q.2.2)) (ratNN_le _ _ q.2.2))) := by
      rw [ae_all_iff]
      intro q
      exact ae_tendsto_windowKClusterBetti_centeredBox_div hstat herg hfin k (ratNN_le _ _ q.2.2)
    have hmass₁ : ∀ᶠ L : ℝ in atTop,
        (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane) Set.univ ≤ M₁ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL, ENNReal.coe_toNNReal hfin]
      exact expectedKClusterDiagramRawMeasure_univ_le hstat hfin k hL
    have hneg₁ : ∀ᶠ L : ℝ in atTop,
        (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane)
          {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact expectedKClusterDiagramMeasure_neg_birth_eq_zero hstat hfin k hL
    filter_upwards [ae_tendsto_windowCount_closedCube_div hstat herg hfin, hbetti_all] with
      ω hdens hbetti
    rw [tendsto_scaledKClusterDiagramMeasure_iff_smul]
    let μ₂ : ℝ → LocallyFiniteMeasure PersistenceHalfPlane :=
      fun L ↦ (L ^ d)⁻¹.toNNReal • kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω
    have hμ₂_real {L : ℝ} (hL : 0 < L) (R : Set PersistenceHalfPlane) :
        (μ₂ L : Measure PersistenceHalfPlane).real R =
          (L ^ d)⁻¹ * (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
            Measure PersistenceHalfPlane).real R := by
      rw [Measure.real_def, Measure.real_def, LocallyFiniteMeasure.toMeasure_smul,
        smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg hL.le d))]
    have hmass₂ : ∀ᶠ L : ℝ in atTop, (μ₂ L : Measure PersistenceHalfPlane) Set.univ ≤ M₂ := by
      have hfloor1 : Tendsto (fun L : ℝ ↦ ⌊L / 2⌋₊ + 1) atTop atTop :=
        (tendsto_add_atTop_nat 1).comp
          (tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * (N : ℝ), fun L hL ↦ Nat.le_floor (by linarith)⟩)
      have hup_lim : Tendsto (fun L : ℝ ↦
          ((2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) / L) ^ d *
            (((ω.pts ∩ closedCube d (⌊L / 2⌋₊ + 1)).ncard : ℝ) /
              (2 * ((⌊L / 2⌋₊ + 1 : ℕ) : ℝ)) ^ d)) atTop (𝓝 lamENN.toReal) := by
        simpa only [Function.comp_def, one_pow, one_mul] using
          (tendsto_two_mul_floor_add_one_div.pow d).mul (hdens.comp hfloor1)
      filter_upwards [eventually_ge_atTop (2 : ℝ),
        hup_lim.eventually (gt_mem_nhds (lt_add_one lamENN.toReal))] with L hL hlt
      have hL_pos : (0 : ℝ) < L := by linarith
      set N := ⌊L / 2⌋₊
      have hsub : centeredBox d L ⊆ closedCube d (N + 1) := by
        rw [← centeredBox_two_mul_nat d (N + 1)]
        have := Nat.lt_floor_add_one (L / 2)
        exact monotone_centeredBox d (by push_cast at this ⊢; linarith)
      have hN1_pos : (0 : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by positivity
      have hcard_le : (L ^ d)⁻¹ *
          ((windowKClusterDiagram (isBounded_centeredBox d L) k ω).card : ℝ) ≤ (M₂ : ℝ) := by
        have h1 : ((windowKClusterDiagram (isBounded_centeredBox d L) k ω).card : ℝ) ≤
            ((ω.pts ∩ closedCube d (N + 1)).ncard : ℝ) := by
          exact_mod_cast (card_windowKClusterDiagram_le_ncard (isBounded_centeredBox d L) k ω).trans
            (Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hsub)
              (ω.finite_inter (isBounded_closedCube d (N + 1))))
        have h2 : (L ^ d)⁻¹ * ((ω.pts ∩ closedCube d (N + 1)).ncard : ℝ) =
            ((2 * ((N + 1 : ℕ) : ℝ)) / L) ^ d *
              (((ω.pts ∩ closedCube d (N + 1)).ncard : ℝ) /
                (2 * ((N + 1 : ℕ) : ℝ)) ^ d) := by
          rw [div_pow]; field_simp [(pow_pos hL_pos d).ne', (pow_pos hN1_pos d).ne']
        have hM₂_real : (M₂ : ℝ) = lamENN.toReal + 1 := by
          simp [M₂, M₁, ENNReal.coe_toNNReal_eq_toReal]
        rw [hM₂_real]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2.trans_le hlt.le)
      rw [LocallyFiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
        kClusterWindowDiagramMeasure_univ, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg hL_pos.le d)),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL_pos.le d))]
      exact (ENNReal.ofReal_le_ofReal hcard_le).trans_eq ENNReal.ofReal_coe_nnreal
    have hneg₂ : ∀ᶠ L : ℝ in atTop,
        (μ₂ L : Measure PersistenceHalfPlane) {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _hL
      rw [LocallyFiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
        kClusterWindowDiagramMeasure_neg_birth_eq_zero, mul_zero]
    refine tendsto_of_eventually_mass_le_of_tendsto_rects_eq
      (L_Ioc := L_Ioc) (L_Iic := L_Iic)
      (tendsto_expectedKClusterDiagramMeasure hstat hfin k) hmass₁ hmass₂ hneg₁ hneg₂
      (fun {q₁ q₂ q₃ q₄} h1 h2 h3 h4 ↦ ?_) (fun {q₁ q₂ q₃ q₄} h1 h2 h3 h4 ↦ ?_)
      (fun {q₂ q₃ q₄} h1 h2 h3 ↦ ?_) (fun {q₂ q₃ q₄} h1 h2 h3 ↦ ?_)
    · have hcond : (0 : ℚ) < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := ⟨h1, h2, h3, h4⟩
      simp only [L_Ioc, hcond]
      exact tendsto_expectedKClusterDiagramMeasure_real_hpIocRect hstat hfin k
        (ratNN_le h1.le (h1.trans h2).le h2.le)
        (ratNN_le (h1.trans h2).le ((h1.trans h2).trans h3).le h3.le)
        (ratNN_le ((h1.trans h2).trans h3).le (((h1.trans h2).trans h3).trans h4).le h4.le)
    · have hcond : (0 : ℚ) < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := ⟨h1, h2, h3, h4⟩
      simp only [L_Ioc, hcond]
      let r₁ := ratNN q₁ h1.le
      let r₂ := ratNN q₂ (h1.trans h2).le
      let s₁ := ratNN q₃ ((h1.trans h2).trans h3).le
      let s₂ := ratNN q₄ (((h1.trans h2).trans h3).trans h4).le
      have ht1 := hbetti ⟨(q₂, q₃), (h1.trans h2).le, h3.le⟩
      have ht2 := hbetti ⟨(q₁, q₃), h1.le, (h2.trans h3).le⟩
      have ht3 := hbetti ⟨(q₂, q₄), (h1.trans h2).le, (h3.trans h4).le⟩
      have ht4 := hbetti ⟨(q₁, q₄), h1.le, ((h2.trans h3).trans h4).le⟩
      refine ((ht1.sub ht2).sub (ht3.sub ht4)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [hμ₂_real hL, show hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ) =
            hpIocRect (r₁ : ℝ) (r₂ : ℝ) (s₁ : ℝ) (s₂ : ℝ) from rfl,
        hpIocRect_eq_setOf r₁ r₂ s₁ s₂,
        kClusterWindowDiagramMeasure_Ioc_Ioc (isBounded_centeredBox d L) k ω
          (ratNN_le _ _ h2.le) (ratNN_le _ _ h3.le) (ratNN_le _ _ h4.le)]
      ring
    · have hcond : (0 : ℚ) < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := ⟨h1, h2, h3⟩
      simp only [L_Iic, hcond]
      exact tendsto_expectedKClusterDiagramMeasure_real_hpIicIocRect hstat hfin k
        (ratNN_le h1.le (h1.trans h2).le h2.le)
        (ratNN_le (h1.trans h2).le ((h1.trans h2).trans h3).le h3.le)
    · have hcond : (0 : ℚ) < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := ⟨h1, h2, h3⟩
      simp only [L_Iic, hcond]
      let r := ratNN q₂ h1.le
      let s₁ := ratNN q₃ (h1.trans h2).le
      let s₂ := ratNN q₄ ((h1.trans h2).trans h3).le
      have ht1 := hbetti ⟨(q₂, q₃), h1.le, h2.le⟩
      have ht2 := hbetti ⟨(q₂, q₄), h1.le, (h2.trans h3).le⟩
      refine (ht1.sub ht2).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [hμ₂_real hL, show hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ) =
            hpIicIocRect (r : ℝ) (s₁ : ℝ) (s₂ : ℝ) from rfl,
        hpIicIocRect_eq_setOf r s₁ s₂,
        kClusterWindowDiagramMeasure_Iic_Ioc (isBounded_centeredBox d L) k ω
          (ratNN_le _ _ h2.le) (ratNN_le _ _ h3.le)]
      ring

/-- **Theorem 6.5 (`thm:limit_pd`), almost-sure ergodic vague convergence under
`HasAllFiniteMoments P`** (`main.tex:542–551`). -/
theorem tendsto_scaledKClusterDiagramMeasure_ae_of_hasAllFiniteMoments {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P) (hmom : HasAllFiniteMoments P)
    (herg : IsErgodicAddAction
      (PointConfig.shift : EuclideanSpace ℝ (Fin d) →
        PointConfig (EuclideanSpace ℝ (Fin d)) →
        PointConfig (EuclideanSpace ℝ (Fin d))) P)
    (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℝ ↦ scaledKClusterDiagramMeasure d k L ω) atTop
      (𝓝 (limitingKClusterDiagramMeasure P k)) :=
  tendsto_scaledKClusterDiagramMeasure_ae hstat herg hmom.lintegral_halfOpenUnitCube_ne_top k

end ErgodicVagueLimit

end Papers.arxiv_2310_00350
