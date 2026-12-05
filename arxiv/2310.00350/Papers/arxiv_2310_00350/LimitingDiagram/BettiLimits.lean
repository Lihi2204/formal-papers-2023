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

public import Papers.arxiv_2310_00350.LimitingDiagram.Windowed

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected $k$-Cluster Persistent Betti Density Limits

Establishes the existence of limiting expected $k$-cluster persistent Betti densities
$$\hat{\beta}_k(r, s) := \lim_{L \to \infty} L^{-d} \mathbb{E}[\beta_0^{r, s}((\mathcal{P} \cap
Q_L)^{(k)})]$$
for every stationary point process $\mathcal{P}$ on $\mathbb{R}^d$ with finite intensity.

The proof combines:
- Euclidean boundary-shell volume estimates (`boxShell`, `volume_boxShell_le`),
- eroded subcube packing (`subcubeCenter`) with Minkowski-halo vertex-boundary stability
  (`abs_windowKClusterBetti_sub_of_subset`) and separated-union additivity
  (`windowKClusterBetti_iUnion_eq_sum`),
- multidimensional eroded-cube Fekete convergence
  (`Subadditive.IsErodedCubeSuperadditiveWith.exists_tendsto_div_cubeVol_of_bounds`), and
- continuous-scale interpolation from `closedCube d n` (`2n`) to `centeredBox d L`.

## Main declarations

- `Papers.arxiv_2310_00350.boxShell`, `Papers.arxiv_2310_00350.volume_boxShell_le`,
  `Papers.arxiv_2310_00350.inter_minkowskiHalo_sdiff_iUnion_vadd_closedCube_subset`:
  cube boundary shells, volume bounds, and halo containment for eroded packings.
- `Papers.arxiv_2310_00350.integrable_windowCount_real`,
  `Papers.arxiv_2310_00350.integral_windowCount_real`:
  integrability and intensity formula for real-valued window point counts.
- `Papers.arxiv_2310_00350.expectedClosedCubeBetti`,
  `Papers.arxiv_2310_00350.isErodedCubeSuperadditiveWith_expectedClosedCubeBetti`:
  eroded-cube superadditivity for expected persistent Betti numbers on `closedCube d n`.
- `Papers.arxiv_2310_00350.expectedWindowKClusterBetti`,
  `Papers.arxiv_2310_00350.limitingKClusterBetti`,
  `Papers.arxiv_2310_00350.tendsto_expectedWindowKClusterBetti_div`,
  `Papers.arxiv_2310_00350.tendsto_expectedClosedCubeBetti_div`:
  continuous-scale and integer-scale expected Betti density limits.

## Source correspondence

- `main.tex` Section 6.2 (lines 536–551) and Appendix C (lines 764–808): existence of limiting
  expected persistent Betti densities via subadditive/Fekete arguments and add-one stability.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Cube Boundary Shells and Halo Containment -/

section BoxShell

/-- The boundary shell of thickness `s` inside the closed cube `[-a, a]^d`:
all points `x ∈ [-a, a]^d` having at least one coordinate with `a - s ≤ |x i|`. -/
def boxShell (d : ℕ) (a s : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, -a ≤ x i ∧ x i ≤ a) ∧ ∃ i : Fin d, a - s ≤ |x i|}

/-- Definitional equality for `boxShell`. -/
theorem boxShell_def (d : ℕ) (a s : ℝ) :
    boxShell d a s =
      {x : EuclideanSpace ℝ (Fin d) |
        (∀ i : Fin d, -a ≤ x i ∧ x i ≤ a) ∧ ∃ i : Fin d, a - s ≤ |x i|} := by
  rfl

/-- Membership characterization for `boxShell`. -/
@[simp, grind =]
theorem mem_boxShell {d : ℕ} {a s : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxShell d a s ↔ (∀ i : Fin d, -a ≤ x i ∧ x i ≤ a) ∧ ∃ i : Fin d, a - s ≤ |x i| := by
  rfl

/-- `boxShell d a s` is contained in `centeredBox d (2 * a)`. -/
theorem boxShell_subset_centeredBox (d : ℕ) (a s : ℝ) :
    boxShell d a s ⊆ centeredBox d (2 * a) := by
  intro x hx
  rw [mem_centeredBox]
  intro i
  have hdiv : (2 * a) / 2 = a := by ring
  simpa [hdiv] using hx.1 i

/-- `boxShell d a s` is bounded. -/
theorem isBounded_boxShell (d : ℕ) (a s : ℝ) : IsBounded (boxShell d a s) :=
  (isBounded_centeredBox d (2 * a)).subset (boxShell_subset_centeredBox d a s)

/-- `boxShell d a s` is Borel measurable. -/
theorem measurableSet_boxShell (d : ℕ) (a s : ℝ) : MeasurableSet (boxShell d a s) := by
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, -a ≤ x i ∧ x i ≤ a} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, -a ≤ x i ∧ x i ≤ a} =
        centeredBox d (2 * a) := by
      ext x
      have hdiv : (2 * a) / 2 = a := by ring
      simp [hdiv]
    rw [heq]
    exact measurableSet_centeredBox d (2 * a)
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∃ i : Fin d, a - s ≤ |x i|} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∃ i : Fin d, a - s ≤ |x i|} =
        ⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | a - s ≤ |x i|} := by
      ext x; simp
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ ?_
    have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ |x i| :=
      continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))
    exact measurableSet_le measurable_const hcoord.measurable
  exact h1.inter h2

/-- Volume of a closed coordinate box in `EuclideanSpace ℝ (Fin d)`. -/
private lemma volume_coordBox_Icc {d : ℕ} (lo hi : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, lo i ≤ x i ∧ x i ≤ hi i} =
      ∏ i : Fin d, ENNReal.ofReal (hi i - lo i) := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, lo i ≤ x i ∧ x i ≤ hi i} =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        Set.univ.pi (fun i : Fin d ↦ Set.Icc (lo i) (hi i)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc

/-- Volume upper bound for `boxShell d a s`: for `1 ≤ d`, `0 ≤ a`, `0 ≤ s`,
`volume (boxShell d a s) ≤ ENNReal.ofReal (2 * d * s * (2 * a) ^ (d - 1))`. -/
theorem volume_boxShell_le {d : ℕ} (hd : 1 ≤ d) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    volume (boxShell d a s) ≤ ENNReal.ofReal (2 * (d : ℝ) * s * (2 * a) ^ (d - 1)) := by
  classical
  let slabPos (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ j : Fin d, (if j = i then max (-a) (a - s) else -a) ≤ x j ∧ x j ≤ a}
  let slabNeg (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ j : Fin d, -a ≤ x j ∧ x j ≤ (if j = i then min a (s - a) else a)}
  have hsub : boxShell d a s ⊆ ⋃ i : Fin d, (slabPos i ∪ slabNeg i) := by
    rintro x ⟨hx, i, hi⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rcases le_abs.mp hi with hpos | hneg
    · refine Or.inl fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        exact ⟨max_le (hx j).1 hpos, (hx j).2⟩
      · simp [hji, hx j]
    · refine Or.inr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        exact ⟨(hx j).1, le_min (hx j).2 (by linarith)⟩
      · simp [hji, hx j]
  have hpos_vol (i : Fin d) :
      volume (slabPos i) ≤ ENNReal.ofReal (s * (2 * a) ^ (d - 1)) := by
    rw [volume_coordBox_Icc]
    have hterm (j : Fin d) :
        ENNReal.ofReal (a - if j = i then max (-a) (a - s) else -a) ≤
          if j = i then ENNReal.ofReal s else ENNReal.ofReal (2 * a) := by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (-a) (a - s)])
      · simp only [hji, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    calc
      ∏ j : Fin d, ENNReal.ofReal (a - if j = i then max (-a) (a - s) else -a)
          ≤ ∏ j : Fin d, (if j = i then ENNReal.ofReal s else ENNReal.ofReal (2 * a)) :=
        Finset.prod_le_prod fun j _ ↦ hterm j
      _ = ENNReal.ofReal s *
            ∏ j ∈ Finset.univ.erase i,
              (if j = i then ENNReal.ofReal s else ENNReal.ofReal (2 * a)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
      _ = ENNReal.ofReal s * ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 * a) := by
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      _ = ENNReal.ofReal s * (ENNReal.ofReal (2 * a)) ^ (d - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      _ = ENNReal.ofReal (s * (2 * a) ^ (d - 1)) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hs]
  have hneg_vol (i : Fin d) :
      volume (slabNeg i) ≤ ENNReal.ofReal (s * (2 * a) ^ (d - 1)) := by
    rw [volume_coordBox_Icc]
    have hterm (j : Fin d) :
        ENNReal.ofReal ((if j = i then min a (s - a) else a) - -a) ≤
          if j = i then ENNReal.ofReal s else ENNReal.ofReal (2 * a) := by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right a (s - a)])
      · simp only [hji, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    calc
      ∏ j : Fin d, ENNReal.ofReal ((if j = i then min a (s - a) else a) - -a)
          ≤ ∏ j : Fin d, (if j = i then ENNReal.ofReal s else ENNReal.ofReal (2 * a)) :=
        Finset.prod_le_prod fun j _ ↦ hterm j
      _ = ENNReal.ofReal s *
            ∏ j ∈ Finset.univ.erase i,
              (if j = i then ENNReal.ofReal s else ENNReal.ofReal (2 * a)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
      _ = ENNReal.ofReal s * ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 * a) := by
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      _ = ENNReal.ofReal s * (ENNReal.ofReal (2 * a)) ^ (d - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      _ = ENNReal.ofReal (s * (2 * a) ^ (d - 1)) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hs]
  have hsum :
      volume (⋃ i : Fin d, (slabPos i ∪ slabNeg i)) ≤
        ∑ i : Fin d, (volume (slabPos i) + volume (slabNeg i)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ measure_union_le _ _
  calc
    volume (boxShell d a s) ≤ volume (⋃ i : Fin d, (slabPos i ∪ slabNeg i)) := measure_mono hsub
    _ ≤ ∑ i : Fin d, (volume (slabPos i) + volume (slabNeg i)) := hsum
    _ ≤ ∑ _i : Fin d, (ENNReal.ofReal (s * (2 * a) ^ (d - 1)) +
          ENNReal.ofReal (s * (2 * a) ^ (d - 1))) :=
      Finset.sum_le_sum fun i _ ↦ add_le_add (hpos_vol i) (hneg_vol i)
    _ = (d : ℝ≥0∞) * (2 * ENNReal.ofReal (s * (2 * a) ^ (d - 1))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul]
    _ = ENNReal.ofReal (2 * (d : ℝ) * s * (2 * a) ^ (d - 1)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := (ENNReal.ofReal_natCast d).symm
      rw [h2, hd_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd0]
      congr 1
      ring

/-- Halo containment for a union of translated closed cubes inside a window `Q`:
every point of `Q ∩ minkowskiHalo (Q \ U) s` lies either outside `U` or inside the `s`-shell of
one of the translated subcubes. -/
theorem inter_minkowskiHalo_sdiff_iUnion_vadd_closedCube_subset {d : ℕ} {ι : Type*}
    (c : ι → EuclideanSpace ℝ (Fin d)) (a : ℕ) {Q : Set (EuclideanSpace ℝ (Fin d))} (s : ℝ) :
    Q ∩ minkowskiHalo (Q \ ⋃ j : ι, c j +ᵥ closedCube d a) s ⊆
      (Q \ ⋃ j : ι, c j +ᵥ closedCube d a) ∪ ⋃ j : ι, c j +ᵥ boxShell d (a : ℝ) s := by
  intro x hx
  rw [mem_inter_iff, mem_minkowskiHalo] at hx
  obtain ⟨hxQ, y, ⟨_, hyNotU⟩, hxy⟩ := hx
  by_cases hxU : x ∈ ⋃ j : ι, c j +ᵥ closedCube d a
  · right
    obtain ⟨j, z, hzCube, rfl⟩ := mem_iUnion.mp hxU
    refine mem_iUnion.mpr ⟨j, z, ⟨mem_closedCube.mp hzCube, ?_⟩, rfl⟩
    have hyNotC : y ∉ c j +ᵥ closedCube d a := fun h ↦ hyNotU (mem_iUnion.mpr ⟨j, h⟩)
    have hySubNot : y - c j ∉ closedCube d a := fun h ↦
      hyNotC ⟨y - c j, h, add_sub_cancel (c j) y⟩
    simp only [mem_closedCube, not_forall] at hySubNot
    obtain ⟨i, hi⟩ := hySubNot
    have hyAbs : (a : ℝ) < |(y - c j) i| := by
      rw [lt_abs]
      by_contra hnot
      push Not at hnot
      exact hi ⟨by linarith [hnot.2], hnot.1⟩
    have hdiff : |(y - (c j +ᵥ z)) i| ≤ s := by
      have h1 : |(y - (c j +ᵥ z)) i| ≤ dist y (c j +ᵥ z) := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - (c j +ᵥ z)) i
      exact h1.trans (dist_comm (c j +ᵥ z) y ▸ hxy)
    have hcoord : (y - c j) i = z i + (y - (c j +ᵥ z)) i := by
      simp only [vadd_eq_add, PiLp.sub_apply, PiLp.add_apply]
      ring
    have htri : |(y - c j) i| ≤ |z i| + |(y - (c j +ᵥ z)) i| := by
      rw [hcoord]
      exact abs_add_le _ _
    exact ⟨i, by linarith⟩
  · exact Or.inl ⟨hxQ, hxU⟩

/-- Single-cube specialization of halo containment: for `closedCube d a ⊆ Q`,
`Q ∩ minkowskiHalo (Q \ closedCube d a) s ⊆ (Q \ closedCube d a) ∪ boxShell d a s`. -/
theorem inter_minkowskiHalo_sdiff_closedCube_subset {d : ℕ} (a : ℕ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (s : ℝ) :
    Q ∩ minkowskiHalo (Q \ closedCube d a) s ⊆
      (Q \ closedCube d a) ∪ boxShell d (a : ℝ) s := by
  have h := inter_minkowskiHalo_sdiff_iUnion_vadd_closedCube_subset (d := d)
    (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin d))) a (Q := Q) s
  simpa [iUnion_const] using h

end BoxShell

/-! ### 2. Real-Valued Window Point-Count Integrals -/

section WindowCountIntegral

/-- Integrability of `fun ω ↦ ((ω.pts ∩ Λ).ncard : ℝ)` for any bounded measurable window `Λ`
under a stationary probability law with finite intensity. -/
theorem integrable_windowCount_real {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    Integrable (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ ((ω.pts ∩ Λ).ncard : ℝ)) P := by
  have hmeas : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ((ω.pts ∩ Λ).ncard : ℝ) := by
    simpa [windowCount_def, Function.comp_def] using
      measurable_from_nat.comp (measurable_windowCount_of_isBounded hΛb hΛm)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      ‖((ω.pts ∩ Λ).ncard : ℝ)‖ₑ = ((ω.pts ∩ Λ).encard : ℝ≥0∞) := by
    intro ω
    rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← (ω.finite_inter hΛb).cast_ncard_eq, ENat.toENNReal_coe]
  simp_rw [heq]
  rw [lintegral_encard_window_eq_mul_volume hstat hfin hΛm]
  exact ENNReal.mul_lt_top hfin.lt_top hΛb.measure_lt_top

/-- Exact expectation formula for real-valued window point counts:
`∫ ω, ((ω.pts ∩ Λ).ncard : ℝ) ∂P = λ * volume.real Λ`. -/
theorem integral_windowCount_real {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    ∫ ω : PointConfig (EuclideanSpace ℝ (Fin d)), ((ω.pts ∩ Λ).ncard : ℝ) ∂P =
      (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal * volume.real Λ := by
  have hmeas_enn : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ((ω.pts ∩ Λ).encard : ℝ≥0∞) := by
    simpa [windowCountENN_def] using measurable_windowCountENN_of_isBounded hΛb hΛm
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦ ((ω.pts ∩ Λ).ncard : ℝ)) =
      fun ω ↦ (((ω.pts ∩ Λ).encard : ℝ≥0∞)).toReal := by
    funext ω
    rw [← (ω.finite_inter hΛb).cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rw [heq, integral_toReal hmeas_enn.aemeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [← (ω.finite_inter hΛb).cast_ncard_eq, ENat.toENNReal_coe]
      exact ENNReal.natCast_lt_top _),
    lintegral_encard_window_eq_mul_volume hstat hfin hΛm, ENNReal.toReal_mul, Measure.real_def]

end WindowCountIntegral

/-! ### 3. Eroded-Cube Superadditivity and Integer-Scale Fekete Limit -/

section ErodedCubeBetti

/-- Expected $k$-cluster persistent Betti number on the integer cube `closedCube d n`. -/
noncomputable def expectedClosedCubeBetti {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (n : ℕ) : ℝ :=
  ∫ ω, (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ) ∂P

/-- Definitional equality for `expectedClosedCubeBetti`. -/
theorem expectedClosedCubeBetti_def {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (n : ℕ) :
    expectedClosedCubeBetti P k r s hrs n =
      ∫ ω, (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ) ∂P := by
  rfl

/-- Expected $k$-cluster persistent Betti number on the centered box `centeredBox d L`. -/
noncomputable def expectedWindowKClusterBetti {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (L : ℝ) : ℝ :=
  ∫ ω, (windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) ∂P

/-- Definitional equality for `expectedWindowKClusterBetti`. -/
theorem expectedWindowKClusterBetti_def {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (L : ℝ) :
    expectedWindowKClusterBetti P k r s hrs L =
      ∫ ω, (windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) ∂P := by
  rfl

/-- `expectedWindowKClusterBetti` at `L = 2 * n` agrees with `expectedClosedCubeBetti` at `n`. -/
theorem expectedWindowKClusterBetti_two_mul_nat {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s)
    (n : ℕ) :
    expectedWindowKClusterBetti P k r s hrs (2 * (n : ℝ)) =
      expectedClosedCubeBetti P k r s hrs n := by
  rw [expectedWindowKClusterBetti_def, expectedClosedCubeBetti_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact congrArg (Nat.cast : ℕ → ℝ)
    (windowKClusterBetti_congr_set (isBounded_centeredBox d (2 * (n : ℝ)))
      (isBounded_closedCube d n) (centeredBox_two_mul_nat d n) k hrs ω)

/-- Deterministic limiting expected $k$-cluster persistent Betti density
$\hat{\beta}_k(r, s) := \lim_{L \to \infty} L^{-d} \mathbb{E}[\beta_0^{r, s}((\mathcal{P} \cap
Q_L)^{(k)})]$. -/
noncomputable def limitingKClusterBetti {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s) : ℝ :=
  limUnder atTop fun L : ℝ ↦ (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L

/-- Definitional equality for `limitingKClusterBetti`. -/
theorem limitingKClusterBetti_def {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s) :
    limitingKClusterBetti P k r s hrs =
      limUnder atTop fun L : ℝ ↦ (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L := by
  rfl

/-- Eroded-cube superadditivity of `expectedClosedCubeBetti P k r s hrs` for `1 ≤ d` with
interaction range `R₀ = ⌈(s : ℝ)⌉₊ + 1`. -/
theorem isErodedCubeSuperadditiveWith_expectedClosedCubeBetti {d : ℕ} (hd : 1 ≤ d)
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    let R₀ : ℕ := ⌈(s : ℝ)⌉₊ + 1
    let lam : ℝ := (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal
    Subadditive.IsErodedCubeSuperadditiveWith d R₀ (8 * (d : ℝ) * lam) (4 * (d : ℝ) * lam)
      (expectedClosedCubeBetti P k r s hrs) := by
  intro R₀ lam
  refine ⟨hd, fun m n hm hmn ↦ ?_⟩
  have hR₀_gt : (s : ℝ) < (R₀ : ℝ) := by
    have h1 : (s : ℝ) ≤ (⌈(s : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (R₀ : ℝ) = (⌈(s : ℝ)⌉₊ : ℝ) + 1 := by simp [R₀]
    linarith
  have h2R₀_gt : (s : ℝ) < 2 * (R₀ : ℝ) := by linarith [s.coe_nonneg]
  let c : (Fin d → Fin (n / m)) → EuclideanSpace ℝ (Fin d) := subcubeCenter d m n
  let C (j : Fin d → Fin (n / m)) : Set (EuclideanSpace ℝ (Fin d)) :=
    c j +ᵥ closedCube d (m - R₀)
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j, C j
  have hCb (j : Fin d → Fin (n / m)) : IsBounded (C j) :=
    isBounded_vadd (c j) (isBounded_closedCube d (m - R₀))
  have hCm (j : Fin d → Fin (n / m)) : MeasurableSet (C j) :=
    (measurableSet_closedCube d (m - R₀)).const_vadd (c j)
  have hU_sub : U ⊆ closedCube d n :=
    iUnion_subset fun j ↦ vadd_closedCube_subcubeCenter_subset d R₀ m n j
  have hUb : IsBounded U := isBounded_iUnion.mpr hCb
  have hUm : MeasurableSet U := MeasurableSet.iUnion hCm
  have hsep : ∀ j₁ j₂ : Fin d → Fin (n / m), j₁ ≠ j₂ →
      ∀ x ∈ C j₁, ∀ y ∈ C j₂, (s : ℝ) < dist x y := fun j₁ j₂ hne x hx y hy ↦
    h2R₀_gt.trans_le (two_mul_le_dist_of_mem_vadd_closedCube_subcubeCenter hm.le hne hx hy)
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    (closedCube d n \ U) ∪ ⋃ j : Fin d → Fin (n / m), c j +ᵥ boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ)
  have hEb : IsBounded E := by
    refine ((isBounded_closedCube d n).subset sdiff_subset).union ?_
    exact isBounded_iUnion.mpr fun j ↦ isBounded_vadd (c j) (isBounded_boxShell d _ _)
  have hEm : MeasurableSet E := by
    refine ((measurableSet_closedCube d n).diff hUm).union ?_
    exact MeasurableSet.iUnion fun j ↦ (measurableSet_boxShell d _ _).const_vadd (c j)
  have hpt (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
      ∑ j : Fin d → Fin (n / m),
          (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ) -
        2 * ((ω.pts ∩ E).ncard : ℝ) ≤
      (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ) := by
    have hU_eq :
        windowKClusterBetti ((isBounded_closedCube d n).subset hU_sub) k r s hrs ω =
          ∑ j : Fin d → Fin (n / m),
            windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) := by
      calc
        windowKClusterBetti ((isBounded_closedCube d n).subset hU_sub) k r s hrs ω
            = windowKClusterBetti hUb k r s hrs ω :=
          windowKClusterBetti_congr_set _ hUb rfl k hrs ω
        _ = ∑ j, windowKClusterBetti (hCb j) k r s hrs ω :=
          windowKClusterBetti_iUnion_eq_sum C hCb k hrs hsep ω
        _ = ∑ j, windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) :=
          Finset.sum_congr rfl fun j _ ↦
            windowKClusterBetti_vadd_eq_shift (isBounded_closedCube d (m - R₀)) (c j) k hrs ω
    have hstab_int := abs_windowKClusterBetti_sub_of_subset (isBounded_closedCube d n) hU_sub
      k hrs ω
    have hstab_real :
        |(windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ) -
          (windowKClusterBetti ((isBounded_closedCube d n).subset hU_sub) k r s hrs ω : ℝ)| ≤
        2 * ((ω.pts ∩ (closedCube d n ∩ minkowskiHalo (closedCube d n \ U) (s : ℝ))).ncard : ℝ) :=
      by exact_mod_cast hstab_int
    have hhalo_sub : closedCube d n ∩ minkowskiHalo (closedCube d n \ U) (s : ℝ) ⊆ E :=
      inter_minkowskiHalo_sdiff_iUnion_vadd_closedCube_subset c (m - R₀) (s : ℝ)
    have hncard_le :
        ((ω.pts ∩ (closedCube d n ∩ minkowskiHalo (closedCube d n \ U) (s : ℝ))).ncard : ℝ) ≤
          ((ω.pts ∩ E).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hhalo_sub)
        (ω.finite_inter hEb)
    have hcast : (windowKClusterBetti ((isBounded_closedCube d n).subset hU_sub) k r s hrs ω : ℝ) =
        ∑ j : Fin d → Fin (n / m),
          (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ) :=
      by rw [hU_eq, Nat.cast_sum]
    rw [hcast, abs_le] at hstab_real
    linarith [hstab_real.1, hncard_le]
  have hint_shift (j : Fin d → Fin (n / m)) :
      Integrable (fun ω ↦
        (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ))
        P := by
    have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ)) =
        fun ω ↦ (windowKClusterBetti (hCb j) k r s hrs ω : ℝ) := funext fun ω ↦
      congrArg (Nat.cast : ℕ → ℝ)
        (windowKClusterBetti_vadd_eq_shift (isBounded_closedCube d (m - R₀)) (c j) k hrs ω).symm
    rw [heq]
    exact integrable_windowKClusterBetti hstat hfin (hCb j) (hCm j) k hrs
  have hint_sum_sub : ∀ S : Finset (Fin d → Fin (n / m)),
      Integrable (fun ω ↦
        ∑ j ∈ S,
          (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ)) P
      ∧ ∫ ω, (∑ j ∈ S,
          (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ))
          ∂P =
        ∑ j ∈ S, ∫ ω,
          (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ)
          ∂P := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_shift a).add ih.1, by rw [integral_add (hint_shift a) ih.1, ih.2]⟩
  have hint_sum := (hint_sum_sub Finset.univ).1
  have hint_sum_eq := (hint_sum_sub Finset.univ).2
  have hint_lhs : Integrable (fun ω ↦
      ∑ j : Fin d → Fin (n / m),
          (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ) -
        2 * ((ω.pts ∩ E).ncard : ℝ)) P :=
    hint_sum.sub ((integrable_windowCount_real hstat hfin hEb hEm).const_mul 2)
  have hint_rhs : Integrable (fun ω ↦
      (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ)) P :=
    integrable_windowKClusterBetti hstat hfin (isBounded_closedCube d n)
      (measurableSet_closedCube d n) k hrs
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_sub hint_sum ((integrable_windowCount_real hstat hfin hEb hEm).const_mul 2),
    hint_sum_eq, integral_const_mul, integral_windowCount_real hstat hfin hEb hEm] at hint_mono
  have hshift_eq (j : Fin d → Fin (n / m)) :
      ∫ ω, (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs (ω.shift (c j)) : ℝ)
        ∂P = expectedClosedCubeBetti P k r s hrs (m - R₀) := by
    let e : PointConfig (EuclideanSpace ℝ (Fin d)) ≃ᵐ PointConfig (EuclideanSpace ℝ (Fin d)) :=
      { toFun := PointConfig.shift (c j)
        invFun := PointConfig.shift (-c j)
        left_inv := PointConfig.shift_shift_neg (c j)
        right_inv := PointConfig.shift_neg_shift (c j)
        measurable_toFun := PointConfig.measurable_shift (c j)
        measurable_invFun := PointConfig.measurable_shift (-c j) }
    have hmp : MeasurePreserving e P P :=
      ⟨e.measurable, isStationaryConfigLaw_iff.mp hstat (c j)⟩
    exact hmp.integral_comp'
      (fun ω ↦ (windowKClusterBetti (isBounded_closedCube d (m - R₀)) k r s hrs ω : ℝ))
  simp_rw [hshift_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] at hint_mono
  have hvol_E : volume.real E ≤
      4 * (d : ℝ) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
        2 * (d : ℝ) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by
    have hvol_diff : volume (closedCube d n \ U) =
        ENNReal.ofReal (Subadditive.cubeVol d n -
          ((n / m : ℕ) : ℝ) ^ d * Subadditive.cubeVol d (m - R₀)) := by
      rw [measure_sdiff hU_sub hUm.nullMeasurableSet hUb.measure_lt_top.ne,
        volume_closedCube, volume_iUnion_vadd_closedCube_subcubeCenter,
        ENNReal.ofReal_sub _
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d) (Subadditive.cubeVol_nonneg d (m - R₀)))]
    have hvol_shells :
        volume (⋃ j : Fin d → Fin (n / m),
            c j +ᵥ boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ)) ≤
          ENNReal.ofReal (2 * (d : ℝ) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) *
            (2 * (m : ℝ)) ^ (d - 1)) := by
      have hshell_le : volume (boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ)) ≤
          ENNReal.ofReal (2 * (d : ℝ) * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) := by
        refine (volume_boxShell_le hd (Nat.cast_nonneg _) s.coe_nonneg).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub_le : (2 * ((m - R₀ : ℕ) : ℝ)) ^ (d - 1) ≤ (2 * (m : ℝ)) ^ (d - 1) := by
          gcongr; exact Nat.sub_le m R₀
        gcongr
      calc
        volume (⋃ j : Fin d → Fin (n / m),
            c j +ᵥ boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ))
            ≤ ∑ j : Fin d → Fin (n / m),
                volume (c j +ᵥ boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ)) :=
          measure_iUnion_fintype_le _ _
        _ = ∑ _j : Fin d → Fin (n / m), volume (boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ)) := by
          simp_rw [measure_vadd]
        _ ≤ ∑ _j : Fin d → Fin (n / m),
              ENNReal.ofReal (2 * (d : ℝ) * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) :=
          Finset.sum_le_sum fun _ _ ↦ hshell_le
        _ = ENNReal.ofReal (((n / m : ℕ) : ℝ) ^ d) *
              ENNReal.ofReal (2 * (d : ℝ) * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            Nat.cast_pow]
        _ = ENNReal.ofReal (2 * (d : ℝ) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) *
              (2 * (m : ℝ)) ^ (d - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
    have hsurf := Subadditive.cubeVol_sub_mul_cubeVol_le_surface_error (d := d) (n := n)
      (Nat.zero_lt_of_lt hm) hm.le
    have hvol_le : volume E ≤
        ENNReal.ofReal (4 * (d : ℝ) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
          2 * (d : ℝ) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) := by
      calc
        volume E ≤ volume (closedCube d n \ U) +
            volume (⋃ j : Fin d → Fin (n / m),
              c j +ᵥ boxShell d ((m - R₀ : ℕ) : ℝ) (s : ℝ)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((2 * (d : ℝ)) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) *
              (2 * (m : ℝ)) ^ (d - 1) +
              (2 * (d : ℝ)) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) +
            ENNReal.ofReal (2 * (d : ℝ) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) *
              (2 * (m : ℝ)) ^ (d - 1)) := by
          rw [hvol_diff]
          exact add_le_add (ENNReal.ofReal_le_ofReal hsurf) hvol_shells
        _ = ENNReal.ofReal (4 * (d : ℝ) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) *
              (2 * (m : ℝ)) ^ (d - 1) +
              2 * (d : ℝ) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hlam0 : 0 ≤ lam := ENNReal.toReal_nonneg
  have herr : 2 * (lam * volume.real E) ≤
      8 * (d : ℝ) * lam * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
        4 * (d : ℝ) * lam * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hvol_E (by positivity : 0 ≤ 2 * lam)
    linarith
  have hrhs_eq : ∫ x, (windowKClusterBetti (isBounded_closedCube d n) k r s hrs x : ℝ) ∂P =
      expectedClosedCubeBetti P k r s hrs n := rfl
  rw [hrhs_eq] at hint_mono
  change _ ≤ expectedClosedCubeBetti P k r s hrs n
  dsimp only [lam] at herr ⊢
  linarith

/-- Integer-scale expected Betti density convergence for `1 ≤ d`. -/
private lemma exists_tendsto_expectedClosedCubeBetti_div_pos {d : ℕ} (hd : 1 ≤ d)
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    ∃ β ∈ Set.Icc 0 (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal,
      Tendsto (fun n : ℕ ↦ expectedClosedCubeBetti P k r s hrs n / Subadditive.cubeVol d n)
        atTop (𝓝 β) := by
  have hsup := isErodedCubeSuperadditiveWith_expectedClosedCubeBetti hd hstat hfin k hrs
  refine hsup.exists_tendsto_div_cubeVol_of_bounds (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · rw [zero_mul, expectedClosedCubeBetti_def]
    exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  · rw [expectedClosedCubeBetti_def]
    have hle : ∫ ω, (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ) ∂P ≤
        ∫ ω, ((ω.pts ∩ closedCube d n).ncard : ℝ) ∂P :=
      integral_mono
        (integrable_windowKClusterBetti hstat hfin (isBounded_closedCube d n)
          (measurableSet_closedCube d n) k hrs)
        (integrable_windowCount_real hstat hfin (isBounded_closedCube d n)
          (measurableSet_closedCube d n))
        fun ω ↦ by exact_mod_cast windowKClusterBetti_le_ncard (isBounded_closedCube d n) k hrs ω
    rw [integral_windowCount_real hstat hfin (isBounded_closedCube d n)
      (measurableSet_closedCube d n), Measure.real_def, volume_closedCube,
      ENNReal.toReal_ofReal (Subadditive.cubeVol_nonneg d n)] at hle
    exact hle

end ErodedCubeBetti

/-! ### 4. Continuous-Scale Expected Betti Density Limit -/

section ContinuousScaleBetti

/-- Auxiliary convergence `(2 * ⌊L / 2⌋₊) / L → 1` as `L → ∞`. -/
private lemma tendsto_two_mul_floor_half_div_self :
    Tendsto (fun L : ℝ ↦ (2 * (⌊L / 2⌋₊ : ℝ)) / L) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun L : ℝ ↦ 1 - 2 / L) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hlt : L / 2 - 1 < (⌊L / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor (L / 2)
    rw [le_div_iff₀ hL]
    have hmul : (1 - 2 / L) * L = L - 2 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hle : (⌊L / 2⌋₊ : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hL]
    linarith

/-- Continuous-scale expected Betti density convergence for every dimension `d : ℕ`:
`L^{-d} * E[β_0^{r, s}((P ∩ Q_L)^(k))] → limitingKClusterBetti P k r s hrs` as `L → ∞`. -/
theorem tendsto_expectedWindowKClusterBetti_div {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    Tendsto (fun L : ℝ ↦ (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L)
      atTop (𝓝 (limitingKClusterBetti P k r s hrs)) := by
  suffices hEx : ∃ β : ℝ,
      Tendsto (fun L : ℝ ↦ (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L) atTop (𝓝 β) by
    obtain ⟨β, hβ⟩ := hEx
    rwa [limitingKClusterBetti_def, hβ.limUnder_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨expectedWindowKClusterBetti P k r s hrs 1, ?_⟩
    have hconst : (fun L : ℝ ↦ (L ^ 0)⁻¹ * expectedWindowKClusterBetti P k r s hrs L) =
        fun _ ↦ expectedWindowKClusterBetti P k r s hrs 1 := by
      funext L
      simp only [pow_zero, inv_one, one_mul, expectedWindowKClusterBetti_def]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hbox : centeredBox 0 L = centeredBox 0 1 := by
        ext x; simp [mem_centeredBox]
      exact congrArg (Nat.cast : ℕ → ℝ)
        (windowKClusterBetti_congr_set _ _ hbox k hrs ω)
    rw [hconst]
    exact tendsto_const_nhds
  · obtain ⟨β, _, hβ_nat⟩ := exists_tendsto_expectedClosedCubeBetti_div_pos hd hstat hfin k hrs
    refine ⟨β, ?_⟩
    let lam : ℝ := (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal
    have hlam0 : 0 ≤ lam := ENNReal.toReal_nonneg
    have hfloor_tendsto : Tendsto (fun L : ℝ ↦ ⌊L / 2⌋₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * (N : ℝ), fun L hL ↦ Nat.le_floor (by linarith)⟩
    have hmain : Tendsto (fun L : ℝ ↦
        (L ^ d)⁻¹ * expectedClosedCubeBetti P k r s hrs ⌊L / 2⌋₊) atTop (𝓝 β) := by
      have hprod : Tendsto (fun L : ℝ ↦
          ((2 * (⌊L / 2⌋₊ : ℝ)) / L) ^ d *
            (expectedClosedCubeBetti P k r s hrs ⌊L / 2⌋₊ /
              Subadditive.cubeVol d ⌊L / 2⌋₊)) atTop (𝓝 (1 ^ d * β)) :=
        (tendsto_two_mul_floor_half_div_self.pow d).mul (hβ_nat.comp hfloor_tendsto)
      rw [one_pow, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
      have hn_pos : 0 < ⌊L / 2⌋₊ := Nat.floor_pos.mpr (by linarith)
      have hvol_pos : (0 : ℝ) < Subadditive.cubeVol d ⌊L / 2⌋₊ := Subadditive.cubeVol_pos hn_pos
      have hL_pos : (0 : ℝ) < L := by linarith
      rw [Subadditive.cubeVol_apply] at hvol_pos ⊢
      rw [div_pow]
      field_simp [hvol_pos.ne', (pow_pos hL_pos d).ne']
    have herr_lim : Tendsto (fun L : ℝ ↦
        2 * lam * ((1 - ((2 * (⌊L / 2⌋₊ : ℝ)) / L) ^ d) +
          2 * (d : ℝ) * (s : ℝ) / L)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ ↦ 1 - ((2 * (⌊L / 2⌋₊ : ℝ)) / L) ^ d) atTop (𝓝 (1 - 1 ^ d)) :=
        tendsto_const_nhds.sub (tendsto_two_mul_floor_half_div_self.pow d)
      have h2 : Tendsto (fun L : ℝ ↦ 2 * (d : ℝ) * (s : ℝ) / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (h1.add h2).const_mul (2 * lam)
    have hdiff_bound : ∀ᶠ L : ℝ in atTop,
        |(L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L -
          (L ^ d)⁻¹ * expectedClosedCubeBetti P k r s hrs ⌊L / 2⌋₊| ≤
          2 * lam * ((1 - ((2 * (⌊L / 2⌋₊ : ℝ)) / L) ^ d) +
            2 * (d : ℝ) * (s : ℝ) / L) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
      set n := ⌊L / 2⌋₊
      have hL_pos : (0 : ℝ) < L := by linarith
      have h2n_le : 2 * (n : ℝ) ≤ L := by
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ L / 2)
        linarith
      have hsub : closedCube d n ⊆ centeredBox d L := by
        rw [← centeredBox_two_mul_nat d n]
        exact monotone_centeredBox d h2n_le
      let E : Set (EuclideanSpace ℝ (Fin d)) :=
        (centeredBox d L \ closedCube d n) ∪ boxShell d (n : ℝ) (s : ℝ)
      have hEb : IsBounded E :=
        ((isBounded_centeredBox d L).subset sdiff_subset).union (isBounded_boxShell d _ _)
      have hEm : MeasurableSet E :=
        ((measurableSet_centeredBox d L).diff (measurableSet_closedCube d n)).union
          (measurableSet_boxShell d _ _)
      have hpt_abs (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
          |(windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
            (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ)| ≤
            2 * ((ω.pts ∩ E).ncard : ℝ) := by
        have hstab_int := abs_windowKClusterBetti_sub_of_subset (isBounded_centeredBox d L)
          hsub k hrs ω
        have hstab_real :
            |(windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
              (windowKClusterBetti ((isBounded_centeredBox d L).subset hsub) k r s hrs ω : ℝ)| ≤
            2 * ((ω.pts ∩ (centeredBox d L ∩
              minkowskiHalo (centeredBox d L \ closedCube d n) (s : ℝ))).ncard : ℝ) := by
          exact_mod_cast hstab_int
        have hcongr := windowKClusterBetti_congr_set ((isBounded_centeredBox d L).subset hsub)
          (isBounded_closedCube d n) rfl k hrs ω
        rw [hcongr] at hstab_real
        have hhalo : centeredBox d L ∩ minkowskiHalo (centeredBox d L \ closedCube d n) (s : ℝ) ⊆
            E := inter_minkowskiHalo_sdiff_closedCube_subset n (s : ℝ)
        have hncard_le :
            ((ω.pts ∩ (centeredBox d L ∩
              minkowskiHalo (centeredBox d L \ closedCube d n) (s : ℝ))).ncard : ℝ) ≤
            ((ω.pts ∩ E).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts hhalo)
            (ω.finite_inter hEb)
        linarith
      have hint1 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
        (measurableSet_centeredBox d L) k hrs
      have hint2 := integrable_windowKClusterBetti hstat hfin (isBounded_closedCube d n)
        (measurableSet_closedCube d n) k hrs
      have hdiff_int :
          |expectedWindowKClusterBetti P k r s hrs L -
            expectedClosedCubeBetti P k r s hrs n| ≤
            2 * (lam * volume.real E) := by
        rw [expectedWindowKClusterBetti_def, expectedClosedCubeBetti_def,
          ← integral_sub hint1 hint2]
        calc
          |∫ ω, ((windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
              (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ)) ∂P|
              ≤ ∫ ω, |(windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) -
                (windowKClusterBetti (isBounded_closedCube d n) k r s hrs ω : ℝ)| ∂P :=
            abs_integral_le_integral_abs
          _ ≤ ∫ ω, 2 * ((ω.pts ∩ E).ncard : ℝ) ∂P :=
            integral_mono (hint1.sub hint2).abs
              ((integrable_windowCount_real hstat hfin hEb hEm).const_mul 2) hpt_abs
          _ = 2 * (lam * volume.real E) := by
            rw [integral_const_mul, integral_windowCount_real hstat hfin hEb hEm]
      have hvol_E : volume.real E ≤
          (L ^ d - (2 * (n : ℝ)) ^ d) + 2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by
        have hdiff_v : volume (centeredBox d L \ closedCube d n) =
            ENNReal.ofReal (L ^ d - (2 * (n : ℝ)) ^ d) := by
          rw [measure_sdiff hsub (measurableSet_closedCube d n).nullMeasurableSet
              (isBounded_closedCube d n).measure_lt_top.ne,
            volume_centeredBox d hL_pos.le, volume_closedCube, Subadditive.cubeVol_apply,
            ENNReal.ofReal_sub _ (by positivity)]
        have hvol_le : volume E ≤
            ENNReal.ofReal ((L ^ d - (2 * (n : ℝ)) ^ d) +
              2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) := by
          calc
            volume E ≤ volume (centeredBox d L \ closedCube d n) +
                volume (boxShell d (n : ℝ) (s : ℝ)) := measure_union_le _ _
            _ ≤ ENNReal.ofReal (L ^ d - (2 * (n : ℝ)) ^ d) +
                ENNReal.ofReal (2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) := by
              rw [hdiff_v]
              exact add_le_add_right
                (volume_boxShell_le hd (Nat.cast_nonneg _) s.coe_nonneg) _
            _ = ENNReal.ofReal ((L ^ d - (2 * (n : ℝ)) ^ d) +
                  2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) :=
              (ENNReal.ofReal_add (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) h2n_le d))
                (by positivity)).symm
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
          (ENNReal.toReal_ofReal (add_nonneg
            (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) h2n_le d)) (by positivity)))
      have hvol_div : (L ^ d)⁻¹ * volume.real E ≤
          (1 - ((2 * (n : ℝ)) / L) ^ d) + 2 * (d : ℝ) * (s : ℝ) / L := by
        have hpow_le : (2 * (n : ℝ)) ^ (d - 1) ≤ L ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) h2n_le (d - 1)
        have hLd_eq : L ^ d = L ^ (d - 1) * L := by
          conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
        have hterm1 : (L ^ d)⁻¹ * (L ^ d - (2 * (n : ℝ)) ^ d) =
            1 - ((2 * (n : ℝ)) / L) ^ d := by
          rw [div_pow]
          field_simp [(pow_pos hL_pos d).ne']
        have hterm2 : (L ^ d)⁻¹ * (2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) ≤
            2 * (d : ℝ) * (s : ℝ) / L := by
          calc
            (L ^ d)⁻¹ * (2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1))
                ≤ (L ^ d)⁻¹ * (2 * (d : ℝ) * (s : ℝ) * L ^ (d - 1)) := by gcongr
            _ = 2 * (d : ℝ) * (s : ℝ) / L := by
              rw [hLd_eq]
              field_simp [(pow_pos hL_pos (d - 1)).ne', hL_pos.ne']
        calc
          (L ^ d)⁻¹ * volume.real E
              ≤ (L ^ d)⁻¹ * ((L ^ d - (2 * (n : ℝ)) ^ d) +
                  2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hvol_E (by positivity)
          _ = (L ^ d)⁻¹ * (L ^ d - (2 * (n : ℝ)) ^ d) +
                (L ^ d)⁻¹ * (2 * (d : ℝ) * (s : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) := mul_add _ _ _
          _ ≤ (1 - ((2 * (n : ℝ)) / L) ^ d) + 2 * (d : ℝ) * (s : ℝ) / L := by
            rw [hterm1]; exact add_le_add_right hterm2 _
      have hfactor :
          |(L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L -
            (L ^ d)⁻¹ * expectedClosedCubeBetti P k r s hrs n| =
            (L ^ d)⁻¹ * |expectedWindowKClusterBetti P k r s hrs L -
              expectedClosedCubeBetti P k r s hrs n| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      rw [hfactor]
      calc
        (L ^ d)⁻¹ * |expectedWindowKClusterBetti P k r s hrs L -
              expectedClosedCubeBetti P k r s hrs n|
            ≤ (L ^ d)⁻¹ * (2 * (lam * volume.real E)) :=
          mul_le_mul_of_nonneg_left hdiff_int (by positivity)
        _ = 2 * lam * ((L ^ d)⁻¹ * volume.real E) := by ring
        _ ≤ 2 * lam * ((1 - ((2 * (n : ℝ)) / L) ^ d) + 2 * (d : ℝ) * (s : ℝ) / L) :=
          mul_le_mul_of_nonneg_left hvol_div (by positivity)
    have hdiff_zero : Tendsto (fun L : ℝ ↦
        (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L -
          (L ^ d)⁻¹ * expectedClosedCubeBetti P k r s hrs ⌊L / 2⌋₊) atTop (𝓝 0) :=
      squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hdiff_bound) herr_lim
    simpa using hdiff_zero.add hmain

/-- Integer-scale expected Betti density convergence for every dimension `d : ℕ`:
`expectedClosedCubeBetti P k r s hrs n / cubeVol d n → limitingKClusterBetti P k r s hrs`. -/
theorem tendsto_expectedClosedCubeBetti_div {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    Tendsto (fun n : ℕ ↦ expectedClosedCubeBetti P k r s hrs n / Subadditive.cubeVol d n)
      atTop (𝓝 (limitingKClusterBetti P k r s hrs)) := by
  have hcont := tendsto_expectedWindowKClusterBetti_div hstat hfin k hrs
  have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  refine (hcont.comp h2n).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [expectedWindowKClusterBetti_two_mul_nat, Subadditive.cubeVol_apply, div_eq_inv_mul]

/-- Nonnegativity of `limitingKClusterBetti P k r s hrs`. -/
theorem limitingKClusterBetti_nonneg {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    0 ≤ limitingKClusterBetti P k r s hrs := by
  refine ge_of_tendsto (tendsto_expectedWindowKClusterBetti_div hstat hfin k hrs) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  refine mul_nonneg (by positivity) ?_
  rw [expectedWindowKClusterBetti_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Upper bound `limitingKClusterBetti P k r s hrs ≤ λ_P`. -/
theorem limitingKClusterBetti_le_intensity {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s : ℝ≥0} (hrs : r ≤ s) :
    limitingKClusterBetti P k r s hrs ≤
      (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal := by
  refine le_of_tendsto (tendsto_expectedWindowKClusterBetti_div hstat hfin k hrs) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hle : expectedWindowKClusterBetti P k r s hrs L ≤
      (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal * L ^ d := by
    rw [expectedWindowKClusterBetti_def]
    calc
      ∫ ω, (windowKClusterBetti (isBounded_centeredBox d L) k r s hrs ω : ℝ) ∂P
          ≤ ∫ ω, ((ω.pts ∩ centeredBox d L).ncard : ℝ) ∂P :=
        integral_mono
          (integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
            (measurableSet_centeredBox d L) k hrs)
          (integrable_windowCount_real hstat hfin (isBounded_centeredBox d L)
            (measurableSet_centeredBox d L))
          fun ω ↦ by exact_mod_cast windowKClusterBetti_le_ncard (isBounded_centeredBox d L) k hrs ω
      _ = (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal * L ^ d := by
        rw [integral_windowCount_real hstat hfin (isBounded_centeredBox d L)
          (measurableSet_centeredBox d L), Measure.real_def, volume_centeredBox d hL.le,
          ENNReal.toReal_ofReal (by positivity)]
  calc
    (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s hrs L
        ≤ (L ^ d)⁻¹ *
            ((∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal * L ^ d) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toReal := by
      field_simp [(pow_pos hL d).ne']

end ContinuousScaleBetti

end Papers.arxiv_2310_00350
