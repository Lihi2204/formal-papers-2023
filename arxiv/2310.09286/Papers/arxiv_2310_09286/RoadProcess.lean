module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.LineMeasure
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Poisson Process of Roads, Scaling, Invariance, and Driving Distance Metric

Formalization of the Section 3 setup (`\label{sec:roads}`) of Guillaume Blanc, *Percolation with
invariant Poisson processes of lines in the $3$-regular tree* (`arXiv:2310.09286v1`), under
standard Lean axioms:

- Speed space $\mathbb{R}_+^*$ (`SpeedPos`), road space $\mathbb{L} \times \mathbb{R}_+^*$
  (`Road3`), speed intensity $(\beta - 1)v^{-\beta}\,\mathrm{d}v$ (`speedMeasure`), road
  intensity $\nu = (\beta - 1)\mu \otimes v^{-\beta}\,\mathrm{d}v$ (`roadIntensity`), and Poisson
  road process law `roadPoissonLaw β` (`\label{sec:roads}`).
- Speed-scaling distributional identity
  $\Pi_\alpha \stackrel{d}{=} \{(\ell, \alpha^{1/(\beta-1)} v) : (\ell, v) \in \Pi\}$ and
  graph-automorphism invariance $\phi_* \Pi \stackrel{d}{=} \Pi$.
- Fastest road speeds $V_{x,y}$ (`fastestSpeedBetween`) and $V_x$ (`fastestSpeedAt`), and the
  driving distance metric $T(x, y) = \tau(\pi; x, y)$ (`\eqref{eq:tau}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_09286

private lemma countableTree3 : Countable Tree3 := SimpleGraph.instCountableRegularTreeVertex 3

/-! ### 1. Speed Space $\mathbb{R}_+^*$, Road Space, and Intensity Measure $\nu$ -/

section RoadIntensity

/-- The space $\mathbb{R}_+^* = (0, \infty)$ of positive road speeds. -/
abbrev SpeedPos : Type := Set.Ioi (0 : ℝ)

/-- The space $\mathbb{L} \times \mathbb{R}_+^*$ of roads $(\ell, v)$ in $\mathbb{T}$. -/
abbrev Road3 : Type := Line3 × SpeedPos

instance instMeasurableSpaceTree3 : MeasurableSpace Tree3 := ⊤

theorem measurableSet_Ici_speedPos (v : SpeedPos) : MeasurableSet (Set.Ici v) :=
  measurableSet_Ici.preimage continuous_subtype_val.measurable

theorem measurableSet_linePasses (x : Tree3) : MeasurableSet (linePasses x) := by
  have _ := countableTree3
  rw [show linePasses x = ⋃ y : Tree3, if _ : x ≠ y then linePassesBoth x y else ∅ by
    ext ℓ; simp only [mem_linePasses_iff, Set.mem_iUnion, dite_eq_ite]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
      rw [ha_range] at hx; obtain ⟨m, rfl⟩ := hx
      have hne : a m ≠ a (m + 1) := fun h ↦ by
        have hd := ha_geo m (m + 1); rw [h, SimpleGraph.dist_self] at hd; omega
      exact ⟨a (m + 1), by simp [hne, mem_linePassesBoth_iff, ha_range]⟩
    · split_ifs at hy with hne; · exact (mem_linePassesBoth_iff.mp hy).1
      · exact False.elim hy]
  refine MeasurableSet.iUnion fun y ↦ ?_
  split_ifs with hne; · exact (isClopen_linePassesBoth hne).isOpen.measurableSet
  · exact MeasurableSet.empty

/-- Reference Lebesgue measure restricted to $\mathbb{R}_+^* = (0, \infty)$. -/
noncomputable def speedBaseMeasure : Measure SpeedPos := Measure.comap Subtype.val volume

theorem speedBaseMeasure_def : speedBaseMeasure = Measure.comap Subtype.val volume := rfl

private lemma measurableEmbedding_speedPos : MeasurableEmbedding (Subtype.val : SpeedPos → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

private lemma speedBaseMeasure_apply (s : Set SpeedPos) :
    speedBaseMeasure s = volume (Subtype.val '' s) :=
  measurableEmbedding_speedPos.comap_apply volume s

instance instSigmaFiniteSpeedBaseMeasure : SigmaFinite speedBaseMeasure := by
  refine ⟨⟨⟨fun n : ℕ ↦ Subtype.val ⁻¹' Set.Icc (-(n : ℝ)) (n : ℝ), fun _ ↦ trivial,
    fun n ↦ (speedBaseMeasure_apply _ ▸ (measure_mono (Set.image_preimage_subset _ _)).trans_lt
      measure_Icc_lt_top), ?_⟩⟩⟩
  ext v; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge v.1; have _ : (0 : ℝ) < v.1 := v.2
  exact ⟨n, by linarith [Nat.cast_nonneg (α := ℝ) n], hn⟩

/-- Speed density $(\beta - 1) v^{-\beta}$ with respect to Lebesgue measure on $(0, \infty)$. -/
noncomputable def speedDensity (β : ℝ) (v : SpeedPos) : ℝ≥0∞ :=
  ENNReal.ofReal ((β - 1) * (v.1) ^ (-β))

theorem speedDensity_def (β : ℝ) (v : SpeedPos) :
    speedDensity β v = ENNReal.ofReal ((β - 1) * (v.1) ^ (-β)) := rfl

theorem measurable_speedDensity (β : ℝ) : Measurable (speedDensity β) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_subtype_val.measurable.pow_const (-β)))

/-- The speed intensity measure $(\beta - 1) v^{-\beta}\,\mathrm{d}v$ on $\mathbb{R}_+^*$. -/
noncomputable def speedMeasure (β : ℝ) : Measure SpeedPos :=
  speedBaseMeasure.withDensity (speedDensity β)

theorem speedMeasure_def (β : ℝ) :
    speedMeasure β = speedBaseMeasure.withDensity (speedDensity β) := rfl

/-- Countable exhaustion of `SpeedPos` by compactly supported intervals $[1/(n+1), n+2)$. -/
noncomputable def speedSpanSet (n : ℕ) : Set SpeedPos :=
  Subtype.val ⁻¹' Set.Ico (1 / ((n : ℝ) + 1)) ((n : ℝ) + 2)

theorem iUnion_speedSpanSet : ⋃ n : ℕ, speedSpanSet n = Set.univ := by
  ext v; simp only [Set.mem_iUnion, speedSpanSet, Set.mem_preimage, Set.mem_Ico, Set.mem_univ,
    iff_true]
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / v.1); obtain ⟨n₂, hn₂⟩ := exists_nat_ge v.1
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; have h1 : 1 < (n₁ : ℝ) * v.1 := (div_lt_iff₀ v.2).mp hn₁
    have h2 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left _ _); nlinarith [v.2]
  · have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _); linarith

theorem speedMeasure_speedSpanSet_lt_top (β : ℝ) (n : ℕ) :
    speedMeasure β (speedSpanSet n) < ⊤ := by
  rw [speedMeasure, speedSpanSet,
    withDensity_apply _ (measurableSet_Ico.preimage continuous_subtype_val.measurable)]
  have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let C : ℝ := |β - 1| * max ((1 / ((n : ℝ) + 1)) ^ (-β)) (((n : ℝ) + 2) ^ (-β))
  refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal C) measurable_const fun v hv ↦
    ENNReal.ofReal_le_ofReal ?_).trans_lt ?_
  · simp only [Set.mem_preimage, Set.mem_Ico] at hv
    have hrpow : (v.1) ^ (-β) ≤ max ((1 / ((n : ℝ) + 1)) ^ (-β)) (((n : ℝ) + 2) ^ (-β)) := by
      rcases le_or_gt 0 (-β) with hβ | hβ
      · exact le_max_of_le_right (Real.rpow_le_rpow v.2.le hv.2.le hβ)
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha hv.1 hβ.le)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg v.2.le _)).trans
      (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _))
  · rw [setLIntegral_const, speedBaseMeasure_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (Set.image_preimage_subset _ _)).trans_lt measure_Ico_lt_top)

instance instSigmaFiniteSpeedMeasure (β : ℝ) : SigmaFinite (speedMeasure β) :=
  ⟨⟨⟨speedSpanSet, fun _ ↦ trivial, speedMeasure_speedSpanSet_lt_top β, iUnion_speedSpanSet⟩⟩⟩

/-- Every singleton `{v₀}` in `SpeedPos` has zero `speedMeasure`. -/
@[simp] theorem speedMeasure_singleton (β : ℝ) (v₀ : SpeedPos) : speedMeasure β {v₀} = 0 := by
  rw [speedMeasure, withDensity_apply _ (measurableSet_singleton v₀)]
  exact setLIntegral_measure_zero _ _
    (by rw [speedBaseMeasure_apply, Set.image_singleton, measure_singleton])

private lemma lintegral_Ioi_rpow_tail {β a : ℝ} (hβ : 1 < β) (ha : 0 < a) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal ((β - 1) * x ^ (-β)) ∂volume =
      ENNReal.ofReal (a ^ (-(β - 1))) := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hIoc (n : ℕ) :
      ∫⁻ x in Set.Ioc a (a + (n : ℝ)), ENNReal.ofReal ((β - 1) * x ^ (-β)) ∂volume =
      ENNReal.ofReal (a ^ (-(β - 1)) - (a + (n : ℝ)) ^ (-(β - 1))) := by
    have hab : a ≤ a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint : IntervalIntegrable (fun x : ℝ ↦ (β - 1) * x ^ (-β)) volume a (a + (n : ℝ)) :=
      (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id
        fun x hx ↦ Or.inl (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hx).1).ne')).intervalIntegrable
    have hval : ∫ x in a..(a + (n : ℝ)), (β - 1) * x ^ (-β) =
        a ^ (-(β - 1)) - (a + (n : ℝ)) ^ (-(β - 1)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
        convert (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hx).1).ne') (p := -(β - 1))).neg
          using 1
        rw [show -(β - 1) - 1 = -β by ring]; ring) hint]; simp only [Pi.neg_apply]; ring
    rw [← hval, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hint.1 (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx ↦ mul_nonneg hβ1.le (Real.rpow_nonneg (lt_trans ha hx.1).le _))]
  have hunion : Set.Ioi a = ⋃ n : ℕ, Set.Ioc a (a + (n : ℝ)) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge (x - a); ⟨n, hx, by linarith⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((β - 1) * x ^ (-β))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-β)))
  have hind_eq : (Set.Ioi a).indicator f = ⨆ n : ℕ, (Set.Ioc a (a + (n : ℝ))).indicator f := by
    ext x; rw [iSup_apply]; by_cases hx : x ∈ Set.Ioi a
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hunion ▸ hx); rw [Set.indicator_of_mem hx]
      exact le_antisymm ((Set.indicator_of_mem hn f).symm.trans_le
        (@le_iSup ℝ≥0∞ ℕ _ (fun k : ℕ ↦ (Set.Ioc a (a + (k : ℝ))).indicator f x) n))
        (iSup_le fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl)
    · have hnot : ∀ n : ℕ, x ∉ Set.Ioc a (a + (n : ℝ)) :=
        fun n hxn ↦ hx (hunion ▸ Set.mem_iUnion.mpr ⟨n, hxn⟩); simp [hx, hnot]
  rw [← lintegral_indicator measurableSet_Ioi, hind_eq]; simp only [iSup_apply]
  rw [lintegral_iSup (fun _ ↦ hf_meas.indicator measurableSet_Ioc)
      (fun m n hmn x ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_right (by gcongr)) (fun _ ↦ zero_le) x),
    show (fun n : ℕ ↦ ∫⁻ x, (Set.Ioc a (a + (n : ℝ))).indicator f x ∂volume) =
      fun n : ℕ ↦ ENNReal.ofReal (a ^ (-(β - 1)) - (a + (n : ℝ)) ^ (-(β - 1))) by
      ext n; rw [lintegral_indicator measurableSet_Ioc]; exact hIoc n]
  have hsub : Tendsto (fun n : ℕ ↦ a ^ (-(β - 1)) - (a + (n : ℝ)) ^ (-(β - 1))) atTop
      (𝓝 (a ^ (-(β - 1)))) := by
    simpa using tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hβ1).comp
      (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop))
  exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal
    (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (neg_nonpos.mpr hβ1.le)) _)) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub)

private lemma speedBaseMeasure_restrict_map_val {s : Set SpeedPos} (hs : MeasurableSet s) :
    (speedBaseMeasure.restrict s).map Subtype.val = volume.restrict (Subtype.val '' s) := by
  rw [← Set.preimage_image_eq s Subtype.val_injective, speedBaseMeasure,
    ← measurableEmbedding_speedPos.restrict_map, measurableEmbedding_speedPos.map_comap,
    Subtype.range_val, Set.preimage_image_eq s Subtype.val_injective,
    Measure.restrict_restrict (measurableEmbedding_speedPos.measurableSet_image.mpr hs),
    Set.inter_eq_left.mpr (by rintro _ ⟨v, _, rfl⟩; exact v.2)]

/-- Tail mass of `speedMeasure β` on `[v₀, ∞)` for `β > 1`:
$\int_{v_0}^\infty (\beta - 1) v^{-\beta}\,\mathrm{d}v = v_0^{-(\beta - 1)}$. -/
theorem speedMeasure_Ici {β : ℝ} (hβ : 1 < β) (v₀ : SpeedPos) :
    speedMeasure β (Set.Ici v₀) = ENNReal.ofReal ((v₀.1) ^ (-(β - 1))) := by
  have hsplit : Set.Ici v₀ = {v₀} ∪ Set.Ioi v₀ := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi,
      le_iff_eq_or_lt, eq_comm]
  rw [hsplit, measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi,
    speedMeasure_singleton, zero_add, speedMeasure, withDensity_apply _ measurableSet_Ioi]
  have himg : Subtype.val '' (Set.Ioi v₀) = Set.Ioi v₀.1 := by
    ext x; exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun h ↦ ⟨⟨x, lt_trans v₀.2 h⟩, h, rfl⟩⟩
  have hlint := lintegral_map (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := β - 1)).mul (measurable_id.pow_const (-β))))
    continuous_subtype_val.measurable (μ := speedBaseMeasure.restrict (Set.Ioi v₀))
  rw [speedBaseMeasure_restrict_map_val measurableSet_Ioi, himg] at hlint
  exact hlint.symm.trans (lintegral_Ioi_rpow_tail hβ v₀.2)

/-- The intensity measure $\nu = (\beta - 1) \cdot \mu \otimes v^{-\beta}\,\mathrm{d}v$ on
`Road3 = Line3 × SpeedPos`. -/
noncomputable def roadIntensity (β : ℝ) : Measure Road3 := lineMeasure.prod (speedMeasure β)

theorem roadIntensity_def (β : ℝ) : roadIntensity β = lineMeasure.prod (speedMeasure β) := rfl

instance instSigmaFiniteRoadIntensity (β : ℝ) : SigmaFinite (roadIntensity β) := by
  rw [roadIntensity]; infer_instance

/-- Cylinder-tail formula for `roadIntensity β` (`β > 1`):
$\nu(\langle x, y \rangle \times [v_0, \infty)) = 2^{-d(x, y)} v_0^{-(\beta - 1)}$. -/
theorem roadIntensity_linePassesBoth_prod_Ici {β : ℝ} (hβ : 1 < β) {x y : Tree3} (hxy : x ≠ y)
    (v₀ : SpeedPos) :
    roadIntensity β (linePassesBoth x y ×ˢ Set.Ici v₀) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(tree3.dist x y : ℝ)) * (v₀.1) ^ (-(β - 1))) := by
  rw [roadIntensity, Measure.prod_prod, lineMeasure_linePassesBoth hxy, speedMeasure_Ici hβ v₀,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Vertex-cylinder tail formula for `roadIntensity β` (`β > 1`):
$\nu(\langle x \rangle \times [v_0, \infty)) = \frac{3}{4} v_0^{-(\beta - 1)}$. -/
theorem roadIntensity_linePasses_prod_Ici {β : ℝ} (hβ : 1 < β) (x : Tree3) (v₀ : SpeedPos) :
    roadIntensity β (linePasses x ×ˢ Set.Ici v₀) =
      ENNReal.ofReal ((3 / 4 : ℝ) * (v₀.1) ^ (-(β - 1))) := by
  rw [roadIntensity, Measure.prod_prod, lineMeasure_linePasses x, speedMeasure_Ici hβ v₀,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Canonical law of the Poisson process $\Pi$ of roads on $\mathbb{L} \times \mathbb{R}_+^*$
with intensity measure `roadIntensity β`. -/
noncomputable def roadPoissonLaw (β : ℝ) : Measure (Measure Road3) := (roadIntensity β).poissonLaw

instance instIsProbabilityMeasureRoadPoissonLaw (β : ℝ) :
    IsProbabilityMeasure (roadPoissonLaw β) := by rw [roadPoissonLaw]; infer_instance

theorem isPoissonRandomMeasure_roadPoissonLaw (β : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure (roadPoissonLaw β) id (roadIntensity β) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ (roadIntensity β).laplaceFunctional_poissonLaw hf)

theorem roadPoissonLaw_map_eval {β : ℝ} {A : Set Road3} (hA : MeasurableSet A)
    (hνA : roadIntensity β A < ⊤) :
    (roadPoissonLaw β).map (fun π ↦ π A) =
      (poissonMeasure (roadIntensity β A).toNNReal).map Nat.cast :=
  ((isPoissonRandomMeasure_roadPoissonLaw β).hasLaw hA hνA).map_eq

end RoadIntensity

/-! ### 2. Speed Scaling Property and Graph Automorphism Invariance -/

section ScalingAndInvariance

/-- Multiplication of a positive speed $v \in \mathbb{R}_+^*$ by $c \in \mathbb{R}_+^*$. -/
def scaleSpeed (c v : SpeedPos) : SpeedPos := ⟨c.1 * v.1, mul_pos c.2 v.2⟩

/-- Scaling the speed coordinate of a road $(\ell, v) \mapsto (\ell, c \cdot v)$. -/
def scaleRoadSpeed (c : SpeedPos) (r : Road3) : Road3 := (r.1, scaleSpeed c r.2)

theorem measurable_scaleSpeed (c : SpeedPos) : Measurable (scaleSpeed c) :=
  ((continuous_const.mul continuous_subtype_val).subtype_mk _).measurable

theorem measurable_scaleRoadSpeed (c : SpeedPos) : Measurable (scaleRoadSpeed c) :=
  measurable_fst.prodMk ((measurable_scaleSpeed c).comp measurable_snd)

/-- Change of variables on `speedMeasure β` (`β > 1`): scaling speeds by $c > 0$ multiplies the
speed intensity by $c^{\beta - 1}$. -/
theorem map_scaleSpeed_speedMeasure {β : ℝ} (hβ : 1 < β) (c : SpeedPos) :
    (speedMeasure β).map (scaleSpeed c) = ENNReal.ofReal (c.1 ^ (β - 1)) • speedMeasure β := by
  ext s hs; rw [Measure.map_apply (measurable_scaleSpeed c) hs, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, speedMeasure, withDensity_apply _ ((measurable_scaleSpeed c) hs),
    withDensity_apply _ hs]
  let S : Set ℝ := Subtype.val '' s
  have hS : MeasurableSet S := measurableEmbedding_speedPos.measurableSet_image.mpr hs
  let mulc : ℝ → ℝ := fun x ↦ c.1 * x
  have hmulc : Measurable mulc := (measurable_const (a := c.1)).mul measurable_id
  have himg_pre : Subtype.val '' ((scaleSpeed c) ⁻¹' s) = mulc ⁻¹' S := by
    ext x; simp only [S, mulc, Set.mem_image, Set.mem_preimage, scaleSpeed]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨⟨c.1 * v.1, mul_pos c.2 v.2⟩, hv, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwx⟩; have hx0 : 0 < x := pos_of_mul_pos_right (hwx ▸ w.2) c.2.le
    exact ⟨⟨x, hx0⟩, (Subtype.ext hwx : w = ⟨c.1 * x, mul_pos c.2 hx0⟩) ▸ hw, rfl⟩
  have hmeas_fun : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((β - 1) * x ^ (-β))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-β)))
  have h1 := lintegral_map hmeas_fun continuous_subtype_val.measurable
    (μ := speedBaseMeasure.restrict ((scaleSpeed c) ⁻¹' s))
  have h2 := lintegral_map hmeas_fun continuous_subtype_val.measurable
    (μ := speedBaseMeasure.restrict s)
  rw [speedBaseMeasure_restrict_map_val ((measurable_scaleSpeed c) hs), himg_pre] at h1
  rw [speedBaseMeasure_restrict_map_val hs] at h2; dsimp only [speedDensity]
  rw [← h1, ← h2, ← lintegral_indicator (hS.preimage hmulc), ← lintegral_indicator hS]
  have hmap_vol : Measure.map mulc volume = ENNReal.ofReal c.1⁻¹ • volume := by
    simpa [mulc, abs_of_pos (inv_pos.mpr c.2)] using Real.map_volume_mul_left c.2.ne'
  let g_scaled : ℝ → ℝ≥0∞ :=
    Set.indicator S fun x : ℝ ↦ ENNReal.ofReal ((β - 1) * (c.1⁻¹ * x) ^ (-β))
  have hg_scaled_meas : Measurable g_scaled :=
    (ENNReal.measurable_ofReal.comp ((measurable_const (a := β - 1)).mul
      (((measurable_const (a := c.1⁻¹)).mul measurable_id).pow_const (-β)))).indicator hS
  have heq_ind : ∀ x : ℝ, g_scaled (mulc x) =
      Set.indicator (mulc ⁻¹' S) (fun y : ℝ ↦ ENNReal.ofReal ((β - 1) * y ^ (-β))) x := by
    intro x; dsimp only [g_scaled, mulc]
    by_cases hx : c.1 * x ∈ S <;> simp [hx, inv_mul_cancel_left₀ c.2.ne']
  have hmap_int := lintegral_map (μ := volume) hg_scaled_meas hmulc; simp_rw [heq_ind] at hmap_int
  rw [← hmap_int, hmap_vol, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hg_scaled_meas, ← lintegral_const_mul _ (hmeas_fun.indicator hS)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · have hy_mem : y ∈ S := hy; obtain ⟨v, _, rfl⟩ := hy; have _ : 0 < β - 1 := sub_pos.mpr hβ
    simp only [g_scaled, hy_mem, Set.indicator_of_mem]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr c.2.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg c.2.le _),
      Real.mul_rpow (inv_nonneg.mpr c.2.le) v.2.le, Real.inv_rpow c.2.le,
      Real.rpow_neg c.2.le, inv_inv]
    congr 1; calc c.1⁻¹ * ((β - 1) * (c.1 ^ β * v.1 ^ (-β))) =
          (c.1 ^ (-1 : ℝ) * c.1 ^ β) * ((β - 1) * v.1 ^ (-β)) := by rw [Real.rpow_neg_one]; ring
      _ = c.1 ^ (-1 + β) * ((β - 1) * v.1 ^ (-β)) := by rw [← Real.rpow_add c.2]
      _ = c.1 ^ (β - 1) * ((β - 1) * v.1 ^ (-β)) := by congr 2; ring
  · simp [g_scaled, hy]

/-- Scaling speeds by $c > 0$ multiplies `roadIntensity β` (`β > 1`) by $c^{\beta - 1}$. -/
theorem map_scaleRoadSpeed_roadIntensity {β : ℝ} (hβ : 1 < β) (c : SpeedPos) :
    (roadIntensity β).map (scaleRoadSpeed c) =
      ENNReal.ofReal (c.1 ^ (β - 1)) • roadIntensity β := by
  change (lineMeasure.prod (speedMeasure β)).map (Prod.map id (scaleSpeed c)) = _
  rw [← Measure.map_prod_map lineMeasure (speedMeasure β) measurable_id (measurable_scaleSpeed c),
    Measure.map_id, map_scaleSpeed_speedMeasure hβ c, roadIntensity, Measure.prod_smul_right]

/-- Distributional scaling property (`\label{sec:roads}`): for $\beta > 1$ and $\alpha > 0$,
pushing $\Pi$ forward along $(\ell, v) \mapsto (\ell, \alpha^{1/(\beta - 1)} v)$ produces a
Poisson process with intensity $\alpha \cdot \nu$. -/
theorem map_scaleRoadSpeed_roadPoissonLaw {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    (roadPoissonLaw β).map
        (Measure.map (scaleRoadSpeed ⟨α ^ (1 / (β - 1)), Real.rpow_pos_of_pos hα _⟩)) =
      (Real.toNNReal α • roadIntensity β).poissonLaw := by
  let c : SpeedPos := ⟨α ^ (1 / (β - 1)), Real.rpow_pos_of_pos hα _⟩
  have hprm := (isPoissonRandomMeasure_roadPoissonLaw β).map (measurable_scaleRoadSpeed c)
  have hint : (roadIntensity β).map (scaleRoadSpeed c) = Real.toNNReal α • roadIntensity β := by
    rw [map_scaleRoadSpeed_roadIntensity hβ c, ENNReal.ofReal]; congr 2; dsimp only [c]
    rw [← Real.rpow_mul hα.le, one_div_mul_cancel (sub_ne_zero.mpr hβ.ne'), Real.rpow_one]
  rw [hint] at hprm
  have hprm2 := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
    (Λ := Real.toNNReal α • roadIntensity β) measurable_id
    (fun _ hf ↦ (Real.toNNReal α • roadIntensity β).laplaceFunctional_poissonLaw hf)
  exact ((hprm.identDistrib hprm2).map_eq).trans Measure.map_id

/-- Homeomorphism of `Road3` induced by a graph automorphism `φ : tree3 ≃g tree3`, acting as
$(\ell, v) \mapsto (\phi(\ell), v)$. -/
noncomputable def autRoad (φ : tree3 ≃g tree3) : Road3 ≃ₜ Road3 :=
  (autLine φ).prodCongr (Homeomorph.refl SpeedPos)

theorem measurable_autRoad (φ : tree3 ≃g tree3) : Measurable (autRoad φ) :=
  (autRoad φ).continuous.measurable

/-- Automorphism invariance of the road intensity measure: $\phi_* \nu = \nu$. -/
theorem map_autRoad_roadIntensity (β : ℝ) (φ : tree3 ≃g tree3) :
    (roadIntensity β).map (autRoad φ) = roadIntensity β := by
  change (lineMeasure.prod (speedMeasure β)).map (Prod.map (autLine φ) id) = _
  rw [← Measure.map_prod_map lineMeasure (speedMeasure β) (measurable_autLine φ) measurable_id,
    isInvariant_lineMeasure φ, Measure.map_id, roadIntensity]

/-- Automorphism invariance of the Poisson road process: $\phi_* \Pi \stackrel{d}{=} \Pi$. -/
theorem map_autRoad_roadPoissonLaw (β : ℝ) (φ : tree3 ≃g tree3) :
    (roadPoissonLaw β).map (Measure.map (autRoad φ)) = roadPoissonLaw β := by
  have hprm := (isPoissonRandomMeasure_roadPoissonLaw β).map (measurable_autRoad φ)
  rw [map_autRoad_roadIntensity β φ] at hprm
  exact ((hprm.identDistrib (isPoissonRandomMeasure_roadPoissonLaw β)).map_eq).trans
    Measure.map_id

end ScalingAndInvariance

/-! ### 3. Fastest Speeds $V_{x,y}$, $V_x$, and Driving Distance Metric -/

section FastestSpeedsAndMetric

/-- Supremum of speeds of roads in `π` lying in a measurable set `E : Set Road3`, computed via
rational speed thresholds so measurability in `π` is immediate. -/
noncomputable def fastestSpeedIn (π : Measure Road3) (E : Set Road3) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (hq : 0 < q)
      (_ : 0 < π (E ∩ (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)))),
    ENNReal.ofReal (q : ℝ)

theorem fastestSpeedIn_def (π : Measure Road3) (E : Set Road3) :
    fastestSpeedIn π E = ⨆ (q : ℚ) (hq : 0 < q)
      (_ : 0 < π (E ∩ (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)))),
      ENNReal.ofReal (q : ℝ) := rfl

theorem fastestSpeedIn_mono {E₁ E₂ : Set Road3} (hsub : E₁ ⊆ E₂) (π : Measure Road3) :
    fastestSpeedIn π E₁ ≤ fastestSpeedIn π E₂ :=
  iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ le_iSup₂_of_le q hq
    (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ))
      (lt_of_lt_of_le hpos (measure_mono (Set.inter_subset_inter_left _ hsub))))

theorem measurable_fastestSpeedIn {E : Set Road3} (hE : MeasurableSet E) :
    Measurable (fun π : Measure Road3 ↦ fastestSpeedIn π E) := by
  refine Measurable.iSup fun q ↦ ?_
  by_cases hq : 0 < q
  · let A : Set Road3 := E ∩ (Set.univ ×ˢ Set.Ici ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩)
    have hset : MeasurableSet {π : Measure Road3 | 0 < π A} := measurableSet_lt measurable_const
      (Measure.measurable_coe (hE.inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))))
    rw [show (fun π : Measure Road3 ↦ ⨆ (hq' : 0 < q) (_ : 0 < π (E ∩ (Set.univ ×ˢ
        Set.Ici ⟨(q : ℝ), Rat.cast_pos.mpr hq'⟩))), ENNReal.ofReal (q : ℝ)) =
        {π | 0 < π A}.indicator (fun _ ↦ ENNReal.ofReal (q : ℝ)) by
      ext π; by_cases hπ : 0 < π A <;> simp [A, hq, hπ]]
    exact measurable_const.indicator hset
  · rw [show (fun π : Measure Road3 ↦ ⨆ (hq' : 0 < q) (_ : 0 < π (E ∩ (Set.univ ×ˢ
        Set.Ici ⟨(q : ℝ), Rat.cast_pos.mpr hq'⟩))), ENNReal.ofReal (q : ℝ)) = fun _ ↦ 0 by
      ext π; simp [hq]]
    exact measurable_const

theorem fastestSpeedIn_le_of_measure_eq_zero {π : Measure Road3} {E : Set Road3}
    {v₀ : SpeedPos} (hzero : π (E ∩ (Set.univ ×ˢ Set.Ici v₀)) = 0) :
    fastestSpeedIn π E ≤ ENNReal.ofReal v₀.1 := by
  refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt
  have hle : π (E ∩ (Set.univ ×ˢ Set.Ici ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩)) ≤
      π (E ∩ (Set.univ ×ˢ Set.Ici v₀)) := measure_mono
    (Set.inter_subset_inter_right _ (Set.prod_mono_right fun _ hv ↦ le_trans hlt.le hv))
  rw [hzero] at hle; exact not_lt_of_ge hle hpos

theorem measure_eq_zero_of_fastestSpeedIn_lt {π : Measure Road3} {E : Set Road3}
    {v₀ : SpeedPos} (hlt : fastestSpeedIn π E < ENNReal.ofReal v₀.1) :
    π (E ∩ (Set.univ ×ˢ Set.Ici v₀)) = 0 := by
  by_contra hne; have hpos : 0 < π (E ∩ (Set.univ ×ˢ Set.Ici v₀)) := pos_iff_ne_zero.mpr hne
  have hfin : fastestSpeedIn π E ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hlt_real : (fastestSpeedIn π E).toReal < v₀.1 := by
    simpa [ENNReal.toReal_ofReal (show (0 : ℝ) < v₀.1 from v₀.2).le] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt (show (0 : ℝ) < v₀.1 from v₀.2) hlt_real)
  have hq_pos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hq_lo)
  have hle : ENNReal.ofReal (q : ℝ) ≤ fastestSpeedIn π E :=
    le_iSup₂_of_le q hq_pos (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) (lt_of_lt_of_le hpos
      (measure_mono (Set.inter_subset_inter_right _
        (Set.prod_mono_right fun _ hv ↦ le_trans hq_hi.le hv)))))
  have hq_le : (q : ℝ) ≤ (fastestSpeedIn π E).toReal := by
    simpa [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hq_pos.le)] using
      ENNReal.toReal_mono hfin hle
  linarith [le_max_right (0 : ℝ) (fastestSpeedIn π E).toReal]

theorem ofReal_le_fastestSpeedIn_of_mem {π : Measure Road3} {E : Set Road3} {r : Road3}
    (hrE : r ∈ E) (hrπ : 0 < π {r}) : ENNReal.ofReal r.2.1 ≤ fastestSpeedIn π E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (max_lt (half_lt_self r.2.2) (sub_lt_self r.2.1 (NNReal.coe_pos.mpr hε)))
  have hq_pos : 0 < q :=
    Rat.cast_pos.mp (lt_trans (half_pos r.2.2) (lt_of_le_of_lt (le_max_left _ _) hq_lo))
  have hle_q : ENNReal.ofReal (q : ℝ) ≤ fastestSpeedIn π E :=
    le_iSup₂_of_le q hq_pos (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ))
      (lt_of_lt_of_le hrπ (measure_mono (Set.singleton_subset_iff.mpr ⟨hrE, trivial, hq_hi.le⟩))))
  calc ENNReal.ofReal r.2.1 ≤ ENNReal.ofReal ((q : ℝ) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_max_right (r.2.1 / 2) (r.2.1 - (ε : ℝ))])
    _ = ENNReal.ofReal (q : ℝ) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Rat.cast_nonneg.mpr hq_pos.le) (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
    _ ≤ fastestSpeedIn π E + (ε : ℝ≥0∞) := add_le_add_left hle_q _

theorem roadPoissonLaw_real_fastestSpeedIn_lt {β m : ℝ} (hβ : 1 < β) (hm : 0 < m)
    {L : Set Line3} (hL : MeasurableSet L) (hμL : lineMeasure L = ENNReal.ofReal m)
    (v₀ : SpeedPos) :
    (roadPoissonLaw β).real {π | fastestSpeedIn π (L ×ˢ Set.univ) < ENNReal.ofReal v₀.1} =
      Real.exp (-(m * (v₀.1) ^ (-(β - 1)))) := by
  let A (w : SpeedPos) : Set Road3 := L ×ˢ Set.Ici w
  have hνA (w : SpeedPos) : roadIntensity β (A w) = ENNReal.ofReal (m * (w.1) ^ (-(β - 1))) := by
    rw [roadIntensity, Measure.prod_prod, hμL, speedMeasure_Ici hβ w, ← ENNReal.ofReal_mul hm.le]
  have hvoid (w : SpeedPos) :
      (roadPoissonLaw β).real {π | π (A w) = 0} = Real.exp (-(m * (w.1) ^ (-(β - 1)))) := by
    have hAm : MeasurableSet (A w) := hL.prod (measurableSet_Ici_speedPos w)
    have hmap := roadPoissonLaw_map_eval hAm (by rw [hνA w]; exact ENNReal.ofReal_lt_top)
    rw [show {π : Measure Road3 | π (A w) = 0} = (fun π ↦ π (A w)) ⁻¹' {0} from rfl,
      Measure.real, ← Measure.map_apply (Measure.measurable_coe hAm) (measurableSet_singleton 0),
      hmap, Measure.map_apply measurable_from_top (measurableSet_singleton 0),
      show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' ({0} : Set ℝ≥0∞) = {0} by ext n; simp]
    change (poissonMeasure (roadIntensity β (A w)).toNNReal).real {0} = _
    rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]
    change Real.exp (-((roadIntensity β (A w)).toReal)) = _
    rw [hνA w, ENNReal.toReal_ofReal (mul_nonneg hm.le (Real.rpow_nonneg w.2.le _))]
  have hupper : (roadPoissonLaw β).real
      {π | fastestSpeedIn π (L ×ˢ Set.univ) < ENNReal.ofReal v₀.1} ≤
      Real.exp (-(m * (v₀.1) ^ (-(β - 1)))) := by
    rw [← hvoid v₀]; refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun π hπ ↦ ?_)
    exact (show L ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici v₀) = A v₀ by ext r; simp [A]) ▸
      measure_eq_zero_of_fastestSpeedIn_lt hπ
  have hlower_seq (n : ℕ) : ∃ q : ℚ, 0 < q ∧ (q : ℝ) < v₀.1 ∧
      max (v₀.1 / 2) (v₀.1 - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧
      Real.exp (-(m * (q : ℝ) ^ (-(β - 1)))) ≤
        (roadPoissonLaw β).real {π | fastestSpeedIn π (L ×ˢ Set.univ) < ENNReal.ofReal v₀.1} := by
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (max_lt (half_lt_self v₀.2) (sub_lt_self v₀.1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
    have hq_pos : 0 < q :=
      Rat.cast_pos.mp (lt_trans (half_pos v₀.2) (lt_of_le_of_lt (le_max_left _ _) hq_lo))
    let w : SpeedPos := ⟨(q : ℝ), Rat.cast_pos.mpr hq_pos⟩
    refine ⟨q, hq_pos, hq_hi, hq_lo, ?_⟩; rw [← hvoid w]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun π hπ ↦ ?_)
    exact lt_of_le_of_lt (fastestSpeedIn_le_of_measure_eq_zero
      ((show L ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici w) = A w by ext r; simp [A]).symm ▸ hπ))
      ((ENNReal.ofReal_lt_ofReal_iff v₀.2).mpr hq_hi)
  choose q hq_pos hq_hi hq_lo hq_le using hlower_seq
  have hsub0 : Tendsto (fun n : ℕ ↦ v₀.1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 v₀.1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := v₀.1)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_q : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 v₀.1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hsub0 tendsto_const_nhds
      (fun n ↦ le_trans (le_max_right _ _) (hq_lo n).le) (fun n ↦ (hq_hi n).le)
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-(m * t ^ (-(β - 1))))) v₀.1 :=
    Real.continuous_exp.continuousAt.comp (ContinuousAt.neg (continuousAt_const.mul
      (ContinuousAt.rpow_const continuousAt_id (Or.inl v₀.2.ne'))))
  exact le_antisymm hupper (le_of_tendsto' (hcont.tendsto.comp htend_q) hq_le)

theorem ae_fastestSpeedIn_pos_and_lt_top {β m : ℝ} (hβ : 1 < β) (hm : 0 < m)
    {L : Set Line3} (hL : MeasurableSet L) (hμL : lineMeasure L = ENNReal.ofReal m) :
    ∀ᵐ π ∂roadPoissonLaw β,
      0 < fastestSpeedIn π (L ×ˢ Set.univ) ∧ fastestSpeedIn π (L ×ˢ Set.univ) < ⊤ := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hpos : ∀ᵐ π ∂roadPoissonLaw β, 0 < fastestSpeedIn π (L ×ˢ Set.univ) := by
    rw [ae_iff]; push Not
    let B : ℕ → Set (Measure Road3) := fun n ↦
      {π | fastestSpeedIn π (L ×ˢ Set.univ) < ENNReal.ofReal (1 / ((n : ℝ) + 1))}
    have htend : Tendsto (fun n : ℕ ↦ roadPoissonLaw β (B n)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ Real.exp (-(m * ((n : ℝ) + 1) ^ (β - 1)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hm
          ((tendsto_rpow_atTop hβ1).comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))))
      refine Tendsto.congr (fun n ↦ ?_)
        (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
      have h1 := roadPoissonLaw_real_fastestSpeedIn_lt hβ hm hL hμL
        ⟨1 / ((n : ℝ) + 1), div_pos zero_lt_one hn1⟩
      have hpow : (1 / ((n : ℝ) + 1)) ^ (-(β - 1)) = ((n : ℝ) + 1) ^ (β - 1) := by
        rw [one_div, Real.inv_rpow hn1.le, Real.rpow_neg hn1.le, inv_inv]
      dsimp only [Function.comp_apply, Measure.real] at h1 ⊢
      rw [← hpow, ← h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine measure_mono_null (fun π (hπ : fastestSpeedIn π (L ×ˢ Set.univ) ≤ 0) ↦
      Set.mem_iInter.mpr fun n ↦ ?_)
      (nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Eventually.of_forall fun k ↦ measure_mono (Set.iInter_subset B k))))
    dsimp only [B]; rw [Set.mem_ofPred_eq, nonpos_iff_eq_zero.mp hπ]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : ∀ᵐ π ∂roadPoissonLaw β, fastestSpeedIn π (L ×ˢ Set.univ) < ⊤ := by
    rw [ae_iff]; push Not
    let C : ℕ → Set (Measure Road3) := fun n ↦
      {π | ENNReal.ofReal ((n : ℝ) + 1) ≤ fastestSpeedIn π (L ×ˢ Set.univ)}
    have htend : Tendsto (fun n : ℕ ↦ roadPoissonLaw β (C n)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(m * ((n : ℝ) + 1) ^ (-(β - 1)))))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (Real.continuous_exp.continuousAt.tendsto.comp
            (Tendsto.neg ((tendsto_const_nhds (x := m)).mul ((tendsto_rpow_neg_atTop hβ1).comp
              (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)))))
      refine Tendsto.congr (fun n ↦ ?_)
        (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
      let v : SpeedPos := ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one⟩
      have hreal : (roadPoissonLaw β).real (C n) =
          1 - Real.exp (-(m * ((n : ℝ) + 1) ^ (-(β - 1)))) := by
        rw [show C n = {π | fastestSpeedIn π (L ×ˢ Set.univ) < ENNReal.ofReal v.1}ᶜ by
            ext π; simp [C, v], Measure.real,
          measure_compl (measurableSet_lt (measurable_fastestSpeedIn (hL.prod MeasurableSet.univ))
            measurable_const) (measure_ne_top _ _),
          ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
          measure_univ, ENNReal.toReal_one,
          ← Measure.real, roadPoissonLaw_real_fastestSpeedIn_lt hβ hm hL hμL v]
      simp only [Function.comp_apply, ← hreal, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine measure_mono_null (fun π (hπ : ⊤ ≤ fastestSpeedIn π (L ×ˢ Set.univ)) ↦
      Set.mem_iInter.mpr fun _ ↦ le_top.trans hπ)
      (nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Eventually.of_forall fun k ↦ measure_mono (Set.iInter_subset C k))))
  exact hpos.and hlt

/-- The fastest speed $V_{x,y}(\pi)$ of a road in $\pi$ passing through both $x$ and $y$. -/
noncomputable def fastestSpeedBetween (π : Measure Road3) (x y : Tree3) : ℝ≥0∞ :=
  fastestSpeedIn π (linePassesBoth x y ×ˢ Set.univ)

theorem fastestSpeedBetween_def (π : Measure Road3) (x y : Tree3) :
    fastestSpeedBetween π x y = fastestSpeedIn π (linePassesBoth x y ×ˢ Set.univ) := rfl

/-- Real-valued fastest speed $V_{x,y}(\pi)$ between $x$ and $y$. -/
noncomputable def fastestSpeedBetweenReal (π : Measure Road3) (x y : Tree3) : ℝ :=
  (fastestSpeedBetween π x y).toReal

theorem measurable_fastestSpeedBetween (x y : Tree3) :
    Measurable (fun π : Measure Road3 ↦ fastestSpeedBetween π x y) := by
  dsimp only [fastestSpeedBetween]
  by_cases hxy : x = y
  · subst hxy; rw [show linePassesBoth x x = linePasses x from Set.inter_self _]
    exact measurable_fastestSpeedIn ((measurableSet_linePasses x).prod MeasurableSet.univ)
  · exact measurable_fastestSpeedIn
      (((isClopen_linePassesBoth hxy).isOpen.measurableSet).prod MeasurableSet.univ)

theorem fastestSpeedBetween_comm (π : Measure Road3) (x y : Tree3) :
    fastestSpeedBetween π x y = fastestSpeedBetween π y x := by
  simp only [fastestSpeedBetween, linePassesBoth_comm]

/-- Tail distribution of $V_{x,y}$ (`\label{sec:roads}`): for $\beta > 1$, $x \neq y$, and
$v_0 \in \mathbb{R}_+^*$, $\mathbb{P}(V_{x,y} < v_0) = \exp(-2^{-d(x, y)} v_0^{-(\beta - 1)})$. -/
theorem roadPoissonLaw_real_fastestSpeedBetween_lt {β : ℝ} (hβ : 1 < β) {x y : Tree3}
    (hxy : x ≠ y) (v₀ : SpeedPos) :
    (roadPoissonLaw β).real {π | fastestSpeedBetween π x y < ENNReal.ofReal v₀.1} =
      Real.exp (-((2 : ℝ) ^ (-(tree3.dist x y : ℝ)) * (v₀.1) ^ (-(β - 1)))) :=
  roadPoissonLaw_real_fastestSpeedIn_lt hβ (Real.rpow_pos_of_pos (by norm_num) _)
    (isClopen_linePassesBoth hxy).isOpen.measurableSet (lineMeasure_linePassesBoth hxy) v₀

/-- For $\beta > 1$ and $x \neq y$, the fastest speed $V_{x,y}$ satisfies $0 < V_{x,y} < \infty$
almost surely. -/
theorem ae_fastestSpeedBetween_pos_and_lt_top {β : ℝ} (hβ : 1 < β) {x y : Tree3} (hxy : x ≠ y) :
    ∀ᵐ π ∂roadPoissonLaw β, 0 < fastestSpeedBetween π x y ∧ fastestSpeedBetween π x y < ⊤ :=
  ae_fastestSpeedIn_pos_and_lt_top hβ (Real.rpow_pos_of_pos (by norm_num) _)
    (isClopen_linePassesBoth hxy).isOpen.measurableSet (lineMeasure_linePassesBoth hxy)

/-- For $\beta > 1$ and every edge $x \sim y$, $0 < V_{\{x,y\}} < \infty$ almost surely. -/
theorem ae_fastestSpeedBetween_adj_pos_and_lt_top {β : ℝ} (hβ : 1 < β) {x y : Tree3}
    (hadj : tree3.Adj x y) :
    ∀ᵐ π ∂roadPoissonLaw β, 0 < fastestSpeedBetween π x y ∧ fastestSpeedBetween π x y < ⊤ :=
  ae_fastestSpeedBetween_pos_and_lt_top hβ hadj.ne

/-- Extended driving time along a walk in `tree3`, summing $V_e^{-1}$ over walk edges. -/
noncomputable def walkEdrivingDist (π : Measure Road3) :
    ∀ {u v : Tree3}, tree3.Walk u v → ℝ≥0∞
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ w _ _ p => (fastestSpeedBetween π u w)⁻¹ + walkEdrivingDist π p

@[simp] theorem walkEdrivingDist_nil (π : Measure Road3) (u : Tree3) :
    walkEdrivingDist π (Walk.nil : tree3.Walk u u) = 0 := rfl

@[simp] theorem walkEdrivingDist_cons (π : Measure Road3) {u w v : Tree3}
    (h : tree3.Adj u w) (p : tree3.Walk w v) :
    walkEdrivingDist π (Walk.cons h p) =
      (fastestSpeedBetween π u w)⁻¹ + walkEdrivingDist π p := rfl

private lemma walkEdrivingDist_append (π : Measure Road3) {u v w : Tree3}
    (p : tree3.Walk u v) (q : tree3.Walk v w) :
    walkEdrivingDist π (p.append q) = walkEdrivingDist π p + walkEdrivingDist π q := by
  induction p with
  | nil => rw [Walk.nil_append]; simp [walkEdrivingDist]
  | cons _ p ih => rw [Walk.cons_append, walkEdrivingDist, walkEdrivingDist, ih, add_assoc]

private lemma walkEdrivingDist_reverse (π : Measure Road3) {u v : Tree3} (p : tree3.Walk u v) :
    walkEdrivingDist π p.reverse = walkEdrivingDist π p := by
  induction p with
  | nil => rw [Walk.reverse_nil]
  | @cons a b _ _ p ih =>
    simp only [Walk.reverse_cons, walkEdrivingDist_append, ih, walkEdrivingDist,
      zero_add, fastestSpeedBetween_comm π b a, add_comm]

private lemma walkEdrivingDist_bypass_le (π : Measure Road3) {u v : Tree3} (p : tree3.Walk u v) :
    walkEdrivingDist π p.bypass ≤ walkEdrivingDist π p := by
  classical
  induction p with
  | nil => rfl
  | @cons a b _ _ p ih =>
    dsimp only [Walk.bypass]; split_ifs with hmem
    · exact (walkEdrivingDist_dropUntil_le π p.bypass hmem).trans (ih.trans le_add_self)
    · exact add_le_add_right ih _
where
  walkEdrivingDist_dropUntil_le (π : Measure Road3) {u v : Tree3} (p : tree3.Walk u v)
      {w : Tree3} (hw : w ∈ p.support) :
      walkEdrivingDist π (p.dropUntil w hw) ≤ walkEdrivingDist π p := by
    classical
    induction p with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; rfl
    | @cons a b _ _ p ih =>
      dsimp only [Walk.dropUntil]; split_ifs with hwa
      · subst hwa; exact le_rfl
      · exact (ih ((List.mem_cons.mp hw).resolve_left (Ne.symm hwa))).trans le_add_self

/-- Extended driving distance $\sum_{e \in \llbracket x, y \rrbracket} V_e^{-1} \in [0, \infty]$
between $x, y \in \mathbb{T}$. -/
noncomputable def edrivingDist (π : Measure Road3) (x y : Tree3) : ℝ≥0∞ :=
  walkEdrivingDist π (isTree_tree3.uniquePath x y)

theorem edrivingDist_def (π : Measure Road3) (x y : Tree3) :
    edrivingDist π x y = walkEdrivingDist π (isTree_tree3.uniquePath x y) := rfl

/-- Real driving distance $T(x, y) = \tau(\pi; x, y) \in [0, \infty)$ (`\eqref{eq:tau}`). -/
noncomputable def drivingDist (π : Measure Road3) (x y : Tree3) : ℝ :=
  (edrivingDist π x y).toReal

@[simp] theorem edrivingDist_self (π : Measure Road3) (x : Tree3) : edrivingDist π x x = 0 := by
  rw [edrivingDist, isTree_tree3.uniquePath_self]; rfl

@[simp] theorem drivingDist_self (π : Measure Road3) (x : Tree3) : drivingDist π x x = 0 := by
  simp [drivingDist]

theorem edrivingDist_comm (π : Measure Road3) (x y : Tree3) :
    edrivingDist π x y = edrivingDist π y x := by
  rw [edrivingDist, edrivingDist, ← isTree_tree3.uniquePath_reverse x y, walkEdrivingDist_reverse]

theorem drivingDist_comm (π : Measure Road3) (x y : Tree3) :
    drivingDist π x y = drivingDist π y x := by simp only [drivingDist, edrivingDist_comm]

theorem edrivingDist_triangle (π : Measure Road3) (x y z : Tree3) :
    edrivingDist π x z ≤ edrivingDist π x y + edrivingDist π y z := by
  let p := (isTree_tree3.uniquePath x y).append (isTree_tree3.uniquePath y z)
  calc edrivingDist π x z = walkEdrivingDist π p.bypass := by
        rw [edrivingDist, isTree_tree3.uniquePath_eq_of_isPath p.bypass_isPath]
    _ ≤ walkEdrivingDist π p := walkEdrivingDist_bypass_le π p
    _ = edrivingDist π x y + edrivingDist π y z := walkEdrivingDist_append π _ _

theorem edrivingDist_add_of_mem_uniquePath (π : Measure Road3) {x y z : Tree3}
    (hz : z ∈ (isTree_tree3.uniquePath x y).support) :
    edrivingDist π x y = edrivingDist π x z + edrivingDist π z y := by
  rw [edrivingDist, ← isTree_tree3.uniquePath_append_of_mem_support hz, walkEdrivingDist_append,
    edrivingDist, edrivingDist]

theorem measurable_edrivingDist (x y : Tree3) :
    Measurable (fun π : Measure Road3 ↦ edrivingDist π x y) := by
  have hwalk : ∀ {u v : Tree3} (p : tree3.Walk u v),
      Measurable (fun π : Measure Road3 ↦ walkEdrivingDist π p) := fun p ↦ by
    induction p with
    | nil => exact measurable_const
    | @cons a b _ _ _ ih => exact ((measurable_fastestSpeedBetween a b).inv).add ih
  exact hwalk (isTree_tree3.uniquePath x y)

theorem measurable_drivingDist (x y : Tree3) :
    Measurable (fun π : Measure Road3 ↦ drivingDist π x y) :=
  ENNReal.measurable_toReal.comp (measurable_edrivingDist x y)

/-- Joint measurability of $\tau : \mathbb{M} \times (\mathbb{T} \times \mathbb{T}) \to
\mathbb{R}_+$ (`\eqref{eq:tau}`). -/
theorem measurable_drivingDist_prod :
    Measurable (fun q : Measure Road3 × (Tree3 × Tree3) ↦ drivingDist q.1 q.2.1 q.2.2) := by
  have _ := countableTree3; intro B hB
  rw [show (fun q : Measure Road3 × (Tree3 × Tree3) ↦ drivingDist q.1 q.2.1 q.2.2) ⁻¹' B =
      ⋃ p : Tree3 × Tree3, ((fun π : Measure Road3 ↦ drivingDist π p.1 p.2) ⁻¹' B) ×ˢ {p} by
    ext ⟨π, p⟩; simp]
  exact MeasurableSet.iUnion fun p ↦ ((measurable_drivingDist p.1 p.2) hB).prod
    (measurableSet_singleton p)

private lemma fastestSpeedBetween_map_scaleRoadSpeed_le (π : Measure Road3) (c : SpeedPos)
    (x y : Tree3) :
    fastestSpeedBetween (π.map (scaleRoadSpeed c)) x y ≤
      ENNReal.ofReal c.1 * fastestSpeedBetween π x y := by
  have hmeas_L : MeasurableSet (linePassesBoth x y) := by
    by_cases hxy : x = y
    · subst hxy; rw [show linePassesBoth x x = linePasses x from Set.inter_self _]
      exact measurableSet_linePasses x
    · exact (isClopen_linePassesBoth hxy).isOpen.measurableSet
  refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
  let A1 : Set Road3 := linePassesBoth x y ×ˢ Set.univ ∩
    (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
  let A2 : Set Road3 := linePassesBoth x y ×ˢ Set.univ ∩
    (Set.univ ×ˢ Set.Ici (⟨(q : ℝ) / c.1, div_pos (Rat.cast_pos.mpr hq) c.2⟩ : SpeedPos))
  have hm1 : MeasurableSet A1 := (hmeas_L.prod MeasurableSet.univ).inter
    (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
  have hpre : (scaleRoadSpeed c) ⁻¹' A1 = A2 := by
    ext r; simp only [A1, A2, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, and_true, scaleRoadSpeed, scaleSpeed, Set.mem_Ici]
    exact and_congr_right fun _ ↦ (div_le_iff₀' c.2).symm
  change 0 < (π.map (scaleRoadSpeed c)) A1 at hpos
  rw [Measure.map_apply (measurable_scaleRoadSpeed c) hm1, hpre] at hpos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_rat_btwn (max_lt
    (div_pos (Rat.cast_pos.mpr hq) c.2) (sub_lt_self _ (div_pos (NNReal.coe_pos.mpr hε) c.2)))
  have hq'_pos : 0 < q' := Rat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hq'_lo)
  have hle_q' : ENNReal.ofReal (q' : ℝ) ≤ fastestSpeedBetween π x y :=
    le_iSup₂_of_le q' hq'_pos (le_iSup (fun _ ↦ ENNReal.ofReal (q' : ℝ)) (lt_of_lt_of_le hpos
      (measure_mono (Set.inter_subset_inter_right _
        (Set.prod_mono_right fun _ hv ↦ le_trans hq'_hi.le hv)))))
  have h3 := (div_le_iff₀' c.2).mp (show ((q : ℝ) - (ε : ℝ)) / c.1 ≤ (q' : ℝ) by
    rw [sub_div]; exact le_trans (le_max_right _ _) hq'_lo.le)
  have hmul : ENNReal.ofReal (q : ℝ) ≤ ENNReal.ofReal c.1 * ENNReal.ofReal (q' : ℝ) + ε := by
    rw [← ENNReal.ofReal_mul c.2.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (mul_nonneg c.2.le (Rat.cast_nonneg.mpr hq'_pos.le))
        (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hmul.trans (add_le_add_left (mul_le_mul_right hle_q' _) _)

/-- Scaling speeds by $c > 0$ multiplies `fastestSpeedBetween` by $c$. -/
theorem fastestSpeedBetween_map_scaleRoadSpeed (π : Measure Road3) (c : SpeedPos) (x y : Tree3) :
    fastestSpeedBetween (π.map (scaleRoadSpeed c)) x y =
      ENNReal.ofReal c.1 * fastestSpeedBetween π x y := by
  refine le_antisymm (fastestSpeedBetween_map_scaleRoadSpeed_le π c x y) ?_
  let cinv : SpeedPos := ⟨c.1⁻¹, inv_pos.mpr c.2⟩
  have hcomp : (π.map (scaleRoadSpeed c)).map (scaleRoadSpeed cinv) = π := by
    rw [Measure.map_map (measurable_scaleRoadSpeed cinv) (measurable_scaleRoadSpeed c),
      show scaleRoadSpeed cinv ∘ scaleRoadSpeed c = id by
        ext ⟨ℓ, v⟩; · rfl
        · exact inv_mul_cancel_left₀ c.2.ne' v.1, Measure.map_id]
  have hrev := fastestSpeedBetween_map_scaleRoadSpeed_le (π.map (scaleRoadSpeed c)) cinv x y
  rw [hcomp] at hrev
  calc ENNReal.ofReal c.1 * fastestSpeedBetween π x y ≤
        ENNReal.ofReal c.1 *
          (ENNReal.ofReal cinv.1 * fastestSpeedBetween (π.map (scaleRoadSpeed c)) x y) :=
      mul_le_mul_right hrev _
    _ = fastestSpeedBetween (π.map (scaleRoadSpeed c)) x y := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul c.2.le, mul_inv_cancel₀ c.2.ne',
        ENNReal.ofReal_one, one_mul]

/-- Scaling speeds by $c > 0$ multiplies `drivingDist` by $c^{-1}$. -/
theorem drivingDist_map_scaleRoadSpeed (π : Measure Road3) (c : SpeedPos) (x y : Tree3) :
    drivingDist (π.map (scaleRoadSpeed c)) x y = c.1⁻¹ * drivingDist π x y := by
  have hwalk : ∀ {u v : Tree3} (p : tree3.Walk u v),
      walkEdrivingDist (π.map (scaleRoadSpeed c)) p =
        (ENNReal.ofReal c.1)⁻¹ * walkEdrivingDist π p := fun p ↦ by
    induction p with
    | nil => simp [walkEdrivingDist]
    | @cons a b _ _ _ ih =>
      simp only [walkEdrivingDist, fastestSpeedBetween_map_scaleRoadSpeed, ih,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr c.2).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_add]
  rw [drivingDist, edrivingDist, hwalk, ← edrivingDist, ENNReal.toReal_mul,
    ← ENNReal.ofReal_inv_of_pos c.2, ENNReal.toReal_ofReal (inv_nonneg.mpr c.2.le), drivingDist]

/-- Automorphism equivariance of `fastestSpeedBetween`. -/
theorem fastestSpeedBetween_map_autRoad (π : Measure Road3) (φ : tree3 ≃g tree3) (x y : Tree3) :
    fastestSpeedBetween (π.map (autRoad φ)) (φ x) (φ y) = fastestSpeedBetween π x y := by
  let B (u v : Tree3) (q : ℚ) (hq : 0 < q) : Set Road3 :=
    linePassesBoth u v ×ˢ Set.univ ∩
      (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
  have hpre (q : ℚ) (hq : 0 < q) : (autRoad φ) ⁻¹' B (φ x) (φ y) q hq = B x y q hq := by
    ext r; simp only [B, autRoad, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, and_true]
    refine and_congr_left fun _ ↦ ?_
    change (φ x ∈ lineVerts (autLine φ r.1) ∧ φ y ∈ lineVerts (autLine φ r.1)) ↔
      (x ∈ lineVerts r.1 ∧ y ∈ lineVerts r.1)
    rw [autLine_lineVerts, φ.injective.mem_set_image, φ.injective.mem_set_image]
  have hmeas (u v : Tree3) (q : ℚ) (hq : 0 < q) : MeasurableSet (B u v q hq) := by
    refine MeasurableSet.inter ?_ (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
    by_cases huv : u = v
    · subst huv; rw [show linePassesBoth u u = linePasses u from Set.inter_self _]
      exact (measurableSet_linePasses u).prod MeasurableSet.univ
    · exact (isClopen_linePassesBoth huv).isOpen.measurableSet.prod MeasurableSet.univ
  simp only [fastestSpeedBetween, fastestSpeedIn]
  refine iSup_congr fun q ↦ iSup_congr fun hq ↦ ?_
  change ⨆ (_ : 0 < (π.map (autRoad φ)) (B (φ x) (φ y) q hq)), ENNReal.ofReal (q : ℝ) =
    ⨆ (_ : 0 < π (B x y q hq)), ENNReal.ofReal (q : ℝ)
  rw [Measure.map_apply (measurable_autRoad φ) (hmeas (φ x) (φ y) q hq), hpre q hq]

/-- Automorphism equivariance of `edrivingDist`. -/
theorem edrivingDist_map_autRoad (π : Measure Road3) (φ : tree3 ≃g tree3) (x y : Tree3) :
    edrivingDist (π.map (autRoad φ)) (φ x) (φ y) = edrivingDist π x y := by
  have hwalk : ∀ {u v : Tree3} (p : tree3.Walk u v),
      walkEdrivingDist (π.map (autRoad φ)) (p.map φ.toEmbedding.toRelHom) =
        walkEdrivingDist π p := fun p ↦ by
    induction p with
    | nil => rw [Walk.map_nil]; rfl
    | @cons a b _ _ p ih =>
      rw [Walk.map_cons]
      change (fastestSpeedBetween (π.map (autRoad φ)) (φ a) (φ b))⁻¹ +
        walkEdrivingDist (π.map (autRoad φ)) (p.map φ.toEmbedding.toRelHom) =
        (fastestSpeedBetween π a b)⁻¹ + walkEdrivingDist π p
      rw [fastestSpeedBetween_map_autRoad, ih]
  rw [edrivingDist, edrivingDist, ← isTree_tree3.uniquePath_eq_of_isPath (u := φ x) (v := φ y)
    (p := (isTree_tree3.uniquePath x y).map φ.toEmbedding.toRelHom)
    ((isTree_tree3.uniquePath_isPath x y).map φ.toEmbedding.injective)]
  exact hwalk (isTree_tree3.uniquePath x y)

/-- Automorphism equivariance of `drivingDist`. -/
theorem drivingDist_map_autRoad (π : Measure Road3) (φ : tree3 ≃g tree3) (x y : Tree3) :
    drivingDist (π.map (autRoad φ)) (φ x) (φ y) = drivingDist π x y := by
  simp only [drivingDist, edrivingDist_map_autRoad]

/-- For $\beta > 1$, almost surely $T(x, y) < \infty$ for all $x, y \in \mathbb{T}$. -/
theorem ae_edrivingDist_lt_top {β : ℝ} (hβ : 1 < β) :
    ∀ᵐ π ∂roadPoissonLaw β, ∀ x y : Tree3, edrivingDist π x y < ⊤ := by
  classical
  have _ := countableTree3
  have hedge : ∀ᵐ π ∂roadPoissonLaw β, ∀ u v : Tree3,
      tree3.Adj u v → 0 < fastestSpeedBetween π u v ∧ fastestSpeedBetween π u v < ⊤ :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_iff.mpr (by
      rw [show {a : Measure Road3 | ¬(tree3.Adj u v →
          0 < fastestSpeedBetween a u v ∧ fastestSpeedBetween a u v < ⊤)} =
          if tree3.Adj u v then
            {a | ¬(0 < fastestSpeedBetween a u v ∧ fastestSpeedBetween a u v < ⊤)} else ∅ by
        ext π; by_cases hadj : tree3.Adj u v <;> simp]
      split_ifs with hadj
      · exact ae_iff.mp (ae_fastestSpeedBetween_adj_pos_and_lt_top hβ hadj)
      · exact measure_empty)
  filter_upwards [hedge] with π hπ x y
  have hwalk : ∀ {u v : Tree3} (p : tree3.Walk u v), walkEdrivingDist π p < ⊤ := fun p ↦ by
    induction p with
    | nil => simp [walkEdrivingDist]
    | @cons a b _ hadj _ ih =>
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.inv_lt_top.mpr (hπ a b hadj).1, ih⟩
  exact hwalk (isTree_tree3.uniquePath x y)

/-- The fastest speed $V_x(\pi)$ of a road in $\pi$ passing through $x$. -/
noncomputable def fastestSpeedAt (π : Measure Road3) (x : Tree3) : ℝ≥0∞ :=
  fastestSpeedIn π (linePasses x ×ˢ Set.univ)

theorem fastestSpeedAt_def (π : Measure Road3) (x : Tree3) :
    fastestSpeedAt π x = fastestSpeedIn π (linePasses x ×ˢ Set.univ) := rfl

theorem fastestSpeedBetween_le_fastestSpeedAt (π : Measure Road3) (x y : Tree3) :
    fastestSpeedBetween π x y ≤ fastestSpeedAt π x :=
  fastestSpeedIn_mono (Set.prod_mono_left Set.inter_subset_left) π

theorem measurable_fastestSpeedAt (x : Tree3) :
    Measurable (fun π : Measure Road3 ↦ fastestSpeedAt π x) :=
  measurable_fastestSpeedIn ((measurableSet_linePasses x).prod MeasurableSet.univ)

/-- Tail distribution of $V_x$: for $\beta > 1$, $x \in \mathbb{T}$, and $v_0 \in \mathbb{R}_+^*$,
$\mathbb{P}(V_x < v_0) = \exp(-\frac{3}{4} v_0^{-(\beta - 1)})$. -/
theorem roadPoissonLaw_real_fastestSpeedAt_lt {β : ℝ} (hβ : 1 < β) (x : Tree3) (v₀ : SpeedPos) :
    (roadPoissonLaw β).real {π | fastestSpeedAt π x < ENNReal.ofReal v₀.1} =
      Real.exp (-((3 / 4 : ℝ) * (v₀.1) ^ (-(β - 1)))) :=
  roadPoissonLaw_real_fastestSpeedIn_lt hβ (by norm_num)
    (measurableSet_linePasses x) (lineMeasure_linePasses x) v₀

theorem ae_fastestSpeedAt_pos_and_lt_top {β : ℝ} (hβ : 1 < β) (x : Tree3) :
    ∀ᵐ π ∂roadPoissonLaw β, 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤ :=
  ae_fastestSpeedIn_pos_and_lt_top hβ (by norm_num)
    (measurableSet_linePasses x) (lineMeasure_linePasses x)

end FastestSpeedsAndMetric

end Papers.arxiv_2310_09286
