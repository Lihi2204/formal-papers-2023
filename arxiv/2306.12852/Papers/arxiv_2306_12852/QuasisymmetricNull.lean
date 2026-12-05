module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio A. DiMarco, "Zygmund graphs are
   thin for doubling measures", arXiv:2306.12852 (v1), https://arxiv.org/abs/2306.12852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.Analysis.Quasiconformal.Quasisymmetric
public import PaperLib.MeasureTheory.Covering.ThinSet
public import PaperLib.Topology.MetricSpace.UniformPerfect
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2306_12852.OffsetBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quasisymmetric Nullity of Thin Sets and Zygmund Graphs

This module formalizes Remark 2.10 (and the introductory discussion of quasisymmetric nullity)
of Claudio A. DiMarco, *Zygmund graphs are thin for doubling measures* (`arXiv:2306.12852v1`,
`main.tex`, lines 84 and 256–259), completely under standard Lean
axioms:

1. **Uniform perfectness and unboundedness under quasisymmetric maps**: proves that every
   positive-dimensional Euclidean space $\mathbb{R}^{d+1}$ is uniformly perfect for every
   $\kappa > 1$ (`Papers.«arxiv-2306.12852».isUniformlyPerfect_euclideanSpace`) and that any
   metric space receiving a quasisymmetric map from $\mathbb{R}^{d+1}$ has infinite extended
   diameter (`Papers.«arxiv-2306.12852».ediam_univ_eq_top_of_isQuasisymmetric`).
2. **Pullback of doubling measures and Ahlfors regularity**: proves that an Ahlfors $q$-regular
   measure on an unbounded metric space is a globally doubling metric measure
   (`Papers.«arxiv-2306.12852».isDoublingMetricMeasure_of_isAhlforsRegular_of_ediam_eq_top`) and
   that pulling back any doubling metric measure along a surjective quasisymmetric map
   $g : \mathbb{R}^{d+1} \to Y$ yields a doubling metric measure on $\mathbb{R}^{d+1}$
   (`Papers.«arxiv-2306.12852».isDoublingMetricMeasure_pullback_of_isQuasisymmetric`).
3. **Quasisymmetric nullity of thin sets and Zygmund graphs**: deduces that every thin subset
   $E \subseteq \mathbb{R}^{d+1}$ is quasisymmetrically null with respect to every Ahlfors
   $q$-regular outer-regular measure $\nu$ and $q$-dimensional Hausdorff measure $\mathcal{H}^q$
   (`measure_image_eq_zero_of_isThinForDoublingMeasures_of_isQuasisymmetric`,
   `hausdorffMeasure_image_eq_zero_of_isThinForDoublingMeasures_of_isAhlforsRegular`), and
   specializes this to graphs of homogeneous and bounded Zygmund functions
   (`hausdorffMeasure_image_euclideanGraph_eq_zero_of_isHomZygmund`,
   `hausdorffMeasure_image_euclideanGraph_eq_zero`).
4. **Euclidean Ahlfors regularity and non-vacuity benchmark**: verifies Ahlfors $n$-regularity of
   Lebesgue volume on $\mathbb{R}^n$
   (`Papers.«arxiv-2306.12852».isAhlforsRegular_euclidean_volume`) and establishes a concrete
   non-Lipschitz Zygmund benchmark via Hardy's lacunary Weierstrass sine series
   (`Papers.«arxiv-2306.12852».quasisymmetricNull_euclideanWeierstrassSinFour_benchmark`).

## Main declarations

* `Papers.«arxiv-2306.12852».isUniformlyPerfect_euclideanSpace`
* `Papers.«arxiv-2306.12852».ediam_univ_eq_top_of_isQuasisymmetric`
* `Papers.«arxiv-2306.12852».isDoublingMetricMeasure_of_isAhlforsRegular_of_ediam_eq_top`
* `Papers.«arxiv-2306.12852».isDoublingMetricMeasure_pullback_of_isQuasisymmetric`
* `Papers.«arxiv-2306.12852».measure_image_eq_zero_of_isThinForDoublingMeasures_of_isQuasisymmetric`
* `hausdorffMeasure_image_eq_zero_of_isThinForDoublingMeasures_of_isAhlforsRegular`
* `Papers.«arxiv-2306.12852».hausdorffMeasure_image_euclideanGraph_eq_zero_of_isHomZygmund`
* `Papers.«arxiv-2306.12852».hausdorffMeasure_image_euclideanGraph_eq_zero`
* `Papers.«arxiv-2306.12852».isAhlforsRegular_euclidean_volume`
* `Papers.«arxiv-2306.12852».quasisymmetricNull_euclideanWeierstrassSinFour_benchmark`

## Source correspondence

* `main.tex` (`arXiv:2306.12852v1`):
  * Section 1 (line 84): thinness implies quasisymmetric nullity into Ahlfors $q$-regular spaces.
  * Section 2, Remark 2.10 (lines 256–259): uniform perfectness of $\mathbb{R}^{d+1}$ and
    quasisymmetric nullity of graphs of Zygmund functions.
-/

public section

namespace Papers.arxiv_2306_12852

open Filter Set TauCeti MeasureTheory Metric
open scoped ENNReal NNReal Topology

/-! ### 1. Uniform Perfectness and Unboundedness Under Quasisymmetric Maps -/

/-- Every positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin (d + 1))` is uniformly
perfect for every scale parameter `κ > 1`. -/
theorem isUniformlyPerfect_euclideanSpace (d : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    Metric.IsUniformlyPerfect κ (EuclideanSpace ℝ (Fin (d + 1))) :=
  Metric.isUniformlyPerfect_of_connectedSpace hκ

/-- Any metric space `Y` receiving a quasisymmetric map from `EuclideanSpace ℝ (Fin (d + 1))` has
infinite extended diameter. -/
theorem ediam_univ_eq_top_of_isQuasisymmetric {d : ℕ} {Y : Type*} [MetricSpace Y]
    {g : EuclideanSpace ℝ (Fin (d + 1)) → Y} (hg : Metric.IsQuasisymmetric g) :
    Metric.ediam (Set.univ : Set Y) = ⊤ := by
  obtain ⟨η, hη, hemb, hqs⟩ := Metric.isQuasisymmetric_iff.mp hg
  obtain ⟨hη_cont, _, hη0, _⟩ := Metric.isDistortionFun_iff.mp hη
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hdist_pos : 0 < dist (g 0) (g e₀) := dist_pos.mpr (hemb.injective.ne (Ne.symm he₀_ne))
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let M' : ℝ := (M : ℝ) + 1
  have hM'_pos : 0 < M' := by dsimp [M']; positivity
  have hmem : {t : ℝ | η t < dist (g 0) (g e₀) / M'} ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    (hη_cont 0 Set.self_mem_Ici) (by rw [hη0]; exact Iio_mem_nhds (div_pos hdist_pos hM'_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : η t < dist (g 0) (g e₀) / M' := hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    dsimp [t]; linarith, ht_pos.le⟩
  let b : EuclideanSpace ℝ (Fin (d + 1)) := t⁻¹ • e₀
  have hdist_0b : dist (0 : EuclideanSpace ℝ (Fin (d + 1))) b = t⁻¹ := by
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), he₀_norm,
      mul_one]
  have h0b : (0 : EuclideanSpace ℝ (Fin (d + 1))) ≠ b := by
    intro h0
    rw [← h0, dist_self] at hdist_0b
    exact (inv_pos.mpr ht_pos).ne hdist_0b
  have hbound : dist (g 0) (g e₀) ≤ η t * dist (g 0) (g b) :=
    hqs 0 e₀ b t ht_pos h0b
      (by rw [dist_zero_left, he₀_norm, hdist_0b, mul_inv_cancel₀ ht_pos.ne'])
  have hM'_lt_dist : M' < dist (g 0) (g b) :=
    lt_of_mul_lt_mul_left (by linarith [(lt_div_iff₀' hM'_pos).mp ht_lt]) (hη.pos ht_pos).le
  calc
    (M : ℝ≥0∞) ≤ ENNReal.ofReal (dist (g 0) (g b)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by dsimp [M'] at hM'_lt_dist; linarith)
    _ = edist (g 0) (g b) := (edist_dist (g 0) (g b)).symm
    _ ≤ Metric.ediam (Set.univ : Set Y) :=
      Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)

/-! ### 2. Ahlfors Regularity and Quasisymmetric Pullback of Doubling Measures -/

/-- Every Ahlfors `q`-regular measure on an unbounded pseudometric measurable space is a globally
doubling metric measure. -/
theorem isDoublingMetricMeasure_of_isAhlforsRegular_of_ediam_eq_top {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] {q : ℝ} {ν : MeasureTheory.Measure Y}
    [MeasureTheory.IsAhlforsRegular q ν] (hdiam : Metric.ediam (Set.univ : Set Y) = ⊤) :
    MeasureTheory.IsDoublingMetricMeasure ν := by
  have hreg := MeasureTheory.isAhlforsRegularWith_constants q ν
  set C₁ : ℝ≥0 := MeasureTheory.lowerAhlforsRegularConstant q ν
  set C₂ : ℝ≥0 := MeasureTheory.upperAhlforsRegularConstant q ν
  have hC₁_pos : (0 : ℝ) < (C₁ : ℝ) := NNReal.coe_pos.mpr hreg.left_pos
  let γ : ℝ := max 1 ((2 : ℝ) ^ q * (C₂ : ℝ) / (C₁ : ℝ))
  refine (MeasureTheory.isDoublingMetricMeasureWith_iff.mpr
    ⟨le_max_left 1 ((2 : ℝ) ^ q * (C₂ : ℝ) / (C₁ : ℝ)), fun x {r} hr ↦ ?_⟩)
    |>.isDoublingMetricMeasure
  have hr2 : 0 < 2 * r := by linarith
  have hlt_r : ENNReal.ofReal r < Metric.ediam (Set.univ : Set Y) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  have hlt_2r : ENNReal.ofReal (2 * r) < Metric.ediam (Set.univ : Set Y) := by
    rw [hdiam]; exact ENNReal.ofReal_lt_top
  have hlow_r : (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ q ≤ ν (Metric.closedBall x r) :=
    hreg.le_measure_closedBall x hr hlt_r
  have hlow_2r : (C₁ : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ q ≤ ν (Metric.closedBall x (2 * r)) :=
    hreg.le_measure_closedBall x hr2 hlt_2r
  have hup_2r : ν (Metric.closedBall x (2 * r)) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ q :=
    hreg.measure_closedBall_le x hr2
  have hpos_2r : 0 < ν (Metric.closedBall x (2 * r)) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.coe_pos.mpr hreg.left_pos).ne'
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr2) ENNReal.ofReal_ne_top).ne') hlow_2r
  have hfin_r : ν (Metric.closedBall x r) < ∞ :=
    hreg.isUpperAhlforsRegularWith.measure_closedBall_lt_top x hr
  have hratio_le : (2 : ℝ) ^ q * (C₂ : ℝ) / (C₁ : ℝ) ≤ γ := le_max_right _ _
  have hdoub : ν (Metric.closedBall x (2 * r)) ≤ ENNReal.ofReal γ * ν (Metric.closedBall x r) := by
    calc
      ν (Metric.closedBall x (2 * r)) ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ q := hup_2r
      _ = ENNReal.ofReal ((2 : ℝ) ^ q * (C₂ : ℝ) / (C₁ : ℝ)) *
            ((C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ q) := by
        rw [ENNReal.ofReal_rpow_of_pos hr2, ENNReal.ofReal_rpow_of_pos hr,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₁_pos.le,
          ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hr.le]
        congr 1
        field_simp [hC₁_pos.ne']
      _ ≤ ENNReal.ofReal γ * ((C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ q) := by gcongr
      _ ≤ ENNReal.ofReal γ * ν (Metric.closedBall x r) := by gcongr
  exact ⟨hpos_2r, hdoub, hfin_r⟩

/-- Pulling back a globally doubling metric measure `ν` along a surjective quasisymmetric map
`g : EuclideanSpace ℝ (Fin (d + 1)) → Y` produces a globally doubling metric measure `μ` on
`EuclideanSpace ℝ (Fin (d + 1))` satisfying `μ s = ν (g '' s)` for every subset `s`. -/
theorem isDoublingMetricMeasure_pullback_of_isQuasisymmetric {d : ℕ} {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {g : EuclideanSpace ℝ (Fin (d + 1)) → Y}
    (hg : Metric.IsQuasisymmetric g) (hsurj : Function.Surjective g)
    (ν : MeasureTheory.Measure Y) [MeasureTheory.IsDoublingMetricMeasure ν] :
    ∃ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))),
      MeasureTheory.IsDoublingMetricMeasure μ ∧
      ∀ s : Set (EuclideanSpace ℝ (Fin (d + 1))), μ s = ν (g '' s) := by
  obtain ⟨η, hη, hemb, hqs⟩ := Metric.isQuasisymmetric_iff.mp hg
  let eEquiv : EuclideanSpace ℝ (Fin (d + 1)) ≃ Y := Equiv.ofBijective g ⟨hemb.injective, hsurj⟩
  have hinv_cont : Continuous eEquiv.symm :=
    hemb.isInducing.continuous_iff.mpr (by
      have hcomp : g ∘ eEquiv.symm = id := by
        ext y
        exact eEquiv.apply_symm_apply y
      rw [hcomp]
      exact continuous_id)
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ Y :=
    { toEquiv := eEquiv
      continuous_toFun := hemb.continuous
      continuous_invFun := hinv_cont }
  let me : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ Y := e.toMeasurableEquiv
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
    MeasureTheory.Measure.map me.symm ν
  have hμ_eq : ∀ s : Set (EuclideanSpace ℝ (Fin (d + 1))), μ s = ν (g '' s) := fun s ↦ by
    rw [MeasurableEquiv.map_apply me.symm s]
    congr 1
    ext y
    constructor
    · intro hy
      exact ⟨me.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change me.symm (me x) ∈ s
      rwa [me.symm_apply_apply]
  obtain ⟨γ, hγ⟩ := MeasureTheory.isDoublingMetricMeasure_iff.mp
    (inferInstance : MeasureTheory.IsDoublingMetricMeasure ν)
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hη_half_pos : 0 < η (1 / 2) := hη.pos (by norm_num)
  have hη_four_pos : 0 < η 4 := hη.pos (by norm_num)
  let c₁ : ℝ := (2 * η (1 / 2))⁻¹
  let C₂ : ℝ := η 4
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (by positivity)
  have hC₂_pos : 0 < C₂ := hη_four_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (C₂ / c₁)
  have hC₂_le : C₂ ≤ (2 : ℝ) ^ k * c₁ := by
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hdiv : C₂ / c₁ ≤ (2 : ℝ) ^ k := hk.le.trans hk_pow
    exact (div_le_iff₀ hc₁_pos).mp hdiv
  have hγk_ge : 1 ≤ γ ^ k := one_le_pow₀ hγ.one_le
  have hμ_doub : MeasureTheory.IsDoublingMetricMeasureWith (γ ^ k) μ := by
    refine MeasureTheory.isDoublingMetricMeasureWith_iff.mpr ⟨hγk_ge, fun x {r} hr ↦ ?_⟩
    let x₁ : EuclideanSpace ℝ (Fin (d + 1)) := x + (r / 2) • e₀
    have hdist_xx₁ : dist x x₁ = r / 2 := by
      rw [dist_eq_norm]
      have hsub : x - x₁ = -((r / 2) • e₀) := by dsimp [x₁]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he₀_norm, mul_one]
    have hxx₁ : x ≠ x₁ := by
      intro h0
      rw [h0, dist_self] at hdist_xx₁
      linarith
    let L : ℝ := dist (g x) (g x₁)
    have hL_pos : 0 < L := dist_pos.mpr (hemb.injective.ne hxx₁)
    have hsub₁ : Metric.closedBall (g x) (c₁ * L) ⊆ g '' Metric.closedBall x r := by
      intro y hy
      rw [Metric.mem_closedBall, dist_comm] at hy
      obtain ⟨z, rfl⟩ := hsurj y
      refine ⟨z, ?_, rfl⟩
      rw [Metric.mem_closedBall]
      by_contra hlt
      push Not at hlt
      have hxz : x ≠ z := by
        intro h0
        rw [h0, dist_self] at hlt
        linarith
      have hle_ratio : dist x x₁ ≤ (1 / 2 : ℝ) * dist x z := by
        rw [hdist_xx₁, dist_comm]
        linarith
      have hqs₁ : L ≤ η (1 / 2) * dist (g x) (g z) :=
        hqs x x₁ z (1 / 2) (by norm_num) hxz hle_ratio
      have hle_half : η (1 / 2) * dist (g x) (g z) ≤ L / 2 := by
        calc
          η (1 / 2) * dist (g x) (g z) ≤ η (1 / 2) * (c₁ * L) :=
            mul_le_mul_of_nonneg_left hy hη_half_pos.le
          _ = L / 2 := by
            dsimp [c₁]
            field_simp [hη_half_pos.ne']
      linarith
    have hsub₂ : g '' Metric.closedBall x (2 * r) ⊆ Metric.closedBall (g x) (C₂ * L) := by
      rintro y ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall] at hz ⊢
      rw [dist_comm]
      have hle_ratio : dist x z ≤ 4 * dist x x₁ := by
        rw [hdist_xx₁, dist_comm]
        linarith
      exact hqs x z x₁ 4 (by norm_num) hxx₁ hle_ratio
    have hpos_2r : 0 < μ (Metric.closedBall x (2 * r)) := by
      calc
        0 < ν (Metric.closedBall (g x) (c₁ * L)) :=
          hγ.measure_closedBall_pos (g x) (mul_pos hc₁_pos hL_pos)
        _ ≤ ν (g '' Metric.closedBall x r) := measure_mono hsub₁
        _ = μ (Metric.closedBall x r) := (hμ_eq _).symm
        _ ≤ μ (Metric.closedBall x (2 * r)) :=
          measure_mono (Metric.closedBall_subset_closedBall (by linarith))
    have hfin_r : μ (Metric.closedBall x r) < ∞ := by
      calc
        μ (Metric.closedBall x r) ≤ μ (Metric.closedBall x (2 * r)) :=
          measure_mono (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r))
        _ = ν (g '' Metric.closedBall x (2 * r)) := hμ_eq _
        _ ≤ ν (Metric.closedBall (g x) (C₂ * L)) := measure_mono hsub₂
        _ < ∞ := hγ.measure_closedBall_lt_top (g x) (mul_pos hC₂_pos hL_pos)
    have hdoub_2r : μ (Metric.closedBall x (2 * r)) ≤
        ENNReal.ofReal (γ ^ k) * μ (Metric.closedBall x r) := by
      rw [hμ_eq, hμ_eq]
      calc
        ν (g '' Metric.closedBall x (2 * r))
            ≤ ν (Metric.closedBall (g x) (C₂ * L)) := measure_mono hsub₂
        _ ≤ ν (Metric.closedBall (g x) ((2 : ℝ) ^ k * (c₁ * L))) := by
          refine measure_mono (Metric.closedBall_subset_closedBall ?_)
          have hmul := mul_le_mul_of_nonneg_right hC₂_le hL_pos.le
          linarith
        _ ≤ ENNReal.ofReal (γ ^ k) * ν (Metric.closedBall (g x) (c₁ * L)) :=
          hγ.measure_closedBall_two_pow_mul_le k (g x) (mul_pos hc₁_pos hL_pos)
        _ ≤ ENNReal.ofReal (γ ^ k) * ν (g '' Metric.closedBall x r) := by
          gcongr
    exact ⟨hpos_2r, hdoub_2r, hfin_r⟩
  exact ⟨μ, hμ_doub.isDoublingMetricMeasure, hμ_eq⟩

/-! ### 3. Quasisymmetric Nullity of Thin Sets and Zygmund Graphs -/

/-- The image of a thin subset `E ⊆ EuclideanSpace ℝ (Fin (d + 1))` under any surjective
quasisymmetric map `g : EuclideanSpace ℝ (Fin (d + 1)) → Y` has measure zero for every globally
doubling metric measure `ν` on `Y`. -/
theorem measure_image_eq_zero_of_isThinForDoublingMeasures_of_isQuasisymmetric {d : ℕ}
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hE : MeasureTheory.IsThinForDoublingMeasures E)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → Y} (hg : Metric.IsQuasisymmetric g)
    (hsurj : Function.Surjective g) (ν : MeasureTheory.Measure Y)
    [MeasureTheory.IsDoublingMetricMeasure ν] :
    ν (g '' E) = 0 := by
  obtain ⟨μ, hμ, hμ_eq⟩ := isDoublingMetricMeasure_pullback_of_isQuasisymmetric hg hsurj ν
  rw [← hμ_eq E]
  exact hE.measure_eq_zero μ

/-- Every thin subset `E ⊆ EuclideanSpace ℝ (Fin (d + 1))` is quasisymmetrically null: for every
surjective quasisymmetric map `g : EuclideanSpace ℝ (Fin (d + 1)) → Y` onto an Ahlfors `q`-regular
metric space `(Y, ν)` (`q ≥ 0`, `ν` outer regular), `μH[q] (g '' E) = 0`. -/
theorem hausdorffMeasure_image_eq_zero_of_isThinForDoublingMeasures_of_isAhlforsRegular {d : ℕ}
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hE : MeasureTheory.IsThinForDoublingMeasures E)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → Y} (hg : Metric.IsQuasisymmetric g)
    (hsurj : Function.Surjective g) {q : ℝ} (hq : 0 ≤ q) (ν : MeasureTheory.Measure Y)
    [MeasureTheory.IsAhlforsRegular q ν] [ν.OuterRegular] :
    MeasureTheory.Measure.hausdorffMeasure q (g '' E) = 0 := by
  have hdiam : Metric.ediam (Set.univ : Set Y) = ⊤ := ediam_univ_eq_top_of_isQuasisymmetric hg
  have : MeasureTheory.IsDoublingMetricMeasure ν :=
    isDoublingMetricMeasure_of_isAhlforsRegular_of_ediam_eq_top (q := q) hdiam
  have hν0 : ν (g '' E) = 0 :=
    measure_image_eq_zero_of_isThinForDoublingMeasures_of_isQuasisymmetric hE hg hsurj ν
  have hreg := MeasureTheory.isAhlforsRegularWith_constants q ν
  have hdiam_pos : 0 < Metric.ediam (Set.univ : Set Y) := by
    rw [hdiam]
    exact ENNReal.zero_lt_top
  exact (hreg.measure_eq_zero_iff_hausdorffMeasure_eq_zero hq (Or.inl hdiam_pos)).mp hν0

/-- The Euclidean graph of every homogeneous Zygmund function `f : EuclideanSpace ℝ (Fin d) → ℝ`
is quasisymmetrically null for `q`-dimensional Hausdorff measure (`q ≥ 0`) on any metric space
supporting an outer-regular Ahlfors `q`-regular measure. -/
theorem hausdorffMeasure_image_euclideanGraph_eq_zero_of_isHomZygmund {d : ℕ} {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.IsHomZygmund f)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → Y} (hg : Metric.IsQuasisymmetric g)
    (hsurj : Function.Surjective g) {q : ℝ} (hq : 0 ≤ q) (ν : MeasureTheory.Measure Y)
    [MeasureTheory.IsAhlforsRegular q ν] [ν.OuterRegular] :
    MeasureTheory.Measure.hausdorffMeasure q (g '' euclideanGraph f) = 0 := by
  obtain ⟨M, hM, hoff⟩ := exists_offset_ball_euclideanGraph_le_of_isHomZygmund hf
  have hthin : MeasureTheory.IsThinForDoublingMeasures (euclideanGraph f) :=
    MeasureTheory.isThinForDoublingMeasures_of_isClosed_of_offset_balls_thickening
      (isClosed_euclideanGraph (TauCeti.isHomZygmund_iff.mp hf).1) (by linarith : 0 ≤ 5 * M + 1)
      hoff
  exact hausdorffMeasure_image_eq_zero_of_isThinForDoublingMeasures_of_isAhlforsRegular
    hthin hg hsurj hq ν

/-- The Euclidean graph of every Zygmund function `f ∈ Λ_*(ℝ^d)` (`TauCeti.MemZygmundClass`) is
quasisymmetrically null: for every surjective quasisymmetric map `g : ℝ^{d+1} → Y` onto a metric
space supporting an outer-regular Ahlfors `q`-regular measure (`q ≥ 0`),
`μH[q] (g '' euclideanGraph f) = 0`. -/
theorem hausdorffMeasure_image_euclideanGraph_eq_zero {d : ℕ} {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.MemZygmundClass f)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → Y} (hg : Metric.IsQuasisymmetric g)
    (hsurj : Function.Surjective g) {q : ℝ} (hq : 0 ≤ q) (ν : MeasureTheory.Measure Y)
    [MeasureTheory.IsAhlforsRegular q ν] [ν.OuterRegular] :
    MeasureTheory.Measure.hausdorffMeasure q (g '' euclideanGraph f) = 0 :=
  hausdorffMeasure_image_euclideanGraph_eq_zero_of_isHomZygmund hf.isHomZygmund hg hsurj hq ν

/-! ### 4. Euclidean Ahlfors Regularity and Non-Vacuity Benchmark -/

/-- Lebesgue volume on `EuclideanSpace ℝ (Fin n)` is Ahlfors `n`-regular. -/
theorem isAhlforsRegular_euclidean_volume (n : ℕ) :
    MeasureTheory.IsAhlforsRegular (n : ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  have hpos : 0 < μ (Metric.closedBall 0 1) :=
    (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hfin : μ (Metric.closedBall 0 1) < ∞ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top
  let C : ℝ≥0 := (μ (Metric.closedBall 0 1)).toNNReal
  have hC_pos : 0 < C := ENNReal.toNNReal_pos hpos.ne' hfin.ne
  have hball : ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      μ (Metric.closedBall x r) = (C : ℝ≥0∞) * ENNReal.ofReal r ^ (n : ℝ) := fun x {r} hr ↦ by
    rw [MeasureTheory.Measure.addHaar_closedBall' μ x hr.le, finrank_euclideanSpace_fin,
      ENNReal.coe_toNNReal hfin.ne, mul_comm, ENNReal.ofReal_pow hr.le, ENNReal.rpow_natCast]
  exact (MeasureTheory.isAhlforsRegularWith_iff.mpr
    ⟨MeasureTheory.isLowerAhlforsRegularWith_iff.mpr ⟨hC_pos, fun x {r} hr _ ↦ (hball x hr).ge⟩,
      MeasureTheory.isUpperAhlforsRegularWith_iff.mpr ⟨hC_pos, fun x {r} hr ↦ (hball x hr).le⟩⟩)
    |>.isAhlforsRegular

/-- Intended-domain non-vacuity benchmark for quasisymmetric nullity of Zygmund graphs: for every
dimension `d`, Hardy's lacunary Weierstrass sine series `TauCeti.euclideanWeierstrassSinFour d`
belongs to `TauCeti.MemZygmundClass`, is not globally Lipschitz, and its graph in `ℝ^{d+2}` has
`(d + 2)`-dimensional Hausdorff measure zero under the surjective quasisymmetric identity map into
the Ahlfors `(d + 2)`-regular space `(ℝ^{d+2}, volume)`. -/
theorem quasisymmetricNull_euclideanWeierstrassSinFour_benchmark (d : ℕ) :
    TauCeti.MemZygmundClass (TauCeti.euclideanWeierstrassSinFour d) ∧
      (¬ ∃ K : ℝ≥0, LipschitzWith K (TauCeti.euclideanWeierstrassSinFour d)) ∧
      Metric.IsQuasisymmetric
        (id : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))) ∧
      Function.Surjective
        (id : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))) ∧
      MeasureTheory.IsAhlforsRegular (d + 2 : ℝ)
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 2)))) ∧
      MeasureTheory.Measure.hausdorffMeasure (d + 2 : ℝ)
        (id '' euclideanGraph (TauCeti.euclideanWeierstrassSinFour d)) = 0 := by
  have hzyg : TauCeti.MemZygmundClass (TauCeti.euclideanWeierstrassSinFour d) :=
    TauCeti.memZygmundClass_euclideanWeierstrassSinFour d
  have hnotlip : ¬ ∃ K : ℝ≥0, LipschitzWith K (TauCeti.euclideanWeierstrassSinFour d) :=
    TauCeti.not_exists_lipschitzWith_euclideanWeierstrassSinFour d
  have hqs : Metric.IsQuasisymmetric
      (id : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))) :=
    Metric.isAsymptoticallySymmetric_id.isQuasisymmetric
  have hsurj : Function.Surjective
      (id : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 2))) :=
    Function.surjective_id
  have hreg : MeasureTheory.IsAhlforsRegular (d + 2 : ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 2)))) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using isAhlforsRegular_euclidean_volume (d + 2)
  have hnull : MeasureTheory.Measure.hausdorffMeasure (d + 2 : ℝ)
      (id '' euclideanGraph (TauCeti.euclideanWeierstrassSinFour d)) = 0 :=
    hausdorffMeasure_image_euclideanGraph_eq_zero hzyg hqs hsurj (by positivity)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 2))))
  exact ⟨hzyg, hnotlip, hqs, hsurj, hreg, hnull⟩

end Papers.arxiv_2306_12852
