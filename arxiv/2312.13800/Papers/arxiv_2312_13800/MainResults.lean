module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.ErrataCounterexamples
public import Papers.arxiv_2312_13800.GraphLowerBound
public import Papers.arxiv_2312_13800.GraphUpperBound
public import Papers.arxiv_2312_13800.ParabolicEstimates
public import Papers.arxiv_2312_13800.RangeBounds

/-!
# Main Fractal Dimension Theorems and Brownian Drift Corollaries (`arXiv:2312.13800`, Secs. 3 & 7)

This module synthesizes the main almost-sure Hausdorff dimension formulas for the graph and range
of an isotropic $\alpha$-stable Lévy process with unbounded Borel measurable drift (Section 3 of
Kern–Pleschberger, `arXiv:2312.13800v1`) together with the stochastic results and
Brownian-with-drift corollaries of Section 7, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_13800.thm_main_graph_hausdorff_ennreal_of_le_one`,
  `Papers.arxiv_2312_13800.thm_main_graph_hausdorff_of_le_one`,
  `Papers.arxiv_2312_13800.thm_main_graph_hausdorff_ennreal_of_one_le`,
  `Papers.arxiv_2312_13800.thm_main_graph_hausdorff_of_one_le`,
  `Papers.arxiv_2312_13800.thm_main_graph_hausdorff`: exact almost-sure Euclidean Hausdorff
  dimension of `graphOn (fun t ↦ X t ω + f t) T` for any Borel `T ⊆ [0, ∞)` and any Borel
  measurable drift `f : ℝ → ℝ^d`.
- `Papers.arxiv_2312_13800.thm_main_range_ennreal`,
  `Papers.arxiv_2312_13800.thm_main_range_toReal`,
  `Papers.arxiv_2312_13800.thm_main_range`: exact almost-sure Euclidean Hausdorff dimension of
  `rangeOn (fun t ↦ X t ω + f t) T` across `α ∈ (0, 1]` and `α ∈ [1, 2]`.
- `Papers.arxiv_2312_13800.cor_improvement_upper_bound`,
  `Papers.arxiv_2312_13800.thm_estimates_ph_alpha_eq3`: improved lower bound
  `max (α * φ_α) (φ_α + (1 - 1 / α) * d) ≤ φ_1` and sharp `eq:estimates_3` bound for
  `α ∈ (0, 1]`.
- `Papers.arxiv_2312_13800.thm_parabolic_dim_graph_stable`,
  `Papers.arxiv_2312_13800.cor_dim_range_stable`: exact `α`-parabolic Hausdorff dimension of the
  undrifted graph `graphOn X T` and classical Euclidean Hausdorff dimension of `rangeOn X T`.
- `Papers.arxiv_2312_13800.cor_brownian_graph_upper_bound_of_stable`,
  `Papers.arxiv_2312_13800.cor_brownian_range_upper_bound_of_stable`,
  `Papers.arxiv_2312_13800.cor_brownian_add_holder_upper_bounds`,
  `Papers.arxiv_2312_13800.errata_refute_brownian_cap_errataHolderDrift`: upper bounds for
  Brownian motion plus `β`-Hölder drift together with a genuine-carrier counterexample on
  `piGluedWienerProcess (Fin 1)` + `errataHolderDrift` refuting the `d + 1 / 2` cap in Regime 1.

## Source correspondence

- `\label{thm:Main_Theorem_Hausdorff}` (`main.tex:276-285`): `thm_main_graph_hausdorff*`.
- `\label{thm:Main_theorem_range}` (`main.tex:294-303`): `thm_main_range*`.
- `\label{cor:improvement_upper_bound}` (`main.tex:311-316`): `cor_improvement_upper_bound`,
  `cor_improvement_upper_bound_ennreal`.
- `\label{thm:Dimension_X}` (`main.tex:933-938`): `thm_parabolic_dim_graph_stable_ennreal`,
  `thm_parabolic_dim_graph_stable`.
- Unnamed range corollary (`main.tex:988-993`): `cor_dim_range_stable_ennreal`,
  `cor_dim_range_stable`.
- `\label{thm:estimates_ph_alpha}` (`\label{eq:estimates_3}`, `main.tex:1022-1025`):
  `thm_estimates_ph_alpha_eq3`.
- `\label{cor:B+f_Upper_Bounds}` (`main.tex:1087-1107`): `cor_brownian_*`,
  `errata_refute_brownian_cap_errataHolderDrift`.

## Formalization Notes

- In `\label{cor:B+f_Upper_Bounds}` (`main.tex:1092`), Regime 1 claims
  `dim G_T(B + f) ≤ d + 1 / 2` whenever `β ≤ min ((dim T) / d) (1 / 2) (dim T - 1 / 2)`, inherited
  from the erroneous `φ_2 ≤ d + 1` cap in `\label{thm:ph_Upper_bounds}`. On `d = 1`, `T = [0, 1]`,
  and `f = errataHolderDrift ∈ C^{2/9}`, `(dim T) / d ∧ (1 / 2) ∧ (dim T - 1 / 2) = 1 / 2 ≥ 2 / 9`,
  yet `errata_refute_brownian_cap_errataHolderDrift` proves that a.s.
  `(dimH (graphOn (B + errataHolderDrift) (Icc 0 1))).toReal ≥ 5 / 3 > 3 / 2 = d + 1 / 2`.
  The sharp valid bound across all `β ≤ min ((dim T) / d) (1 / 2)` is
  `dim G_T(B + f) ≤ dim T + d * (1 - β)` (`< d + 1`).
- In `\label{thm:estimates_ph_alpha}`, the sharp ambient cap is
  `d / α + 1` rather than `d + 1` (refuted in `ErrataCounterexamples.lean`).
- In `\label{thm:Main_Theorem_Hausdorff}`, and
  `\label{cor:B+f_Upper_Bounds}`, `[NeZero d]` (`d ≥ 1`) is required whenever `α > 1` or dividing
  by `d`.
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Countable Lattice Partition for Unbounded Drifts -/

private noncomputable def latticeBallCenter (d : ℕ) (z : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (z i : ℝ) / √(max (d : ℝ) 1)

private lemma exists_dist_latticeBallCenter_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∃ z : Fin d → ℤ, dist x (latticeBallCenter d z) ≤ 1 / 2 := by
  let w : ℝ := 1 / √(max (d : ℝ) 1)
  have hw_pos : 0 < w := by dsimp [w]; positivity
  let z : Fin d → ℤ := fun i ↦ ⌊x i / w + 1 / 2⌋
  refine ⟨z, ?_⟩
  have hcoord : ∀ i : Fin d, dist (x i) (latticeBallCenter d z i) ^ 2 ≤ (w / 2) ^ 2 := fun i ↦ by
    have hfl : (z i : ℝ) ≤ x i / w + 1 / 2 ∧ x i / w + 1 / 2 < (z i : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hsub : |x i / w - (z i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |x i - (z i : ℝ) / √(max (d : ℝ) 1)| ≤ w / 2 := by
      have heq : x i - (z i : ℝ) / √(max (d : ℝ) 1) = w * (x i / w - (z i : ℝ)) := by
        dsimp [w]; field_simp [hw_pos.ne']
      rw [heq, abs_mul, abs_of_pos hw_pos]
      nlinarith
    have hdiff : x i - latticeBallCenter d z i = x i - (z i : ℝ) / √(max (d : ℝ) 1) := rfl
    rw [Real.dist_eq, hdiff, sq_abs]
    have ⟨hl, hu⟩ := abs_le.mp hmul
    nlinarith
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, dist (x i) (latticeBallCenter d z i) ^ 2
      ≤ ∑ _i : Fin d, (w / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * (w ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ max (d : ℝ) 1 * (w ^ 2 / 4) := by gcongr; exact le_max_left _ _
    _ = (1 / 2) ^ 2 := by
        dsimp [w]
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have hne : max (d : ℝ) 1 ≠ 0 := by positivity
        field_simp [hne]
        norm_num

private def boundedDriftSlice {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ)
    (z : Fin d → ℤ) : Set ℝ :=
  T ∩ {t | dist (f t) (latticeBallCenter d z) ≤ 1 / 2}

private lemma measurableSet_boundedDriftSlice {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (z : Fin d → ℤ) :
    MeasurableSet (boundedDriftSlice f T z) :=
  hT.inter (measurableSet_le (hf.dist measurable_const) measurable_const)

private lemma iUnion_boundedDriftSlice {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    (⋃ z : Fin d → ℤ, boundedDriftSlice f T z) = T := by
  ext t
  simp only [mem_iUnion, boundedDriftSlice, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_dist_latticeBallCenter_le (f t)
  exact ⟨z, ht, hz⟩

private lemma max_index_of_lt_pair {ι : Type*} (φ : ι → ℝ≥0∞) (z₁ z₂ : ι) :
    ∃ z₀ : ι, φ z₁ ≤ φ z₀ ∧ φ z₂ ≤ φ z₀ := by
  rcases le_total (φ z₁) (φ z₂) with h | h
  · exact ⟨z₂, h, le_rfl⟩
  · exact ⟨z₁, le_rfl, h⟩

/-! ### Section 3: Main Hausdorff Dimension Theorems for Graph and Range -/

/-- Extended-real main graph dimension theorem in the regime `α ∈ (0, 1]`: for any Borel set
`T ⊆ [0, ∞)` and any Borel measurable drift `f : ℝ → ℝ^d`, almost surely
`dimH (graphOn (fun t ↦ X t ω + f t) T) = parabolicHausdorffDim d 1 (graphOn f T)`. -/
theorem thm_main_graph_hausdorff_ennreal_of_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (graphOn (fun t ↦ X t ω + f t) T) =
      parabolicHausdorffDim d 1 (graphOn f T) := by
  have hpiece : ∀ z : Fin d → ℤ, ∀ᵐ ω ∂P,
      parabolicHausdorffDim d 1 (graphOn f (boundedDriftSlice f T z)) ≤
        dimH (graphOn (fun t ↦ X t ω + f t) (boundedDriftSlice f T z)) := fun z ↦
    thm_graph_energy_estimates_ennreal_of_le_one hX hα1 hf
      (measurableSet_boundedDriftSlice hf hT z) (inter_subset_left.trans hT0)
      (fun _ ht ↦ ht.2)
  filter_upwards [cor_graph_upper_bound_ennreal_of_le_one hX hα1 f hT0,
    ae_all_iff.mpr hpiece] with ω hup hlo
  refine le_antisymm hup ?_
  have hφ : parabolicHausdorffDim d 1 (graphOn f T) =
      ⨆ z : Fin d → ℤ, parabolicHausdorffDim d 1 (graphOn f (boundedDriftSlice f T z)) := by
    conv_lhs => rw [← iUnion_boundedDriftSlice f T, graphOn_iUnion]
    exact parabolicHausdorffDim_iUnion _
  rw [hφ]
  exact iSup_le fun z ↦ (hlo z).trans (dimH_mono (graphOn_mono _ inter_subset_left))

/-- Real-valued main graph dimension theorem in the regime `α ∈ (0, 1]`: for any Borel set
`T ⊆ [0, ∞)` and any Borel measurable drift `f : ℝ → ℝ^d`, almost surely
`(dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal` equals
`(parabolicHausdorffDim d 1 (graphOn f T)).toReal`. -/
theorem thm_main_graph_hausdorff_of_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal =
      (parabolicHausdorffDim d 1 (graphOn f T)).toReal := by
  filter_upwards [thm_main_graph_hausdorff_ennreal_of_le_one hX hα1 hf hT hT0] with ω hω
  rw [hω]

/-- Extended-real main graph dimension theorem in the regime `α ∈ [1, 2]` (`[NeZero d]`): for any
Borel set `T ⊆ [0, ∞)` and any Borel measurable drift `f : ℝ → ℝ^d`, almost surely
`dimH (graphOn (fun t ↦ X t ω + f t) T) = min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d)`. -/
theorem thm_main_graph_hausdorff_ennreal_of_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (graphOn (fun t ↦ X t ω + f t) T) =
      min (parabolicHausdorffDim d α (graphOn f T))
        (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α (graphOn f T) +
          ENNReal.ofReal ((1 - 1 / α) * d)) := by
  have hpiece : ∀ z : Fin d → ℤ, ∀ᵐ ω ∂P,
      min (parabolicHausdorffDim d α (graphOn f (boundedDriftSlice f T z)))
        (ENNReal.ofReal (1 / α) *
            parabolicHausdorffDim d α (graphOn f (boundedDriftSlice f T z)) +
          ENNReal.ofReal ((1 - 1 / α) * d)) ≤
        dimH (graphOn (fun t ↦ X t ω + f t) (boundedDriftSlice f T z)) := fun z ↦
    thm_graph_energy_estimates_ennreal_of_one_le hX hα1 hf
      (measurableSet_boundedDriftSlice hf hT z) (inter_subset_left.trans hT0)
      (fun _ ht ↦ ht.2)
  filter_upwards [cor_graph_upper_bound_ennreal_of_one_le hX hα1 f hT0,
    ae_all_iff.mpr hpiece] with ω hup hlo
  refine le_antisymm hup ?_
  let φ : (Fin d → ℤ) → ℝ≥0∞ :=
    fun z ↦ parabolicHausdorffDim d α (graphOn f (boundedDriftSlice f T z))
  have hφ : parabolicHausdorffDim d α (graphOn f T) = ⨆ z : Fin d → ℤ, φ z := by
    conv_lhs => rw [← iUnion_boundedDriftSlice f T, graphOn_iUnion]
    exact parabolicHausdorffDim_iUnion _
  rw [hφ]
  by_contra! hlt
  obtain ⟨z₁, hz₁⟩ := lt_iSup_iff.mp (hlt.trans_le (min_le_left _ _))
  have hrhs_lt : dimH (graphOn (fun t ↦ X t ω + f t) T) <
      ⨆ z : Fin d → ℤ,
        (ENNReal.ofReal (1 / α) * φ z + ENNReal.ofReal ((1 - 1 / α) * d)) := by
    have hlt2 := hlt.trans_le (min_le_right _ _)
    rwa [ENNReal.mul_iSup, ENNReal.iSup_add] at hlt2
  obtain ⟨z₂, hz₂⟩ := lt_iSup_iff.mp hrhs_lt
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := max_index_of_lt_pair φ z₁ z₂
  have hz₀_lo : min (φ z₀)
      (ENNReal.ofReal (1 / α) * φ z₀ + ENNReal.ofReal ((1 - 1 / α) * d)) ≤
      dimH (graphOn (fun t ↦ X t ω + f t) T) :=
    (hlo z₀).trans (dimH_mono (graphOn_mono _ inter_subset_left))
  have hz₀_lt : dimH (graphOn (fun t ↦ X t ω + f t) T) <
      min (φ z₀) (ENNReal.ofReal (1 / α) * φ z₀ + ENNReal.ofReal ((1 - 1 / α) * d)) :=
    lt_min (hz₁.trans_le hz₀₁) (hz₂.trans_le (by gcongr))
  exact not_lt_of_ge hz₀_lo hz₀_lt

/-- Real-valued main graph dimension theorem in the regime `α ∈ [1, 2]` (`[NeZero d]`): for any
Borel set `T ⊆ [0, ∞)` and any Borel measurable drift `f : ℝ → ℝ^d`, almost surely
`(dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal = min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d)`.
-/
theorem thm_main_graph_hausdorff_of_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal =
      min (parabolicHausdorffDim d α (graphOn f T)).toReal
        ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d) := by
  have hα0 := hX.alpha_pos
  have h1α_nn : 0 ≤ 1 / α := one_div_nonneg.mpr hα0.le
  have h1sub_nn : 0 ≤ (1 - 1 / α) * (d : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hα1 hα0.le)) (Nat.cast_nonneg d)
  have hφ_ne_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hα0 (graphOn f T)
  have hrhs_ne_top : ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α (graphOn f T) +
      ENNReal.ofReal ((1 - 1 / α) * d) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top,
      ENNReal.ofReal_ne_top⟩
  filter_upwards [thm_main_graph_hausdorff_ennreal_of_one_le hX hα1 hf hT hT0] with ω hω
  rw [hω, ENNReal.toReal_inf hφ_ne_top hrhs_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α_nn, ENNReal.toReal_ofReal h1sub_nn]

/-- **Main graph Hausdorff dimension theorem**: for any Borel set `T ⊆ [0, ∞)`, any isotropic
`α`-stable Lévy process `X` in `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`, `α ∈ (0, 2]`), and any
Borel measurable drift `f : ℝ → ℝ^d`:
- if `α ≤ 1`, then almost surely
  `(dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal` equals
  `(parabolicHausdorffDim d 1 (graphOn f T)).toReal`;
- if `1 ≤ α`, then almost surely
  `(dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal = min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d)`,
  where `φ_α = (parabolicHausdorffDim d α (graphOn f T)).toReal`. -/
theorem thm_main_graph_hausdorff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    (α ≤ 1 → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal =
        (parabolicHausdorffDim d 1 (graphOn f T)).toReal) ∧
    (1 ≤ α → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal =
        min (parabolicHausdorffDim d α (graphOn f T)).toReal
          ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d)) :=
  ⟨fun hα1 ↦ thm_main_graph_hausdorff_of_le_one hX hα1 hf hT hT0,
    fun hα1 ↦ thm_main_graph_hausdorff_of_one_le hX hα1 hf hT hT0⟩

/-- Unified extended-real main range dimension theorem (`0 < α ≤ 2`): for any Borel set
`T ⊆ [0, ∞)` and any Borel measurable drift `f : ℝ → ℝ^d`, almost surely
`dimH (rangeOn (fun t ↦ X t ω + f t) T) = (ENNReal.ofReal (min α 1) * φ_α) ⊓ d`. -/
theorem thm_main_range_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) =
      (ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) := by
  have hpiece : ∀ z : Fin d → ℤ, ∀ᵐ ω ∂P,
      (ENNReal.ofReal (min α 1) *
          parabolicHausdorffDim d α (graphOn f (boundedDriftSlice f T z))) ⊓ (d : ℝ≥0∞) ≤
        dimH (rangeOn (fun t ↦ X t ω + f t) (boundedDriftSlice f T z)) := fun z ↦
    thm_range_lower_bound hX hf (measurableSet_boundedDriftSlice hf hT z)
      (inter_subset_left.trans hT0) (fun _ ht ↦ ht.2)
  filter_upwards [thm_range_upper_bound hX f hT0, ae_all_iff.mpr hpiece] with ω hup hlo
  refine le_antisymm hup ?_
  have hφ : parabolicHausdorffDim d α (graphOn f T) =
      ⨆ z : Fin d → ℤ, parabolicHausdorffDim d α (graphOn f (boundedDriftSlice f T z)) := by
    conv_lhs => rw [← iUnion_boundedDriftSlice f T, graphOn_iUnion]
    exact parabolicHausdorffDim_iUnion _
  rw [hφ, ENNReal.mul_iSup]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_left : r < ⨆ z : Fin d → ℤ, ENNReal.ofReal (min α 1) *
      parabolicHausdorffDim d α (graphOn f (boundedDriftSlice f T z)) := hr.trans_le inf_le_left
  have hr_right : r < (d : ℝ≥0∞) := hr.trans_le inf_le_right
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hr_left
  exact (le_inf hz.le hr_right.le).trans
    ((hlo z).trans (dimH_mono (rangeOn_mono _ inter_subset_left)))

/-- Extended-real main range dimension theorem in the regime `α ∈ (0, 1]`. -/
theorem thm_main_range_ennreal_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) =
      (ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) := by
  simpa [min_eq_left hα1] using thm_main_range_ennreal hX hf hT hT0

/-- Extended-real main range dimension theorem in the regime `α ∈ [1, 2]`. -/
theorem thm_main_range_ennreal_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω + f t) T) =
      parabolicHausdorffDim d α (graphOn f T) ⊓ (d : ℝ≥0∞) := by
  simpa [min_eq_right hα1] using thm_main_range_ennreal hX hf hT hT0

/-- Unified real-valued main range dimension theorem (`0 < α ≤ 2`). -/
theorem thm_main_range_toReal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal =
      min (min α 1 * (parabolicHausdorffDim d α (graphOn f T)).toReal) d := by
  have hmα_nn : 0 ≤ min α 1 := (lt_min hX.alpha_pos zero_lt_one).le
  have hφ_ne_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hX.alpha_pos (graphOn f T)
  have hmul_ne_top : ENNReal.ofReal (min α 1) * parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_ne_top
  have hd_ne_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  filter_upwards [thm_main_range_ennreal hX hf hT hT0] with ω hω
  rw [hω, ENNReal.toReal_inf hmul_ne_top hd_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hmα_nn, ENNReal.toReal_natCast]

/-- Real-valued main range dimension theorem in the regime `α ∈ (0, 1]`. -/
theorem thm_main_range_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal =
      min (α * (parabolicHausdorffDim d α (graphOn f T)).toReal) d := by
  simpa [min_eq_left hα1] using thm_main_range_toReal hX hf hT hT0

/-- Real-valued main range dimension theorem in the regime `α ∈ [1, 2]`. -/
theorem thm_main_range_one_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal =
      min (parabolicHausdorffDim d α (graphOn f T)).toReal d := by
  simpa [min_eq_right hα1] using thm_main_range_toReal hX hf hT hT0

/-- **Main range Hausdorff dimension theorem**: for any Borel set `T ⊆ [0, ∞)`, any isotropic
`α`-stable Lévy process `X` in `EuclideanSpace ℝ (Fin d)` (`α ∈ (0, 2]`), and any Borel measurable
drift `f : ℝ → ℝ^d`:
- if `α ≤ 1`, then almost surely
  `(dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal = min (α * φ_α) d`;
- if `1 ≤ α`, then almost surely
  `(dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal = min φ_α d`. -/
theorem thm_main_range {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    (α ≤ 1 → ∀ᵐ ω ∂P,
      (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal =
        min (α * (parabolicHausdorffDim d α (graphOn f T)).toReal) d) ∧
    (1 ≤ α → ∀ᵐ ω ∂P,
      (dimH (rangeOn (fun t ↦ X t ω + f t) T)).toReal =
        min (parabolicHausdorffDim d α (graphOn f T)).toReal d) :=
  ⟨fun hα1 ↦ thm_main_range_le_one hX hα1 hf hT hT0,
    fun hα1 ↦ thm_main_range_one_le hX hα1 hf hT hT0⟩

/-! ### Improvement of the A Priori Graph Bound (`α ∈ (0, 1]`) -/

/-- Extended-real improvement of the a priori upper bound for Borel graphs (`α ∈ (0, 1]`):
for any Borel `T ⊆ [0, ∞)` and any Borel measurable `f : ℝ → ℝ^d`,
`ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T)` is at most
`parabolicHausdorffDim d 1 (graphOn f T)`. -/
theorem cor_improvement_upper_bound_ennreal {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T) ≤
      parabolicHausdorffDim d 1 (graphOn f T) := by
  have hX := isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0
    (hα1.trans (by norm_num))
  have : IsProbabilityMeasure (stablePathMeasure d α 0) :=
    hX.isLevyProcess.isProbabilityMeasure
  have hae := (thm_main_graph_hausdorff_ennreal_of_le_one hX hα1 hf hT hT0).and
    (thm_main_range_ennreal_le_one hX hα1 hf hT hT0)
  obtain ⟨ω, hgraph, hrange⟩ := hae.exists
  have hle_min : (ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T)) ⊓ (d : ℝ≥0∞) ≤
      parabolicHausdorffDim d 1 (graphOn f T) := by
    rw [← hrange, ← hgraph]
    exact dimH_rangeOn_le_dimH_graphOn _ T
  rcases le_total (ENNReal.ofReal α * parabolicHausdorffDim d α (graphOn f T)) (d : ℝ≥0∞) with
    hle | hge
  · rwa [inf_of_le_left hle] at hle_min
  · have hprior := (le_parabolicHausdorffDim_graphOn_of_le_one hα0 hα1 f T).2
    have hα_mul : ENNReal.ofReal α *
        (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d 1 (graphOn f T)) ≤
        ENNReal.ofReal α *
          (parabolicHausdorffDim d α (graphOn f T) + ENNReal.ofReal (1 / α - 1)) :=
      mul_le_mul_right hprior _
    have hlhs : ENNReal.ofReal α *
        (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d 1 (graphOn f T)) =
        parabolicHausdorffDim d 1 (graphOn f T) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hα0.le, mul_one_div_cancel hα0.ne',
        ENNReal.ofReal_one, one_mul]
    rw [hlhs] at hα_mul
    have hφ_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
      parabolicHausdorffDim_ne_top hα0 _
    have h1_top : parabolicHausdorffDim d 1 (graphOn f T) ≠ ⊤ :=
      parabolicHausdorffDim_ne_top zero_lt_one _
    have hgen := (general_upper_bound_hausdorff_le_one hα0 hα1 (graphOn f T)).2
    rw [← parabolicHausdorffDim_one_eq_dimH] at hgen
    have hd_le : (d : ℝ) ≤ α * (parabolicHausdorffDim d α (graphOn f T)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_top) hge
      rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le] at h
    have hreal : α * (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
        (parabolicHausdorffDim d 1 (graphOn f T)).toReal := by
      rcases eq_or_lt_of_le hα1 with rfl | hαlt
      · simp
      · have hdiff : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα1) hα0.le
        have hid : (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d -
            α * (parabolicHausdorffDim d α (graphOn f T)).toReal =
            ((1 - α) / α) * (α * (parabolicHausdorffDim d α (graphOn f T)).toReal - d) := by
          field_simp [hα0.ne']; ring
        have hnonneg : 0 ≤ ((1 - α) / α) *
            (α * (parabolicHausdorffDim d α (graphOn f T)).toReal - d) :=
          mul_nonneg hdiff (sub_nonneg.mpr hd_le)
        linarith
    rw [← ENNReal.ofReal_toReal h1_top, ← ENNReal.ofReal_toReal hφ_top,
      ← ENNReal.ofReal_mul hα0.le]
    exact ENNReal.ofReal_le_ofReal hreal

/-- **Improved graph dimension lower bound** (`α ∈ (0, 1]`): for any Borel set `T ⊆ [0, ∞)` and
any Borel measurable function `f : ℝ → ℝ^d`,
`max (α * φ_α) (φ_α + (1 - 1 / α) * d) ≤ φ_1`, where
`φ_α = (parabolicHausdorffDim d α (graphOn f T)).toReal`. -/
theorem cor_improvement_upper_bound {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    max (α * (parabolicHausdorffDim d α (graphOn f T)).toReal)
        ((parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d) ≤
      (parabolicHausdorffDim d 1 (graphOn f T)).toReal := by
  refine max_le ?_ ?_
  · have hφ_top : parabolicHausdorffDim d α (graphOn f T) ≠ ⊤ :=
      parabolicHausdorffDim_ne_top hα0 _
    have h1_top : parabolicHausdorffDim d 1 (graphOn f T) ≠ ⊤ :=
      parabolicHausdorffDim_ne_top zero_lt_one _
    have h := ENNReal.toReal_mono h1_top
      (cor_improvement_upper_bound_ennreal hα0 hα1 hf hT hT0)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le] at h
  · have hgen := (general_upper_bound_hausdorff_le_one hα0 hα1 (graphOn f T)).2
    rwa [← parabolicHausdorffDim_one_eq_dimH] at hgen

/-- **Repaired sharp a priori upper bound (`eq:estimates_3`)**: for `α ∈ (0, 1]`, Borel
`T ⊆ [0, ∞)`, and Borel measurable `f : ℝ → ℝ^d`,
`φ_α ≤ min ((1 / α) * φ_1) (min (φ_1 + (1 / α - 1) * d) (d / α + 1))`. -/
theorem thm_estimates_ph_alpha_eq3 {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
    (parabolicHausdorffDim d α (graphOn f T)).toReal ≤
      min ((1 / α) * (parabolicHausdorffDim d 1 (graphOn f T)).toReal)
        (min ((parabolicHausdorffDim d 1 (graphOn f T)).toReal + (1 / α - 1) * d)
          ((d : ℝ) / α + 1)) :=
  toReal_parabolicHausdorffDim_graphOn_le_of_mul_le hα0 hα1 f T
    ((cor_improvement_upper_bound hα0 hα1 hf hT hT0).trans' (le_max_left _ _))

/-! ### Exact Parabolic Graph Dimension and Classical Range Dimension of `X` -/

/-- **Parabolic Hausdorff dimension of the graph of an isotropic `α`-stable Lévy process**:
for `d ≥ 1` (`[NeZero d]`), `α ∈ (0, 2]`, and any Borel set `T ⊆ [0, ∞)`, almost surely
`parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T) = ENNReal.ofReal (max α 1) * dimH T`. -/
theorem thm_parabolic_dim_graph_stable_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {T : Set ℝ} (hT : MeasurableSet T)
    (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T) =
      ENNReal.ofReal (max α 1) * dimH T := by
  let f0 : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hconst : parabolicHausdorffDim d α (graphOn f0 T) =
      ENNReal.ofReal (max α 1) * dimH T :=
    cor_parabolicHausdorffDim_const_eq hX.alpha_pos T 0
  have hup_ae : ∀ᵐ ω ∂P,
      parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T) ≤
        ENNReal.ofReal (max α 1) * dimH T := by
    filter_upwards [ae_parabolicHausdorffDim_graphOn_add_le hX f0 hT0] with ω hω
    simpa [f0, hconst] using hω
  rcases le_or_gt α 1 with hα1 | hα1
  · filter_upwards [hup_ae,
      thm_main_graph_hausdorff_ennreal_of_le_one hX hα1 measurable_const hT hT0]
      with ω hup hgraph
    refine le_antisymm hup ?_
    have hdim1 : parabolicHausdorffDim d 1 (graphOn f0 T) = dimH T := by
      simpa using cor_parabolicHausdorffDim_const_eq_of_le_one zero_lt_one le_rfl T
        (0 : EuclideanSpace ℝ (Fin d))
    have hgraph0 : dimH (graphOn (fun t ↦ X t ω) T) = dimH T := by
      rw [show (fun t ↦ X t ω) = fun t ↦ X t ω + f0 t from funext fun t ↦ (add_zero _).symm,
        hgraph, hdim1]
    rw [max_eq_right hα1, ENNReal.ofReal_one, one_mul, ← hgraph0]
    exact dimH_le_parabolicHausdorffDim d α _
  · have hα_ge1 : 1 ≤ α := hα1.le
    have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
    filter_upwards [hup_ae,
      thm_main_graph_hausdorff_of_one_le hX hα_ge1 measurable_const hT hT0]
      with ω hup hgraph
    have hψ_top : parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T) ≠ ⊤ :=
      parabolicHausdorffDim_ne_top hX.alpha_pos _
    have hrhs_top : ENNReal.ofReal (max α 1) * dimH T ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_top
    rw [← ENNReal.ofReal_toReal hψ_top, ← ENNReal.ofReal_toReal hrhs_top]
    have hup_r : (parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T)).toReal ≤
        α * (dimH T).toReal := by
      have h := ENNReal.toReal_mono hrhs_top hup
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_of_le_right zero_le_one),
        max_eq_left hα_ge1] at h
    have hφ_r : (parabolicHausdorffDim d α (graphOn f0 T)).toReal = α * (dimH T).toReal := by
      simpa [max_eq_left hα_ge1] using
        cor_parabolicHausdorffDim_const_eq_toReal hX.alpha_pos T (0 : EuclideanSpace ℝ (Fin d))
    have hgraph_r : (dimH (graphOn (fun t ↦ X t ω) T)).toReal =
        min (α * (dimH T).toReal) ((dimH T).toReal + (1 - 1 / α) * d) := by
      have h1 : (1 / α) * (α * (dimH T).toReal) + (1 - 1 / α) * d =
          (dimH T).toReal + (1 - 1 / α) * d := by
        field_simp [hX.alpha_pos.ne']
      rw [show (fun t ↦ X t ω) = fun t ↦ X t ω + f0 t from funext fun t ↦ (add_zero _).symm,
        hgraph, hφ_r, h1]
    have hgen := (general_upper_bound_hausdorff_one_le hα_ge1
      (graphOn (fun t ↦ X t ω) T)).1
    have hle_ψ : α * (dimH T).toReal ≤
        (parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T)).toReal := by
      rcases le_total (α * (dimH T).toReal) d with hle | hge
      · have hmin : min (α * (dimH T).toReal) ((dimH T).toReal + (1 - 1 / α) * d) =
            α * (dimH T).toReal := by
          refine min_eq_left ?_
          have hid : (dimH T).toReal + (1 - 1 / α) * d - α * (dimH T).toReal =
              (1 - 1 / α) * (d - α * (dimH T).toReal) := by
            field_simp [hX.alpha_pos.ne']; ring
          have hsub : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hα_ge1 hX.alpha_pos.le)
          linarith [mul_nonneg hsub (sub_nonneg.mpr hle)]
        rw [hgraph_r, hmin] at hgen
        exact hgen.trans (min_le_left _ _)
      · have hmin : min (α * (dimH T).toReal) ((dimH T).toReal + (1 - 1 / α) * d) =
            (dimH T).toReal + (1 - 1 / α) * d := by
          refine min_eq_right ?_
          have hid : α * (dimH T).toReal - ((dimH T).toReal + (1 - 1 / α) * d) =
              (1 - 1 / α) * (α * (dimH T).toReal - d) := by
            field_simp [hX.alpha_pos.ne']; ring
          have hsub : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hα_ge1 hX.alpha_pos.le)
          linarith [mul_nonneg hsub (sub_nonneg.mpr hge)]
        rw [hgraph_r, hmin] at hgen
        have hcomp := hgen.trans (min_le_right _ _)
        have hmul : (dimH T).toReal ≤
            (1 / α) * (parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T)).toReal := by
          linarith
        have hmul2 := mul_le_mul_of_nonneg_left hmul hX.alpha_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hX.alpha_pos.ne', one_mul] at hmul2
    have hreal_rhs : (ENNReal.ofReal (max α 1) * dimH T).toReal = α * (dimH T).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_of_le_right zero_le_one),
        max_eq_left hα_ge1]
    exact congrArg ENNReal.ofReal (le_antisymm (hreal_rhs ▸ hup_r) (hreal_rhs ▸ hle_ψ))

/-- Real-valued exact parabolic Hausdorff dimension of the graph of an isotropic `α`-stable Lévy
process (`[NeZero d]`, `α ∈ (0, 2]`): almost surely
`(parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T)).toReal = max α 1 * (dimH T).toReal`. -/
theorem thm_parabolic_dim_graph_stable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {T : Set ℝ} (hT : MeasurableSet T)
    (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω) T)).toReal =
      max α 1 * (dimH T).toReal := by
  filter_upwards [thm_parabolic_dim_graph_stable_ennreal hX hT hT0] with ω hω
  rw [hω, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_of_le_right zero_le_one)]

/-- **Blumenthal–Getoor / Meerschaert–Xiao range dimension corollary**: for any Borel set
`T ⊆ [0, ∞)` and any isotropic `α`-stable Lévy process `X` in `EuclideanSpace ℝ (Fin d)`
(`α ∈ (0, 2]`), almost surely `dimH (rangeOn (fun t ↦ X t ω) T) = (ENNReal.ofReal α * dimH T) ⊓ d`.
-/
theorem cor_dim_range_stable_ennreal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {T : Set ℝ} (hT : MeasurableSet T)
    (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (rangeOn (fun t ↦ X t ω) T) =
      (ENNReal.ofReal α * dimH T) ⊓ (d : ℝ≥0∞) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ae_of_all P fun ω ↦ by
      rw [Nat.cast_zero, min_eq_right zero_le]
      exact le_antisymm ((dimH_rangeOn_le_dim 0 (fun t ↦ X t ω) T).trans_eq Nat.cast_zero)
        zero_le
  have : NeZero d := ⟨hd⟩
  let f0 : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hconst : parabolicHausdorffDim d α (graphOn f0 T) =
      ENNReal.ofReal (max α 1) * dimH T :=
    cor_parabolicHausdorffDim_const_eq hX.alpha_pos T 0
  have hprod : ENNReal.ofReal (min α 1) * ENNReal.ofReal (max α 1) = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_mul (le_min hX.alpha_pos.le zero_le_one), min_mul_max, mul_one]
  filter_upwards [thm_main_range_ennreal hX measurable_const hT hT0] with ω hω
  rw [show (fun t ↦ X t ω) = fun t ↦ X t ω + f0 t from funext fun t ↦ (add_zero _).symm,
    hω, hconst, ← mul_assoc, hprod]

/-- Real-valued Blumenthal–Getoor / Meerschaert–Xiao range dimension corollary (`α ∈ (0, 2]`):
almost surely `(dimH (rangeOn (fun t ↦ X t ω) T)).toReal = min (α * (dimH T).toReal) d`. -/
theorem cor_dim_range_stable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {T : Set ℝ} (hT : MeasurableSet T)
    (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ X t ω) T)).toReal =
      min (α * (dimH T).toReal) d := by
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  have hmul_top : ENNReal.ofReal α * dimH T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_top
  filter_upwards [cor_dim_range_stable_ennreal hX hT hT0] with ω hω
  rw [hω, ENNReal.toReal_inf hmul_top (ENNReal.natCast_ne_top d),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hX.alpha_pos.le, ENNReal.toReal_natCast]

/-! ### Brownian Motion with Hölder Drift (`α = 2`) and Regime 1 Counterexample -/

/-- Repaired graph Hausdorff dimension upper bounds for any `2`-stable isotropic Lévy process
(Brownian motion) `B` plus a `β`-Hölder drift `f` over any `T ⊆ [0, ∞)` (`[NeZero d]`):
- for `β ≤ min ((dimH T).toReal / d) (1 / 2)`:
  `(dimH (graphOn (B · + f) T)).toReal ≤ (dimH T).toReal + d * (1 - β)` (which also covers the
  paper's second regime `dimH T - 1 / 2 ≤ β ≤ min ((dimH T) / d) (1 / 2)` and corrects the
  false `d + 1 / 2` cap of Regime 1);
- for `(dimH T).toReal / d ≤ β ≤ 1 / 2`:
  `(dimH (graphOn (B · + f) T)).toReal ≤ (dimH T).toReal / β`;
- for `1 / 2 ≤ β ≤ 1`:
  `(dimH (graphOn (B · + f) T)).toReal ≤ min (2 * (dimH T).toReal) ((dimH T).toReal + d / 2)`. -/
theorem cor_brownian_graph_upper_bound_of_stable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {C_B : ℝ}
    (hB : IsIsotropicStableLevyProcess P B 2 C_B) {C β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) (hT0 : T ⊆ Ici 0) :
    ((β : ℝ) ≤ min ((dimH T).toReal / d) (1 / 2) → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤ (dimH T).toReal + d * (1 - (β : ℝ))) ∧
    (((dimH T).toReal / d ≤ (β : ℝ) ∧ (β : ℝ) ≤ 1 / 2) → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤ (dimH T).toReal / (β : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ (β : ℝ) → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤
        min (2 * (dimH T).toReal) ((dimH T).toReal + (d : ℝ) / 2)) := by
  have hae := cor_graph_upper_bound_of_one_le hB one_le_two f hT0
  refine ⟨fun hlow ↦ ?_, fun ⟨hge, hle⟩ ↦ ?_, fun hhigh ↦ ?_⟩
  · have hφ2 := toReal_parabolicHausdorffDim_two_graphOn_holder_le_low hβ0 hf hlow
    have hbd : (parabolicHausdorffDim d 2 (graphOn f T)).toReal ≤
        2 * (dimH T).toReal + d * (1 - 2 * (β : ℝ)) := hφ2.trans (min_le_left _ _)
    filter_upwards [hae] with ω hω
    calc (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal
        ≤ (1 / 2 : ℝ) * (parabolicHausdorffDim d 2 (graphOn f T)).toReal +
            (1 - 1 / 2 : ℝ) * d := hω.trans (min_le_right _ _)
      _ ≤ (1 / 2 : ℝ) * (2 * (dimH T).toReal + d * (1 - 2 * (β : ℝ))) +
            (1 - 1 / 2 : ℝ) * d := by gcongr
      _ = (dimH T).toReal + d * (1 - (β : ℝ)) := by ring
  · have hφ2 := toReal_parabolicHausdorffDim_two_graphOn_holder_le_mid hβ0 hf hge hle
    filter_upwards [hae] with ω hω
    exact hω.trans ((min_le_left _ _).trans hφ2)
  · have hφ2 := toReal_parabolicHausdorffDim_two_graphOn_holder_le_high hβ0 hβ1 hf hhigh
    filter_upwards [hae] with ω hω
    have hle1 : (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤ 2 * (dimH T).toReal :=
      hω.trans ((min_le_left _ _).trans hφ2)
    have hle2 : (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤
        (dimH T).toReal + (d : ℝ) / 2 := by
      calc (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal
          ≤ (1 / 2 : ℝ) * (parabolicHausdorffDim d 2 (graphOn f T)).toReal +
              (1 - 1 / 2 : ℝ) * d := hω.trans (min_le_right _ _)
        _ ≤ (1 / 2 : ℝ) * (2 * (dimH T).toReal) + (1 - 1 / 2 : ℝ) * d := by gcongr
        _ = (dimH T).toReal + (d : ℝ) / 2 := by ring
    exact le_min hle1 hle2

/-- Range Hausdorff dimension upper bounds for any `2`-stable isotropic Lévy process (Brownian
motion) `B` plus a `β`-Hölder drift `f` over any `T ⊆ [0, ∞)` (`[NeZero d]`):
- for `(dimH T).toReal / d ≤ β ≤ 1 / 2`:
  `(dimH (rangeOn (B · + f) T)).toReal ≤ (dimH T).toReal / β`;
- for `1 / 2 ≤ β ≤ 1`: `(dimH (rangeOn (B · + f) T)).toReal ≤ min (2 * (dimH T).toReal) d`;
- in all cases: `(dimH (rangeOn (B · + f) T)).toReal ≤ d`. -/
theorem cor_brownian_range_upper_bound_of_stable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {C_B : ℝ}
    (hB : IsIsotropicStableLevyProcess P B 2 C_B) {C β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ1 : (β : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    (hf : HolderOnWith C β f T) (hT0 : T ⊆ Ici 0) :
    (((dimH T).toReal / d ≤ (β : ℝ) ∧ (β : ℝ) ≤ 1 / 2) → ∀ᵐ ω ∂P,
      (dimH (rangeOn (fun t ↦ B t ω + f t) T)).toReal ≤ (dimH T).toReal / (β : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ (β : ℝ) → ∀ᵐ ω ∂P,
      (dimH (rangeOn (fun t ↦ B t ω + f t) T)).toReal ≤ min (2 * (dimH T).toReal) d) ∧
    (∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ B t ω + f t) T)).toReal ≤ d) := by
  have hae := thm_range_upper_bound_toReal_one_le hB one_le_two f hT0
  refine ⟨fun ⟨hge, hle⟩ ↦ ?_, fun hhigh ↦ ?_, ?_⟩
  · have hφ2 := toReal_parabolicHausdorffDim_two_graphOn_holder_le_mid hβ0 hf hge hle
    filter_upwards [hae] with ω hω
    exact hω.trans ((min_le_left _ _).trans hφ2)
  · have hφ2 := toReal_parabolicHausdorffDim_two_graphOn_holder_le_high hβ0 hβ1 hf hhigh
    filter_upwards [hae] with ω hω
    exact hω.trans (min_le_min_right _ hφ2)
  · filter_upwards [hae] with ω hω
    exact hω.trans (min_le_right _ _)

/-- Direct formulation of `cor:B+f_Upper_Bounds` for `d`-dimensional standard Brownian motion
(`IsIndepBrownian W P` with continuous zero-started coordinates) plus a `β`-Hölder drift `f`. -/
theorem cor_brownian_add_holder_upper_bounds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hmeas : ∀ i (t : ℝ≥0), Measurable (W i t)) (hcont : ∀ i ω, Continuous (fun t ↦ W i t ω))
    (hzero : ∀ i ω, W i 0 ω = 0) {C β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) ≤ 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ} (hf : HolderOnWith C β f T)
    (hT0 : T ⊆ Ici 0) :
    let B : ℝ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ WithLp.toLp 2 fun i ↦ W i (Real.toNNReal t) ω
    (((β : ℝ) ≤ min ((dimH T).toReal / d) (1 / 2) → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤ (dimH T).toReal + d * (1 - (β : ℝ))) ∧
    (((dimH T).toReal / d ≤ (β : ℝ) ∧ (β : ℝ) ≤ 1 / 2) → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤ (dimH T).toReal / (β : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ (β : ℝ) → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ B t ω + f t) T)).toReal ≤
        min (2 * (dimH T).toReal) ((dimH T).toReal + (d : ℝ) / 2))) ∧
    ((((dimH T).toReal / d ≤ (β : ℝ) ∧ (β : ℝ) ≤ 1 / 2) → ∀ᵐ ω ∂P,
      (dimH (rangeOn (fun t ↦ B t ω + f t) T)).toReal ≤ (dimH T).toReal / (β : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ (β : ℝ) → ∀ᵐ ω ∂P,
      (dimH (rangeOn (fun t ↦ B t ω + f t) T)).toReal ≤ min (2 * (dimH T).toReal) d) ∧
    (∀ᵐ ω ∂P, (dimH (rangeOn (fun t ↦ B t ω + f t) T)).toReal ≤ d)) := by
  have hB := hW.isIsotropicStableLevyProcess hmeas hcont hzero
  exact ⟨cor_brownian_graph_upper_bound_of_stable hB hβ0 hβ1 hf hT0,
    cor_brownian_range_upper_bound_of_stable hB hβ0 hβ1 hf hT0⟩

/-- **Brownian Regime 1 erratum counterexample**: for 1D standard Brownian motion
`B t ω = WithLp.toLp 2 (fun i ↦ piGluedWienerProcess (Fin 1) i t.toNNReal ω)` under
`piGluedWienerMeasure (Fin 1)`, `T = Icc 0 1`, and the `(2 / 9)`-Hölder drift
`errataHolderDrift`, all hypotheses of Regime 1 in `cor:B+f_Upper_Bounds` hold (`dimH T = 1`,
`2 / 9 ≤ min (1 / 1) (min (1 / 2) (1 - 1 / 2))`), yet almost surely
`5 / 3 ≤ (dimH (graphOn (B · ω + errataHolderDrift) (Icc 0 1))).toReal`, strictly exceeding the
paper's claimed `d + 1 / 2 = 3 / 2`. -/
theorem errata_refute_brownian_cap_errataHolderDrift :
    let B := fun t ω ↦ WithLp.toLp 2 fun i ↦ piGluedWienerProcess (Fin 1) i (Real.toNNReal t) ω
    MeasurableSet (Icc (0 : ℝ) 1) ∧ Icc (0 : ℝ) 1 ⊆ Ici 0 ∧
      HolderOnWith 4 (2 / 9 : ℝ≥0) errataHolderDrift (Icc 0 1) ∧
      ((2 / 9 : ℝ) ≤ min ((dimH (Icc (0 : ℝ) 1)).toReal / (1 : ℕ))
        (min (1 / 2 : ℝ) ((dimH (Icc (0 : ℝ) 1)).toReal - 1 / 2))) ∧
      ∀ᵐ ω ∂piGluedWienerMeasure (Fin 1),
        (5 : ℝ) / 3 ≤ (dimH (graphOn (fun t ↦ B t ω + errataHolderDrift t) (Icc 0 1))).toReal ∧
        (1 : ℝ) + 1 / 2 <
          (dimH (graphOn (fun t ↦ B t ω + errataHolderDrift t) (Icc 0 1))).toReal := by
  intro B
  have hdimT : (dimH (Icc (0 : ℝ) 1)).toReal = 1 := by
    have h1 : dimH (Icc (0 : ℝ) 1) = 1 := by
      rw [Real.dimH_of_nonempty_interior
          (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩),
        Module.finrank_self, Nat.cast_one]
    rw [h1, ENNReal.toReal_one]
  have hB := isIsotropicStableLevyProcess_piGluedWienerProcess 1
  have hT : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hT0 : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hmain := thm_main_graph_hausdorff_of_one_le hB one_le_two
    measurable_errataHolderDrift hT hT0
  have hφ2 := seven_thirds_le_parabolicHausdorffDim_two_errataHolderDrift
  refine ⟨hT, hT0, holderWith_errataHolderDrift.holderOnWith (Icc 0 1), ?_, ?_⟩
  · rw [hdimT]; norm_num
  · filter_upwards [hmain] with ω hω
    have h53 : (5 : ℝ) / 3 ≤
        min (parabolicHausdorffDim 1 2 (graphOn errataHolderDrift (Icc 0 1))).toReal
          ((1 / 2 : ℝ) * (parabolicHausdorffDim 1 2 (graphOn errataHolderDrift (Icc 0 1))).toReal +
            (1 - 1 / 2 : ℝ) * (1 : ℕ)) :=
      le_min (by linarith) (by norm_num; linarith)
    have hge : (5 : ℝ) / 3 ≤
        (dimH (graphOn (fun t ↦ B t ω + errataHolderDrift t) (Icc 0 1))).toReal := by
      rw [hω]; exact h53
    exact ⟨hge, by linarith⟩

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity check on `canonicalStableProcess d α` (`[NeZero d]`, `α ∈ (0, 2]`) with the
unbounded linear drift `f t = EuclideanSpace.single 0 t` over `T = Ici 0`, confirming that all
hypotheses of `thm_main_graph_hausdorff` and `thm_main_range` are jointly satisfied on a genuine
probability space. -/
theorem canonicalStableProcess_mainResults_witness (d : ℕ) [NeZero d] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ EuclideanSpace.single ⟨0, NeZero.pos d⟩ t
    IsProbabilityMeasure (stablePathMeasure d α 0) ∧
    ((α ≤ 1 → ∀ᵐ ω ∂(stablePathMeasure d α 0),
      (dimH (graphOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Ici 0))).toReal =
        (parabolicHausdorffDim d 1 (graphOn f (Ici 0))).toReal) ∧
    (1 ≤ α → ∀ᵐ ω ∂(stablePathMeasure d α 0),
      (dimH (graphOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Ici 0))).toReal =
        min (parabolicHausdorffDim d α (graphOn f (Ici 0))).toReal
          ((1 / α) * (parabolicHausdorffDim d α (graphOn f (Ici 0))).toReal +
            (1 - 1 / α) * d))) ∧
    ((α ≤ 1 → ∀ᵐ ω ∂(stablePathMeasure d α 0),
      (dimH (rangeOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Ici 0))).toReal =
        min (α * (parabolicHausdorffDim d α (graphOn f (Ici 0))).toReal) d) ∧
    (1 ≤ α → ∀ᵐ ω ∂(stablePathMeasure d α 0),
      (dimH (rangeOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Ici 0))).toReal =
        min (parabolicHausdorffDim d α (graphOn f (Ici 0))).toReal d)) := by
  intro f
  have hX := isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0 hα2
  have hsingle : f = fun t : ℝ ↦ t • EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ) := by
    ext t i
    by_cases hi : i = ⟨0, NeZero.pos d⟩ <;> simp [f, hi]
  have hf : Measurable f := by
    rw [hsingle]
    exact (continuous_id.smul continuous_const).measurable
  refine ⟨hX.isLevyProcess.isProbabilityMeasure,
    thm_main_graph_hausdorff hX hf measurableSet_Ici Subset.rfl,
    thm_main_range hX hf measurableSet_Ici Subset.rfl⟩

end Papers.arxiv_2312_13800
