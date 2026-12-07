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

public import PaperLib.MeasureTheory.Geometric.ParabolicHausdorff.Basic
public import PaperLib.MeasureTheory.Geometric.ParabolicHausdorff.Comparison
public import PaperLib.Probability.LevyProcess.IsotropicStable.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Foundations and Parabolic Hausdorff Dimension Identities (`arXiv:2312.13800`, Section 2)

This module defines the graph `graphOn f T` and range `rangeOn f T` of a function
`f : ℝ → EuclideanSpace ℝ (Fin d)` over a time set `T : Set ℝ` in the canonical
spacetime carrier `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, proves Borel and Suslin
analyticity and projection dimension bounds for `graphOn` and `rangeOn`, and formalizes
Section 2 of Kern–Pleschberger (`arXiv:2312.13800v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_13800.graphOn`, `Papers.arxiv_2312_13800.rangeOn`: spacetime graph and
  spatial range of `f` over a time set `T`, with Suslin analyticity and projection bounds.
- `Papers.arxiv_2312_13800.prop_parabolicHausdorffContent_peresSousiContent_bounds`,
  `Papers.arxiv_2312_13800.prop_parabolicHausdorffDim_eq_div_peresSousiDim`,
  `Papers.arxiv_2312_13800.prop_parabolicHausdorffDim_alpha_eq_div_peresSousiDim`: two-sided
  comparability of parabolic and Peres–Sousi contents and exact scaling identity
  `parabolicHausdorffDim d (1 / H) A = peresSousiDim d H A / ENNReal.ofReal H`.
- `Papers.arxiv_2312_13800.parabolicHausdorffDim_iUnion_countable`: countable union stability of
  `parabolicHausdorffDim`.
- `Papers.arxiv_2312_13800.dimH_le_min_parabolicHausdorffDim_of_le_one`,
  `Papers.arxiv_2312_13800.dimH_le_min_parabolicHausdorffDim_of_one_le`,
  `Papers.arxiv_2312_13800.general_upper_bound_hausdorff_le_one`,
  `Papers.arxiv_2312_13800.general_upper_bound_hausdorff_one_le`: a priori upper and lower bounds
  relating Euclidean `dimH` and `parabolicHausdorffDim` across `α ∈ (0, 1]` and `α ∈ [1, ∞)`.

## Source correspondence

- `\label{def:parabolic_measure}`, `\label{eq:1/alpha}`:
  `MeasureTheory.alphaParabolicCylinder`, `MeasureTheory.IsAlphaParabolicCylinder`,
  `MeasureTheory.parabolicHausdorffMeasure`, `MeasureTheory.parabolicHausdorffDim`,
  `MeasureTheory.parabolicHausdorffDim_one_eq_dimH`, `MeasureTheory.peresSousiContent`,
  `MeasureTheory.peresSousiDim`.
- `\label{pro:P2=2P}`, `\label{eq:PAlpha_PAlphaH}`:
  `Papers.arxiv_2312_13800.prop_parabolicHausdorffContent_peresSousiContent_bounds`,
  `Papers.arxiv_2312_13800.prop_parabolicHausdorffDim_eq_div_peresSousiDim`,
  `Papers.arxiv_2312_13800.prop_parabolicHausdorffDim_alpha_eq_div_peresSousiDim`.
- `\label{prop:Countable_Stability}`:
  `Papers.arxiv_2312_13800.parabolicHausdorffDim_iUnion_countable`.
- `\label{le:General_Upper_Bound_Hausdorff}`:
  `Papers.arxiv_2312_13800.dimH_le_min_parabolicHausdorffDim_of_le_one`,
  `Papers.arxiv_2312_13800.dimH_le_min_parabolicHausdorffDim_of_one_le`,
  `Papers.arxiv_2312_13800.general_upper_bound_hausdorff_le_one`,
  `Papers.arxiv_2312_13800.general_upper_bound_hausdorff_one_le`.

## Formalization Notes

None (for `α > 1`, the ambient spatial dimension `d ≥ 1` (`[NeZero d]`) is required so that
`α`-parabolic cylinders have non-degenerate spatial coordinates of side length `c^{1/α}`).
-/

public section

namespace Papers.arxiv_2312_13800

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Graphs and Ranges over Time Sets -/

/-- The graph `𝒢_T(f) = {(t, f t) : t ∈ T}` embedded in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`.
-/
def graphOn {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  (fun t ↦ WithLp.toLp 2 (t, f t)) '' T

@[simp]
theorem mem_graphOn_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ graphOn f T ↔ p.fst ∈ T ∧ f p.fst = p.snd := by
  simp only [graphOn, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  · rintro ⟨ht, hsnd⟩
    refine ⟨p.fst, ht, ?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl hsnd

@[simp]
theorem graphOn_empty {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    graphOn f ∅ = ∅ :=
  image_empty _

theorem graphOn_mono {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) {S T : Set ℝ} (hST : S ⊆ T) :
    graphOn f S ⊆ graphOn f T :=
  image_mono hST

theorem graphOn_iUnion {d : ℕ} {ι : Sort*} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ι → Set ℝ) :
    graphOn f (⋃ i, T i) = ⋃ i, graphOn f (T i) :=
  image_iUnion

theorem graphOn_zero_eq_image_const {d : ℕ} (T : Set ℝ) :
    graphOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) T =
      (fun t : ℝ ↦ WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin d)))) '' T := by
  ext p
  simp [graphOn]

/-- The range `ℛ_T(f) = {f t : t ∈ T}` in `EuclideanSpace ℝ (Fin d)`. -/
def rangeOn {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  f '' T

@[simp]
theorem mem_rangeOn_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {T : Set ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ rangeOn f T ↔ ∃ t ∈ T, f t = x :=
  Iff.rfl

@[simp]
theorem rangeOn_empty {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    rangeOn f ∅ = ∅ :=
  image_empty _

theorem rangeOn_mono {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) {S T : Set ℝ} (hST : S ⊆ T) :
    rangeOn f S ⊆ rangeOn f T :=
  image_mono hST

theorem rangeOn_iUnion {d : ℕ} {ι : Sort*} (f : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ι → Set ℝ) :
    rangeOn f (⋃ i, T i) = ⋃ i, rangeOn f (T i) :=
  image_iUnion

theorem rangeOn_eq_snd_image_graphOn {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    rangeOn f T = WithLp.snd '' graphOn f T := by
  ext x
  simp only [rangeOn, graphOn, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨WithLp.toLp 2 (t, f t), ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

/-! ### Analyticity, Compactness, and Projection Dimension Bounds -/

/-- The graph of a Borel measurable function over a Borel measurable time set is analytic
(Suslin) in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
theorem analyticSet_graphOn_of_measurable {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) :
    AnalyticSet (graphOn f T) := by
  have hmeas : Measurable (fun t : ℝ ↦ WithLp.toLp 2 (t, f t)) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).measurable.comp
      (measurable_id.prodMk hf)
  exact hT.analyticSet_image hmeas

/-- The range of a Borel measurable function over a Borel measurable time set is analytic
(Suslin) in `EuclideanSpace ℝ (Fin d)`. -/
theorem analyticSet_rangeOn_of_measurable {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) :
    AnalyticSet (rangeOn f T) :=
  hT.analyticSet_image hf

/-- The graph of a continuous function on a compact time set is compact. -/
theorem isCompact_graphOn_of_continuousOn {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set ℝ} (hT : IsCompact T) (hf : ContinuousOn f T) :
    IsCompact (graphOn f T) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ WithLp.toLp 2 (t, f t)) T :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).comp_continuousOn
      (continuousOn_id.prodMk hf)
  exact hT.image_of_continuousOn hcont

/-- The range of a continuous function on a compact time set is compact. -/
theorem isCompact_rangeOn_of_continuousOn {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {T : Set ℝ} (hT : IsCompact T) (hf : ContinuousOn f T) :
    IsCompact (rangeOn f T) :=
  hT.image_of_continuousOn hf

/-- The spatial projection `WithLp.snd` is `1`-Lipschitz, so
`dimH (rangeOn f T) ≤ dimH (graphOn f T)`. -/
theorem dimH_rangeOn_le_dimH_graphOn {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    dimH (rangeOn f T) ≤ dimH (graphOn f T) := by
  have hlip : LipschitzWith 1
      (WithLp.snd : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [NNReal.coe_one, one_mul, WithLp.prod_dist_eq_of_L2]
      exact (Real.sqrt_sq (@dist_nonneg _ _ p.snd q.snd)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  rw [rangeOn_eq_snd_image_graphOn]
  exact hlip.dimH_image_le (graphOn f T)

/-- Ambient dimension bound `dimH (rangeOn f T) ≤ d`. -/
theorem dimH_rangeOn_le_dim (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    dimH (rangeOn f T) ≤ (d : ℝ≥0∞) :=
  (dimH_mono (subset_univ _)).trans_eq
    (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin])

/-- Ambient space-time dimension bound `dimH (graphOn f T) ≤ 1 + d`. -/
theorem dimH_graphOn_le_one_add_dim (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d)) (T : Set ℝ) :
    dimH (graphOn f T) ≤ (1 + d : ℝ≥0∞) := by
  have h := dimH_le_one_add_spacetime d (graphOn f T)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-! ### Path Analyticity for Isotropic Stable Lévy Processes -/

/-- If `X` is an isotropic `α`-stable Lévy process, `T ⊆ [0, ∞)` is Borel measurable, and
`f : ℝ → EuclideanSpace ℝ (Fin d)` is Borel measurable, then for every sample `ω`,
`graphOn (fun t ↦ X t ω + f t) T` is an analytic (Suslin) set. -/
theorem analyticSet_graphOn_add_path {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) (ω : Ω) :
    AnalyticSet (graphOn (fun t ↦ X t ω + f t) T) := by
  have heq : graphOn (fun t ↦ X t ω + f t) T =
      graphOn (fun t ↦ X (max t 0) ω + f t) T := by
    ext p
    simp only [mem_graphOn_iff]
    exact ⟨fun ⟨ht, hsnd⟩ ↦ ⟨ht, by rw [max_eq_left (hT0 ht)]; exact hsnd⟩,
      fun ⟨ht, hsnd⟩ ↦ ⟨ht, by rwa [max_eq_left (hT0 ht)] at hsnd⟩⟩
  rw [heq]
  exact analyticSet_graphOn_of_measurable ((hX.measurable_path ω).add hf) hT

/-- Under the hypotheses of `analyticSet_graphOn_add_path`, `rangeOn (fun t ↦ X t ω + f t) T` is
an analytic (Suslin) set for every sample `ω`. -/
theorem analyticSet_rangeOn_add_path {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) (ω : Ω) :
    AnalyticSet (rangeOn (fun t ↦ X t ω + f t) T) := by
  rw [rangeOn_eq_snd_image_graphOn]
  exact (analyticSet_graphOn_add_path hX hf hT hT0 ω).image_of_continuous
    (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin d)))

/-! ### Parabolic Hausdorff Content Scaling, Countable Stability, and Dimension Bounds -/

/-- Two-sided comparability between Peres–Sousi `H`-parabolic Hausdorff content and
`(1 / H)`-parabolic Hausdorff content for `H ∈ (0, 1]` and `d ≥ 1` (`[NeZero d]`). -/
theorem prop_parabolicHausdorffContent_peresSousiContent_bounds {d : ℕ} [NeZero d]
    {H β : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (hβ : 0 ≤ β)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    peresSousiContent d H (H * β) A ≤ parabolicHausdorffContent d (1 / H) β A ∧
    parabolicHausdorffContent d (1 / H) β A ≤
      (ENNReal.ofReal √(1 + d)) ^ β * peresSousiContent d H (H * β) A :=
  ⟨peresSousiContent_le_parabolicHausdorffContent hβ A,
    parabolicHausdorffContent_le_mul_peresSousiContent hH0 hH1 hβ A⟩

/-- Scaling identity relating `(1 / H)`-parabolic Hausdorff dimension and Peres–Sousi
`H`-parabolic Hausdorff dimension for `H ∈ (0, 1]` and `d ≥ 1` (`[NeZero d]`):
`parabolicHausdorffDim d (1 / H) A = peresSousiDim d H A / ENNReal.ofReal H`. -/
theorem prop_parabolicHausdorffDim_eq_div_peresSousiDim {d : ℕ} [NeZero d] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d (1 / H) A = peresSousiDim d H A / ENNReal.ofReal H ∧
    (parabolicHausdorffDim d (1 / H) A).toReal = (peresSousiDim d H A).toReal / H := by
  have hdim : parabolicHausdorffDim d (1 / H) A = peresSousiDim d H A / ENNReal.ofReal H := by
    rw [parabolicHausdorffDim_eq_div_peresSousiDim hH0 hH1 A, one_div,
      ENNReal.ofReal_inv_of_pos hH0, mul_comm, ← div_eq_mul_inv]
  refine ⟨hdim, ?_⟩
  rw [hdim, ENNReal.toReal_div, ENNReal.toReal_ofReal hH0.le]

/-- Equivalent `α`-indexed form (`α = 1 / H ≥ 1`) of the Peres–Sousi parabolic Hausdorff dimension
scaling identity for `d ≥ 1` (`[NeZero d]`). -/
theorem prop_parabolicHausdorffDim_alpha_eq_div_peresSousiDim {d : ℕ} [NeZero d] {α : ℝ}
    (hα : 1 ≤ α) (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A = peresSousiDim d (1 / α) A / ENNReal.ofReal (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hH0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hH1 : 1 / α ≤ 1 := div_le_one_of_le₀ hα hα0.le
  simpa [one_div_one_div] using (prop_parabolicHausdorffDim_eq_div_peresSousiDim hH0 hH1 A).1

/-- Inclusion of `2`-parabolic cylinders `[t, t + r^2] × ∏ [x_i, x_i + r]` inside Euclidean
parabolic balls `{(s, y) : |s - t| ≤ r^2 ∧ dist y x ≤ √d * r}`. -/
theorem parabolicCylinder_two_subset_parabolicBall (d : ℕ) (t r : ℝ) (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    alphaParabolicCylinder d 2 t (r ^ 2) x ⊆
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        |p.fst - t| ≤ r ^ 2 ∧ dist p.snd x ≤ √d * r} := by
  intro p hp
  rw [mem_alphaParabolicCylinder_iff] at hp
  have hp1 : t ≤ p.fst ∧ p.fst ≤ t + r ^ 2 := hp.1
  have hp2 : ∀ j, x j ≤ p.snd j ∧ p.snd j ≤ x j + (r ^ 2) ^ ((1 : ℝ) / 2) := hp.2
  have hr2 : (r ^ 2) ^ ((1 : ℝ) / 2) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  refine ⟨abs_le.mpr ⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ?_⟩
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hr),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin d, dist (p.snd j) (x j) ^ 2
      ≤ ∑ _j : Fin d, r ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hdj : |p.snd j - x j| ≤ r := abs_le.mpr
          ⟨by linarith [(hp2 j).1], by linarith [(hp2 j).2, hr2]⟩
        rw [Real.dist_eq, sq_abs]
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hr])
    _ = (d : ℝ) * r ^ 2 := by simp

/-- Reverse inclusion of Euclidean parabolic balls `{p : |p.fst - t| ≤ r^2 ∧ dist p.snd x ≤ r}`
inside shifted `2`-parabolic cylinders of temporal length `(2 * r)^2`. -/
theorem parabolicBall_subset_parabolicCylinder_two (d : ℕ) (t r : ℝ) (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        |p.fst - t| ≤ r ^ 2 ∧ dist p.snd x ≤ r} ⊆
      alphaParabolicCylinder d 2 (t - r ^ 2) ((2 * r) ^ 2)
        (WithLp.toLp 2 fun j : Fin d ↦ x j - r) := by
  intro p ⟨ht, hx⟩
  rw [mem_alphaParabolicCylinder_iff]
  have ht' := abs_le.mp ht
  have hr2 : ((2 * r) ^ 2) ^ (1 / 2 : ℝ) = 2 * r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨⟨?_, ?_⟩, fun j ↦ ?_⟩
  · change t - r ^ 2 ≤ p.fst; linarith [ht'.1]
  · change p.fst ≤ t - r ^ 2 + (2 * r) ^ 2
    nlinarith [ht'.2, sq_nonneg r]
  · have hdj : |p.snd j - x j| ≤ r := by
      have h1 : |p.snd j - x j| ≤ ‖p.snd - x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.snd - x) j
      exact h1.trans (dist_eq_norm p.snd x ▸ hx)
    have hdj' := abs_le.mp hdj
    change x j - r ≤ p.snd j ∧ p.snd j ≤ x j - r + ((2 * r) ^ 2) ^ (1 / 2 : ℝ)
    rw [hr2]
    exact ⟨by linarith [hdj'.1], by linarith [hdj'.2]⟩

/-- Countable stability of `α`-parabolic Hausdorff dimension: the `α`-parabolic Hausdorff dimension
of a countable union equals the supremum of the `α`-parabolic Hausdorff dimensions of its pieces. -/
theorem parabolicHausdorffDim_iUnion_countable {d : ℕ} {α : ℝ}
    {ι : Sort*} [Countable ι] (A : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α (⋃ i, A i) = ⨆ i, parabolicHausdorffDim d α (A i) :=
  parabolicHausdorffDim_iUnion A

/-- Extended-real a priori upper bound on `dimH A` for `α ∈ (0, 1]`:
`dimH A ≤ min φ_α (α * φ_α + (1 - α))` where `φ_α = parabolicHausdorffDim d α A`. -/
theorem dimH_le_min_parabolicHausdorffDim_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    dimH A ≤ min (parabolicHausdorffDim d α A)
      (ENNReal.ofReal α * parabolicHausdorffDim d α A + ENNReal.ofReal (1 - α)) :=
  le_min (dimH_le_parabolicHausdorffDim d α A) (dimH_le_of_le_one hα0 hα1 A)

/-- Extended-real a priori upper bound on `dimH A` for `α ≥ 1` and `d ≥ 1` (`[NeZero d]`):
`dimH A ≤ min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d)` where `φ_α = parabolicHausdorffDim d α A`. -/
theorem dimH_le_min_parabolicHausdorffDim_of_one_le {d : ℕ} [NeZero d] {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    dimH A ≤ min (parabolicHausdorffDim d α A)
      (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α A +
        ENNReal.ofReal ((1 - 1 / α) * d)) :=
  le_min (dimH_le_parabolicHausdorffDim d α A) (dimH_le_of_one_le hα A)

/-- Real-valued a priori upper and lower comparison inequalities between Euclidean `dimH A` and
`parabolicHausdorffDim d α A` in the regime `α ∈ (0, 1]`:
`(dimH A).toReal ≤ min φ_α (α * φ_α + (1 - α))` and `φ_α + (1 - 1 / α) * d ≤ (dimH A).toReal`. -/
theorem general_upper_bound_hausdorff_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (dimH A).toReal ≤ min (parabolicHausdorffDim d α A).toReal
        (α * (parabolicHausdorffDim d α A).toReal + (1 - α)) ∧
      (parabolicHausdorffDim d α A).toReal + (1 - 1 / α) * d ≤ (dimH A).toReal :=
  ⟨le_min (toReal_dimH_le_parabolicHausdorffDim hα0 A) (toReal_dimH_le_of_le_one hα0 hα1 A),
    toReal_parabolicHausdorffDim_add_le_dimH_of_le_one hα0 hα1 A⟩

/-- Real-valued a priori upper and lower comparison inequalities between Euclidean `dimH A` and
`parabolicHausdorffDim d α A` in the regime `α ≥ 1`, `d ≥ 1` (`[NeZero d]`):
`(dimH A).toReal ≤ min φ_α ((1 / α) * φ_α + (1 - 1 / α) * d)` and
`φ_α + 1 - α ≤ (dimH A).toReal`. -/
theorem general_upper_bound_hausdorff_one_le {d : ℕ} [NeZero d] {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (dimH A).toReal ≤ min (parabolicHausdorffDim d α A).toReal
        ((1 / α) * (parabolicHausdorffDim d α A).toReal + (1 - 1 / α) * d) ∧
      (parabolicHausdorffDim d α A).toReal + 1 - α ≤ (dimH A).toReal :=
  ⟨le_min (toReal_dimH_le_parabolicHausdorffDim (zero_lt_one.trans_le hα) A)
      (toReal_dimH_le_of_one_le hα A),
    toReal_parabolicHausdorffDim_add_le_dimH_of_one_le hα A⟩

end Papers.arxiv_2312_13800
