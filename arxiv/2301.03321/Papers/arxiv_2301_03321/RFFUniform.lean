module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Kunal Dutta,
   "Dimensionality Reduction for Persistent Homology with Gaussian Kernels", arXiv:2301.03321
   (v1), https://arxiv.org/abs/2301.03321. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03321.RFFConcentration

/-!
# Uniform Random Fourier Features Approximation on Bounded-Diameter Sets

Formalization of Section 4.1, Theorem 9, Case (ii) of
Boissonnat and Dutta (`arXiv:2301.03321v1`) under standard Lean axioms:

1. **Lipschitz regularity**: `gaussianKernelDist_le_norm_div`, `abs_gaussianKernelDist_sub_le`,
   `abs_gaussianKernelDistSq_sub_le`, `norm_rffMap_sub_le_of_norm_le`, and
   `abs_norm_sq_rffMap_sub_le`.
2. **Gaussian max-norm tail bounds**: `measureReal_abs_coord_stdGaussian_ge_le`,
   `measureReal_norm_stdGaussian_gt_le`, `measureReal_norm_rffFreqLaw_gt_le`, and
   `measureReal_exists_norm_rffFreqLaw_gt_le`.
3. **Explicit Euclidean ball nets**: `exists_finset_net_closedBall`.
4. **Uniform additive RFF approximation on bounded-diameter sets**:
   `rffMap_uniform_additive_ball`, `rffMap_uniform_additive_bounded_diam`, and
   `rffMap_uniform_additive_diam`.

## Main declarations

* `Papers.arxiv_2301_03321.gaussianKernelDist_le_norm_div`,
  `Papers.arxiv_2301_03321.abs_gaussianKernelDist_sub_le`,
  `Papers.arxiv_2301_03321.norm_rffMap_sub_le_of_norm_le`.
* `Papers.arxiv_2301_03321.measureReal_abs_coord_stdGaussian_ge_le`,
  `Papers.arxiv_2301_03321.measureReal_norm_stdGaussian_gt_le`,
  `Papers.arxiv_2301_03321.measureReal_norm_rffFreqLaw_gt_le`,
  `Papers.arxiv_2301_03321.measureReal_exists_norm_rffFreqLaw_gt_le`.
* `Papers.arxiv_2301_03321.exists_finset_net_closedBall`.
* `Papers.arxiv_2301_03321.rffMap_uniform_additive_ball`,
  `Papers.arxiv_2301_03321.rffMap_uniform_additive_bounded_diam`,
  `Papers.arxiv_2301_03321.rffMap_uniform_additive_diam`.

## Source correspondence

* `KernelsSocg23Arxiv.tex` (`arXiv:2301.03321v1`), Section 4.1:
  - Theorem 9, Case (ii) (additive net infrastructure) —
    `rffMap_uniform_additive_bounded_diam`, `rffMap_uniform_additive_diam`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2301_03321

/-! ### Lipschitz Continuity of `gaussianKernelDist` and `rffMap` -/

section LipschitzBounds

/-- Lipschitz upper bound for the Gaussian kernel distance: for `σ > 0` and any `x, y` in a
seminormed additive commutative group, `gaussianKernelDist σ x y ≤ ‖x - y‖ / σ`. -/
theorem gaussianKernelDist_le_norm_div {E : Type*} [SeminormedAddCommGroup E]
    {σ : ℝ} (hσ : 0 < σ) (x y : E) :
    gaussianKernelDist σ x y ≤ ‖x - y‖ / σ := by
  let u : ℝ := ‖x - y‖ ^ 2 / (2 * σ ^ 2)
  have hexp : 1 - Real.exp (-u) ≤ u := by
    linarith [Real.add_one_le_exp (-u)]
  have hsq : gaussianKernelDistSq σ x y ≤ (‖x - y‖ / σ) ^ 2 := by
    rw [gaussianKernelDistSq_def, gaussianKernel_def]
    have hu : -‖x - y‖ ^ 2 / (2 * σ ^ 2) = -u := by dsimp [u]; ring
    rw [hu]
    calc 2 * (1 - Real.exp (-u)) ≤ 2 * u := by linarith
      _ = (‖x - y‖ / σ) ^ 2 := by dsimp [u]; field_simp
  rw [gaussianKernelDist_def]
  calc Real.sqrt (gaussianKernelDistSq σ x y)
      ≤ Real.sqrt ((‖x - y‖ / σ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖x - y‖ / σ := Real.sqrt_sq (div_nonneg (norm_nonneg _) hσ.le)

/-- Joint Lipschitz bound for `gaussianKernelDist σ` in both arguments: for `σ > 0`,
`|gaussianKernelDist σ x y - gaussianKernelDist σ x' y'| ≤ (‖x - x'‖ + ‖y - y'‖) / σ`. -/
theorem abs_gaussianKernelDist_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) (x x' y y' : E) :
    |gaussianKernelDist σ x y - gaussianKernelDist σ x' y'| ≤ (‖x - x'‖ + ‖y - y'‖) / σ := by
  let φ : E → GaussianRKHS σ E := gaussianFeatureMap σ
  rw [gaussianKernelDist_eq_norm_feature σ x y, gaussianKernelDist_eq_norm_feature σ x' y']
  have hshift : (φ x - φ y) - (φ x' - φ y') = (φ x - φ x') + (φ y' - φ y) := by abel
  calc |‖φ x - φ y‖ - ‖φ x' - φ y'‖|
      ≤ ‖(φ x - φ y) - (φ x' - φ y')‖ := abs_norm_sub_norm_le _ _
    _ = ‖(φ x - φ x') + (φ y' - φ y)‖ := by rw [hshift]
    _ ≤ ‖φ x - φ x'‖ + ‖φ y' - φ y‖ := norm_add_le _ _
    _ = gaussianKernelDist σ x x' + gaussianKernelDist σ y y' := by
        rw [← gaussianKernelDist_eq_norm_feature, ← gaussianKernelDist_eq_norm_feature,
          gaussianKernelDist_comm σ y' y]
    _ ≤ ‖x - x'‖ / σ + ‖y - y'‖ / σ :=
        add_le_add (gaussianKernelDist_le_norm_div hσ x x')
          (gaussianKernelDist_le_norm_div hσ y y')
    _ = (‖x - x'‖ + ‖y - y'‖) / σ := (add_div _ _ _).symm

/-- Joint Lipschitz bound for the squared Gaussian kernel distance `gaussianKernelDistSq σ`:
for `σ > 0`,
`|gaussianKernelDistSq σ x y - gaussianKernelDistSq σ x' y'| ≤ 4 * (‖x - x'‖ + ‖y - y'‖) / σ`. -/
theorem abs_gaussianKernelDistSq_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) (x x' y y' : E) :
    |gaussianKernelDistSq σ x y - gaussianKernelDistSq σ x' y'| ≤
      4 * (‖x - x'‖ + ‖y - y'‖) / σ := by
  have hd1 : gaussianKernelDist σ x y ≤ 2 := by
    have hsq : gaussianKernelDist σ x y ^ 2 ≤ 2 ^ 2 := by
      rw [gaussianKernelDist_sq]
      linarith [gaussianKernelDistSq_lt_two σ x y]
    nlinarith [gaussianKernelDist_nonneg σ x y]
  have hd2 : gaussianKernelDist σ x' y' ≤ 2 := by
    have hsq : gaussianKernelDist σ x' y' ^ 2 ≤ 2 ^ 2 := by
      rw [gaussianKernelDist_sq]
      linarith [gaussianKernelDistSq_lt_two σ x' y']
    nlinarith [gaussianKernelDist_nonneg σ x' y']
  have hsum : |gaussianKernelDist σ x y + gaussianKernelDist σ x' y'| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg (gaussianKernelDist_nonneg _ _ _)
      (gaussianKernelDist_nonneg _ _ _))]
    linarith
  have hdiff : gaussianKernelDistSq σ x y - gaussianKernelDistSq σ x' y' =
      (gaussianKernelDist σ x y + gaussianKernelDist σ x' y') *
        (gaussianKernelDist σ x y - gaussianKernelDist σ x' y') := by
    rw [← gaussianKernelDist_sq σ x y, ← gaussianKernelDist_sq σ x' y']
    ring
  calc |gaussianKernelDistSq σ x y - gaussianKernelDistSq σ x' y'|
      = |gaussianKernelDist σ x y + gaussianKernelDist σ x' y'| *
          |gaussianKernelDist σ x y - gaussianKernelDist σ x' y'| := by
        rw [hdiff, abs_mul]
    _ ≤ 4 * ((‖x - x'‖ + ‖y - y'‖) / σ) :=
        mul_le_mul hsum (abs_gaussianKernelDist_sub_le hσ x x' y y') (abs_nonneg _) (by norm_num)
    _ = 4 * (‖x - x'‖ + ‖y - y'‖) / σ := by ring

private lemma two_mul_one_sub_cos_le_sq (θ : ℝ) : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hid := Real.sin_sq_add_cos_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2
    linarith
  have hsin_abs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
  linarith

/-- Lipschitz bound for the Random Fourier Features map `rffMap m ω` when all frequency vectors
satisfy `‖ω i‖ ≤ M`: `‖rffMap m ω x - rffMap m ω x'‖ ≤ M * ‖x - x'‖`. -/
theorem norm_rffMap_sub_le_of_norm_le {D m : ℕ} (hm : 0 < m)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} {M : ℝ} (hM : 0 ≤ M)
    (hω : ∀ i : Fin m, ‖ω i‖ ≤ M) (x x' : EuclideanSpace ℝ (Fin D)) :
    ‖rffMap m ω x - rffMap m ω x'‖ ≤ M * ‖x - x'‖ := by
  have hterm (i : Fin m) : 2 * (1 - Real.cos ⟪ω i, x - x'⟫_ℝ) ≤ (M * ‖x - x'‖) ^ 2 := by
    have hcs : |⟪ω i, x - x'⟫_ℝ| ≤ M * ‖x - x'‖ :=
      (abs_real_inner_le_norm (ω i) (x - x')).trans
        (mul_le_mul_of_nonneg_right (hω i) (norm_nonneg _))
    have hsq : ⟪ω i, x - x'⟫_ℝ ^ 2 ≤ (M * ‖x - x'‖) ^ 2 := by
      rw [← sq_abs ⟪ω i, x - x'⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact (two_mul_one_sub_cos_le_sq _).trans hsq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsq : ‖rffMap m ω x - rffMap m ω x'‖ ^ 2 ≤ (M * ‖x - x'‖) ^ 2 := by
    rw [norm_sq_rffMap_sub]
    have hsum : ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - x'⟫_ℝ) ≤
        (m : ℝ) * (M * ‖x - x'‖) ^ 2 := by
      calc ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - x'⟫_ℝ)
          ≤ ∑ _ : Fin m, (M * ‖x - x'‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * (M * ‖x - x'‖) ^ 2 := by simp
    calc (1 / (m : ℝ)) * ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, x - x'⟫_ℝ)
        ≤ (1 / (m : ℝ)) * ((m : ℝ) * (M * ‖x - x'‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (M * ‖x - x'‖) ^ 2 := by field_simp
  nlinarith [norm_nonneg (rffMap m ω x - rffMap m ω x'), mul_nonneg hM (norm_nonneg (x - x'))]

/-- Joint Lipschitz bound for squared RFF distances when all frequency vectors satisfy
`‖ω i‖ ≤ M`:
`|‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2| ≤
4 * M * (‖x - x'‖ + ‖y - y'‖)`. -/
theorem abs_norm_sq_rffMap_sub_le {D m : ℕ} (hm : 0 < m)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} {M : ℝ} (hM : 0 ≤ M)
    (hω : ∀ i : Fin m, ‖ω i‖ ≤ M) (x x' y y' : EuclideanSpace ℝ (Fin D)) :
    |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2| ≤
      4 * M * (‖x - x'‖ + ‖y - y'‖) := by
  have hn1 : ‖rffMap m ω x - rffMap m ω y‖ ≤ 2 := by
    have hsq : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ 2 ^ 2 :=
      (norm_sq_rffMap_sub_le_four m ω x y).trans (by norm_num)
    nlinarith [norm_nonneg (rffMap m ω x - rffMap m ω y)]
  have hn2 : ‖rffMap m ω x' - rffMap m ω y'‖ ≤ 2 := by
    have hsq : ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 ≤ 2 ^ 2 :=
      (norm_sq_rffMap_sub_le_four m ω x' y').trans (by norm_num)
    nlinarith [norm_nonneg (rffMap m ω x' - rffMap m ω y')]
  have hsum : |‖rffMap m ω x - rffMap m ω y‖ + ‖rffMap m ω x' - rffMap m ω y'‖| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith
  have hshift : (rffMap m ω x - rffMap m ω y) - (rffMap m ω x' - rffMap m ω y') =
      (rffMap m ω x - rffMap m ω x') + (rffMap m ω y' - rffMap m ω y) := by abel
  have hlip : |‖rffMap m ω x - rffMap m ω y‖ - ‖rffMap m ω x' - rffMap m ω y'‖| ≤
      M * (‖x - x'‖ + ‖y - y'‖) := by
    calc |‖rffMap m ω x - rffMap m ω y‖ - ‖rffMap m ω x' - rffMap m ω y'‖|
        ≤ ‖(rffMap m ω x - rffMap m ω y) - (rffMap m ω x' - rffMap m ω y')‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖(rffMap m ω x - rffMap m ω x') + (rffMap m ω y' - rffMap m ω y)‖ := by rw [hshift]
      _ ≤ ‖rffMap m ω x - rffMap m ω x'‖ + ‖rffMap m ω y' - rffMap m ω y‖ := norm_add_le _ _
      _ ≤ M * ‖x - x'‖ + M * ‖y' - y‖ :=
          add_le_add (norm_rffMap_sub_le_of_norm_le hm hM hω x x')
            (norm_rffMap_sub_le_of_norm_le hm hM hω y' y)
      _ = M * (‖x - x'‖ + ‖y - y'‖) := by rw [norm_sub_rev y' y]; ring
  have hdiff : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 =
      (‖rffMap m ω x - rffMap m ω y‖ + ‖rffMap m ω x' - rffMap m ω y'‖) *
        (‖rffMap m ω x - rffMap m ω y‖ - ‖rffMap m ω x' - rffMap m ω y'‖) := by ring
  calc |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2|
      = |‖rffMap m ω x - rffMap m ω y‖ + ‖rffMap m ω x' - rffMap m ω y'‖| *
          |‖rffMap m ω x - rffMap m ω y‖ - ‖rffMap m ω x' - rffMap m ω y'‖| := by
        rw [hdiff, abs_mul]
    _ ≤ 4 * (M * (‖x - x'‖ + ‖y - y'‖)) :=
        mul_le_mul hsum hlip (abs_nonneg _) (by norm_num)
    _ = 4 * M * (‖x - x'‖ + ‖y - y'‖) := by ring

end LipschitzBounds

/-! ### Gaussian Max-Norm Tail Bound -/

section GaussianTail

private lemma hasSubgaussianMGF_stdGaussianReal :
    HasSubgaussianMGF (fun x : ℝ ↦ x) 1 (gaussianReal 0 1) where
  integrable_exp_mul := integrable_exp_mul_gaussianReal
  mgf_le t := by simp [mgf_fun_id_gaussianReal]

/-- Two-sided Gaussian tail bound for each coordinate `z j` of a standard Gaussian vector on
`EuclideanSpace ℝ (Fin D)`. -/
theorem measureReal_abs_coord_stdGaussian_ge_le {D : ℕ} (j : Fin D) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | u ≤ |z j|} ≤
      2 * Real.exp (-u ^ 2 / 2) := by
  let P : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) := by
    fun_prop
  have hmeas_abs : Measurable fun z : EuclideanSpace ℝ (Fin D) ↦ |z j| := by fun_prop
  have hmap1 : (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | u ≤ |z j|} =
      P.real {w : Fin D → ℝ | u ≤ |w j|} := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
      map_measureReal_apply hmeas_toLp (measurableSet_le measurable_const hmeas_abs)]
    rfl
  have hmp : MeasurePreserving (Function.eval j) P (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin D ↦ gaussianReal 0 1) j
  have hmap2 : P.real {w : Fin D → ℝ | u ≤ |w j|} =
      (gaussianReal 0 1).real {x : ℝ | u ≤ |x|} := by
    have h : (P.map (Function.eval j)).real {x : ℝ | u ≤ |x|} =
        P.real ((Function.eval j) ⁻¹' {x : ℝ | u ≤ |x|}) :=
      map_measureReal_apply (measurable_pi_apply j)
        (measurableSet_le measurable_const measurable_norm)
    rw [hmp.map_eq] at h
    exact h.symm
  have hsub : {x : ℝ | u ≤ |x|} ⊆ {x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x} := by
    intro x hx
    rcases le_abs.mp (show u ≤ |x| from hx) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hpos : (gaussianReal 0 1).real {x : ℝ | u ≤ x} ≤ Real.exp (-u ^ 2 / 2) := by
    simpa using hasSubgaussianMGF_stdGaussianReal.measure_ge_le hu
  have hneg : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} ≤ Real.exp (-u ^ 2 / 2) := by
    simpa using hasSubgaussianMGF_stdGaussianReal.neg.measure_ge_le hu
  rw [hmap1, hmap2]
  calc (gaussianReal 0 1).real {x : ℝ | u ≤ |x|}
      ≤ (gaussianReal 0 1).real ({x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (gaussianReal 0 1).real {x : ℝ | u ≤ x} +
          (gaussianReal 0 1).real {x : ℝ | u ≤ -x} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-u ^ 2 / 2) := by linarith

/-- Euclidean norm tail bound for `stdGaussian (EuclideanSpace ℝ (Fin D))` for `u ≥ 0`. -/
theorem measureReal_norm_stdGaussian_gt_le {D : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | Real.sqrt (D : ℝ) * u < ‖z‖} ≤
      2 * (D : ℝ) * Real.exp (-u ^ 2 / 2) := by
  have hsub : {z : EuclideanSpace ℝ (Fin D) | Real.sqrt (D : ℝ) * u < ‖z‖} ⊆
      ⋃ j : Fin D, {z | u ≤ |z j|} := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsq_le : ‖z‖ ^ 2 ≤ (Real.sqrt (D : ℝ) * u) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin D, ‖z j‖ ^ 2 ≤ (D : ℝ) * u ^ 2 := by
        calc ∑ j : Fin D, ‖z j‖ ^ 2
            ≤ ∑ _ : Fin D, u ^ 2 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hnot j).le 2
          _ = (D : ℝ) * u ^ 2 := by simp
      calc ∑ j : Fin D, ‖z j‖ ^ 2 ≤ (D : ℝ) * u ^ 2 := hsum
        _ = (Real.sqrt (D : ℝ) * u) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    have hle : ‖z‖ ≤ Real.sqrt (D : ℝ) * u := by
      nlinarith [norm_nonneg z, mul_nonneg (Real.sqrt_nonneg (D : ℝ)) hu]
    exact (not_le_of_gt hz) hle
  calc (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | Real.sqrt (D : ℝ) * u < ‖z‖}
      ≤ (stdGaussian (EuclideanSpace ℝ (Fin D))).real (⋃ j : Fin D, {z | u ≤ |z j|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j : Fin D, (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | u ≤ |z j|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin D, 2 * Real.exp (-u ^ 2 / 2) :=
        Finset.sum_le_sum fun j _ ↦ measureReal_abs_coord_stdGaussian_ge_le j hu
    _ = 2 * (D : ℝ) * Real.exp (-u ^ 2 / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Single-frequency norm tail bound under `rffFreqLaw D σ` for `D > 0`, `σ > 0`, and `M ≥ 0`. -/
theorem measureReal_norm_rffFreqLaw_gt_le {D : ℕ} (hD : 0 < D) {σ M : ℝ} (hσ : 0 < σ)
    (hM : 0 ≤ M) :
    (rffFreqLaw D σ).real {v | M < ‖v‖} ≤
      2 * (D : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ))) := by
  have hmeas_smul : Measurable fun z : EuclideanSpace ℝ (Fin D) ↦ σ⁻¹ • z := by fun_prop
  have hmeas_set : MeasurableSet {v : EuclideanSpace ℝ (Fin D) | M < ‖v‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hmap : (rffFreqLaw D σ).real {v | M < ‖v‖} =
      (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | M < ‖σ⁻¹ • z‖} := by
    rw [rffFreqLaw_def, map_measureReal_apply hmeas_smul hmeas_set]
    rfl
  let u : ℝ := M * σ / Real.sqrt (D : ℝ)
  have hD_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hu_nonneg : 0 ≤ u := by positivity
  have hset_eq : {z : EuclideanSpace ℝ (Fin D) | M < ‖σ⁻¹ • z‖} =
      {z | Real.sqrt (D : ℝ) * u < ‖z‖} := by
    ext z
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ)]
    have hu_eq : Real.sqrt (D : ℝ) * u = M * σ := mul_div_cancel₀ _ hsqrt_pos.ne'
    rw [hu_eq, inv_mul_eq_div, lt_div_iff₀ hσ]
  have hexp_eq : -u ^ 2 / 2 = -(M * σ) ^ 2 / (2 * (D : ℝ)) := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt hD_pos.le]
    field_simp
  rw [hmap, hset_eq, ← hexp_eq]
  exact measureReal_norm_stdGaussian_gt_le hu_nonneg

/-- Union-bound norm tail over all `m` RFF frequency vectors under `rffMeasure D m σ`: whenever
`4 * D * m * Real.exp (-(M * σ) ^ 2 / (2 * D)) ≤ δ`, the event `¬ ∀ i : Fin m, ‖ω i‖ ≤ M` has
probability at most `δ / 2`. -/
theorem measureReal_exists_norm_rffFreqLaw_gt_le {D m : ℕ} (hD : 0 < D) {σ M δ : ℝ}
    (hσ : 0 < σ) (hM : 0 ≤ M)
    (hM_bound : 4 * (D : ℝ) * (m : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ))) ≤ δ) :
    (rffMeasure D m σ).real {ω | ¬ ∀ i : Fin m, ‖ω i‖ ≤ M} ≤ δ / 2 := by
  have hsub : {ω : Fin m → EuclideanSpace ℝ (Fin D) | ¬ ∀ i : Fin m, ‖ω i‖ ≤ M} ⊆
      ⋃ i : Fin m, {ω | M < ‖ω i‖} := by
    intro ω hω
    push Not at hω
    obtain ⟨i, hi⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hcoord (i : Fin m) :
      (rffMeasure D m σ).real {ω : Fin m → EuclideanSpace ℝ (Fin D) | M < ‖ω i‖} ≤
        2 * (D : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ))) := by
    have hmp : MeasurePreserving (Function.eval i) (rffMeasure D m σ) (rffFreqLaw D σ) := by
      rw [rffMeasure_def]
      exact measurePreserving_eval (fun _ : Fin m ↦ rffFreqLaw D σ) i
    have hmeas_set : MeasurableSet {v : EuclideanSpace ℝ (Fin D) | M < ‖v‖} :=
      measurableSet_lt measurable_const measurable_norm
    have h := map_measureReal_apply (measurable_pi_apply i) hmeas_set (μ := rffMeasure D m σ)
    rw [hmp.map_eq] at h
    exact h.symm.trans_le (measureReal_norm_rffFreqLaw_gt_le hD hσ hM)
  calc (rffMeasure D m σ).real {ω | ¬ ∀ i : Fin m, ‖ω i‖ ≤ M}
      ≤ (rffMeasure D m σ).real (⋃ i : Fin m, {ω | M < ‖ω i‖}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin m, (rffMeasure D m σ).real {ω | M < ‖ω i‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin m, 2 * (D : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (1 / 2 : ℝ) * (4 * (D : ℝ) * (m : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ δ / 2 := by linarith

end GaussianTail

/-! ### Explicit Grid Net Covering of a Euclidean Closed Ball -/

section BallNet

/-- Explicit finite `η`-net covering `Metric.closedBall x₀ R` in `EuclideanSpace ℝ (Fin D)` of
cardinality at most `(⌈2 * R * Real.sqrt D / η⌉₊ + 1) ^ D`. -/
theorem exists_finset_net_closedBall (D : ℕ) (x₀ : EuclideanSpace ℝ (Fin D))
    {R η : ℝ} (hη : 0 < η) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin D)),
      N.Nonempty ∧
      N.card ≤ (⌈2 * R * Real.sqrt (D : ℝ) / η⌉₊ + 1) ^ D ∧
      ∀ x ∈ Metric.closedBall x₀ R, ∃ y ∈ N, ‖x - y‖ ≤ η := by
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨{x₀}, Finset.singleton_nonempty x₀, by simp, fun x _ ↦ ?_⟩
    refine ⟨x₀, Finset.mem_singleton_self x₀, ?_⟩
    have hx : x = x₀ := by
      ext j
      exact Fin.elim0 j
    simp [hx, hη.le]
  · have hD : 0 < D := Nat.pos_of_ne_zero hD0
    have hD_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
    let K : ℕ := ⌈2 * R * Real.sqrt (D : ℝ) / η⌉₊ + 1
    let step : ℝ := η / Real.sqrt (D : ℝ)
    have hstep_pos : 0 < step := div_pos hη hsqrt_pos
    let gridPt : (Fin D → Fin K) → EuclideanSpace ℝ (Fin D) := fun k ↦
      x₀ + WithLp.toLp 2 fun j : Fin D ↦ -R + (k j : ℝ) * step
    let N : Finset (EuclideanSpace ℝ (Fin D)) := Finset.univ.image gridPt
    have hne : N.Nonempty := by
      let k0 : Fin D → Fin K := fun _ ↦ ⟨0, Nat.succ_pos _⟩
      exact ⟨gridPt k0, Finset.mem_image_of_mem _ (Finset.mem_univ k0)⟩
    have hcard : N.card ≤ K ^ D := by
      calc N.card ≤ (Finset.univ : Finset (Fin D → Fin K)).card := Finset.card_image_le
        _ = K ^ D := by simp
    refine ⟨N, hne, hcard, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    let t : Fin D → ℝ := fun j ↦ ((x j - x₀ j) + R) / step
    have ht_bounds (j : Fin D) : 0 ≤ t j ∧ t j ≤ (⌈2 * R * Real.sqrt (D : ℝ) / η⌉₊ : ℝ) := by
      have hcoord_abs : |x j - x₀ j| ≤ R := by
        have h1 : ‖(x - x₀) j‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) j
        rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
        exact h1.trans hx
      rcases abs_le.mp hcoord_abs with ⟨hlo, hhi⟩
      refine ⟨div_nonneg (by linarith) hstep_pos.le, ?_⟩
      calc ((x j - x₀ j) + R) / step
          ≤ (2 * R) / step := div_le_div_of_nonneg_right (by linarith) hstep_pos.le
        _ = 2 * R * Real.sqrt (D : ℝ) / η := by dsimp [step]; field_simp
        _ ≤ (⌈2 * R * Real.sqrt (D : ℝ) / η⌉₊ : ℝ) := Nat.le_ceil _
    have hk_lt (j : Fin D) : ⌊t j⌋₊ < K :=
      Nat.lt_succ_of_le (Nat.floor_le_of_le (ht_bounds j).2)
    let k : Fin D → Fin K := fun j ↦ ⟨⌊t j⌋₊, hk_lt j⟩
    refine ⟨gridPt k, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
    have hcoord_diff (j : Fin D) : |x j - gridPt k j| ≤ step := by
      have hdiff : x j - gridPt k j = (t j - (⌊t j⌋₊ : ℝ)) * step := by
        dsimp [gridPt, t, k]
        have hcancel : ((x j - x₀ j) + R) / step * step = (x j - x₀ j) + R :=
          div_mul_cancel₀ _ hstep_pos.ne'
        linarith
      have hfl0 : 0 ≤ t j - (⌊t j⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (ht_bounds j).1)
      have hfl1 : t j - (⌊t j⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (t j)]
      rw [hdiff, abs_of_nonneg (mul_nonneg hfl0 hstep_pos.le)]
      nlinarith
    have hsq : ‖x - gridPt k‖ ^ 2 ≤ η ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin D, ‖(x - gridPt k) j‖ ^ 2
          ≤ ∑ _ : Fin D, step ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff j) 2
        _ = (D : ℝ) * step ^ 2 := by simp
        _ = η ^ 2 := by
            dsimp [step]
            rw [div_pow, Real.sq_sqrt hD_pos.le]
            field_simp
    nlinarith [norm_nonneg (x - gridPt k)]

end BallNet

/-! ### Theorem 9 Case (ii): Uniform RFF Distortion on Bounded-Diameter Sets -/

section BoundedDiameterConcentration

/-- Parametric uniform additive RFF concentration over any subset `P` of a closed ball
`Metric.closedBall x₀ (r * σ)` given an `η`-net `N` and frequency norm cap `M`. -/
theorem rffMap_uniform_additive_ball {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    {σ r t δ M η : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hδ : 0 < δ)
    (hM : 0 ≤ M)
    (hM_bound : 4 * (D : ℝ) * (m : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ))) ≤ δ)
    (hη_bound : (8 * M + 8 / σ) * η ≤ t / 2)
    {x₀ : EuclideanSpace ℝ (Fin D)} {P : Set (EuclideanSpace ℝ (Fin D))}
    (hP : P ⊆ Metric.closedBall x₀ (r * σ))
    {N : Finset (EuclideanSpace ℝ (Fin D))}
    (hN_cover : ∀ x ∈ Metric.closedBall x₀ (r * σ), ∃ y ∈ N, ‖x - y‖ ≤ η)
    (hm_bound : ⌈8 * Real.log ((N.card : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
  let G_all : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ x ∈ P, ∀ y ∈ P,
      |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t}
  let E_norm : Set (Fin m → EuclideanSpace ℝ (Fin D)) := {ω | ∀ i : Fin m, ‖ω i‖ ≤ M}
  let E_net : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ u ∈ N, ∀ v ∈ N,
      |‖rffMap m ω u - rffMap m ω v‖ ^ 2 - gaussianKernelDistSq σ u v| ≤ t / 2}
  have hsub_good : E_norm ∩ E_net ⊆ G_all := by
    rintro ω ⟨hω_norm, hω_net⟩ x hx y hy
    obtain ⟨x', hx'N, hxx'⟩ := hN_cover x (hP hx)
    obtain ⟨y', hy'N, hyy'⟩ := hN_cover y (hP hy)
    have hxy_sum : ‖x - x'‖ + ‖y - y'‖ ≤ 2 * η := by linarith
    have ht1 : |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2| ≤
        8 * M * η := by
      calc |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2|
          ≤ 4 * M * (‖x - x'‖ + ‖y - y'‖) :=
            abs_norm_sq_rffMap_sub_le hm hM hω_norm x x' y y'
        _ ≤ 4 * M * (2 * η) := mul_le_mul_of_nonneg_left hxy_sum (by positivity)
        _ = 8 * M * η := by ring
    have ht2 : |‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 - gaussianKernelDistSq σ x' y'| ≤ t / 2 :=
      hω_net x' hx'N y' hy'N
    have ht3 : |gaussianKernelDistSq σ x' y' - gaussianKernelDistSq σ x y| ≤ (8 / σ) * η := by
      calc |gaussianKernelDistSq σ x' y' - gaussianKernelDistSq σ x y|
          ≤ 4 * (‖x' - x‖ + ‖y' - y‖) / σ := abs_gaussianKernelDistSq_sub_le hσ x' x y' y
        _ = 4 * (‖x - x'‖ + ‖y - y'‖) / σ := by rw [norm_sub_rev x' x, norm_sub_rev y' y]
        _ ≤ 4 * (2 * η) / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
        _ = (8 / σ) * η := by ring
    have htri : |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2| +
        |‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 - gaussianKernelDistSq σ x' y'| +
        |gaussianKernelDistSq σ x' y' - gaussianKernelDistSq σ x y| := by
      have heq : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y =
          (‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2) +
          (‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 - gaussianKernelDistSq σ x' y') +
          (gaussianKernelDistSq σ x' y' - gaussianKernelDistSq σ x y) := by ring
      rw [heq]
      linarith [abs_add_le
        ((‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2) +
          (‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 - gaussianKernelDistSq σ x' y'))
        (gaussianKernelDistSq σ x' y' - gaussianKernelDistSq σ x y),
        abs_add_le
          (‖rffMap m ω x - rffMap m ω y‖ ^ 2 - ‖rffMap m ω x' - rffMap m ω y'‖ ^ 2)
          (‖rffMap m ω x' - rffMap m ω y'‖ ^ 2 - gaussianKernelDistSq σ x' y')]
    have hlin : 8 * M * η + t / 2 + (8 / σ) * η = (8 * M + 8 / σ) * η + t / 2 := by ring
    linarith
  have hsub_compl : G_allᶜ ⊆ E_normᶜ ∪ E_netᶜ := by
    intro ω hω
    by_cases h1 : ω ∈ E_norm
    · exact Or.inr fun h2 ↦ hω (hsub_good ⟨h1, h2⟩)
    · exact Or.inl h1
  have hnorm_fail : (rffMeasure D m σ).real E_normᶜ ≤ δ / 2 :=
    measureReal_exists_norm_rffFreqLaw_gt_le hD hσ hM hM_bound
  have hnet_ok : 1 - δ / 2 ≤ (rffMeasure D m σ).real E_net :=
    rffMap_additive_approx_finite hm hσ.ne' N (by linarith) (by linarith) hm_bound
  have hnet_meas : MeasurableSet E_net := by
    have heq : E_net = ⋂ u ∈ N, ⋂ v ∈ N,
        {ω : Fin m → EuclideanSpace ℝ (Fin D) |
          |‖rffMap m ω u - rffMap m ω v‖ ^ 2 - gaussianKernelDistSq σ u v| ≤ t / 2} := by
      ext ω
      simp [E_net]
    rw [heq]
    refine MeasurableSet.biInter N.countable_toSet fun u _ ↦
      MeasurableSet.biInter N.countable_toSet fun v _ ↦ ?_
    have hmeas_norm_sq : Measurable fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
        ‖rffMap m ω u - rffMap m ω v‖ ^ 2 := by
      have hfn : (fun ω : Fin m → EuclideanSpace ℝ (Fin D) ↦
          ‖rffMap m ω u - rffMap m ω v‖ ^ 2) =
          fun ω ↦ (1 / (m : ℝ)) * ∑ i : Fin m, 2 * (1 - Real.cos ⟪ω i, u - v⟫_ℝ) :=
        funext fun ω ↦ norm_sq_rffMap_sub m ω u v
      rw [hfn]
      fun_prop
    exact measurableSet_le (Measurable.norm (hmeas_norm_sq.sub measurable_const)) measurable_const
  have hnet_fail : (rffMeasure D m σ).real E_netᶜ ≤ δ / 2 := by
    have hsum := probReal_add_probReal_compl (μ := rffMeasure D m σ) hnet_meas
    linarith only [hnet_ok, hsum]
  have hfail : (rffMeasure D m σ).real G_allᶜ ≤ δ := by
    calc (rffMeasure D m σ).real G_allᶜ
        ≤ (rffMeasure D m σ).real (E_normᶜ ∪ E_netᶜ) :=
          measureReal_mono hsub_compl (measure_ne_top _ _)
      _ ≤ (rffMeasure D m σ).real E_normᶜ + (rffMeasure D m σ).real E_netᶜ :=
          measureReal_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hnorm_fail hnet_fail
      _ = δ := add_halves δ
  have huniv := measureReal_union_le G_all G_allᶜ (μ := rffMeasure D m σ)
  rw [Set.union_compl_self, probReal_univ] at huniv
  linarith only [hfail, huniv]

private lemma sample_complexity_bound_sufficient {D m : ℕ} (hD : 0 < D)
    {r t δ : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_bound : ⌈512 * (D : ℝ) * Real.log (4 * (D : ℝ) * (r + 1) / (t * δ)) / t ^ 2⌉₊ ≤ m)
    {M₀ : ℝ} (hM₀_eq : M₀ = Real.sqrt (2 * (D : ℝ) * Real.log (4 * (D : ℝ) * (m : ℝ) / δ)))
    {K : ℕ} (hK_eq : K = ⌈32 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / t⌉₊ + 1) :
    0 < m ∧ 0 < M₀ ∧
    4 * (D : ℝ) * (m : ℝ) * Real.exp (-M₀ ^ 2 / (2 * (D : ℝ))) ≤ δ ∧
    ⌈8 * Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2⌉₊ ≤ m := by
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let A : ℝ := 4 * (D : ℝ) * (r + 1) / (t * δ)
  have htd_lt1 : t * δ < 1 := by nlinarith only [ht0, ht1, hδ0, hδ1]
  have hA_ge4 : 4 ≤ A := by
    dsimp [A]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hD_ge1, hr, ht0, hδ0, htd_lt1]
  have hlogA_ge1 : 1 ≤ Real.log A := by
    have h2 : 1 / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    have h4 : 1 ≤ Real.log 4 := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4eq, Real.log_pow]
      push_cast
      linarith only [h2]
    exact h4.trans (Real.log_le_log (by norm_num) hA_ge4)
  let m₀ : ℝ := 512 * (D : ℝ) * Real.log A / t ^ 2
  have hm₀_ge512 : 512 ≤ m₀ := by
    have ht2 : t ^ 2 < 1 := by nlinarith only [ht0, ht1]
    have hnum : 512 ≤ 512 * (D : ℝ) * Real.log A := by nlinarith only [hD_ge1, hlogA_ge1]
    rw [show m₀ = 512 * (D : ℝ) * Real.log A / t ^ 2 from rfl, le_div_iff₀ (sq_pos_of_pos ht0)]
    nlinarith only [ht2, hnum]
  have hm_ge_m₀ : m₀ ≤ (m : ℝ) := (Nat.le_ceil m₀).trans (Nat.cast_le.mpr hm_bound)
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by linarith only [hm₀_ge512, hm_ge_m₀]
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  let c : ℝ := (m : ℝ) / m₀
  have hc_ge1 : 1 ≤ c := (one_le_div (by linarith only [hm₀_ge512])).mpr hm_ge_m₀
  have hm_eq : (m : ℝ) = m₀ * c := (mul_div_cancel₀ _ (by linarith only [hm₀_ge512])).symm
  have hlogA_le_A : Real.log A ≤ A :=
    (Real.log_le_sub_one_of_pos (by linarith only [hA_ge4])).trans (by linarith only [hA_ge4])
  have h4Dm_le : 4 * (D : ℝ) * (m : ℝ) / δ ≤ A ^ 11 * c := by
    have h2048 : (2048 : ℝ) ≤ A ^ 6 := by
      calc (2048 : ℝ) ≤ (4 : ℝ) ^ 6 := by norm_num
        _ ≤ A ^ 6 := pow_le_pow_left₀ (by norm_num) hA_ge4 6
    have hD2 : (D : ℝ) ^ 2 ≤ A ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      dsimp [A]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hD_ge1, hr, ht0, hδ0, htd_lt1]
    have hinv_td : 1 / (t ^ 2 * δ) ≤ A ^ 2 := by
      have h1 : 1 / (t * δ) ≤ A := by
        dsimp [A]
        exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hr]) (by positivity)
      calc 1 / (t ^ 2 * δ) ≤ (1 / (t * δ)) ^ 2 := by
            rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [ht0, hδ0, hδ1]
        _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hprod : 4 * (D : ℝ) * m₀ / δ ≤ A ^ 11 := by
      calc 4 * (D : ℝ) * m₀ / δ
          = (2048 * (D : ℝ) ^ 2 * Real.log A) * (1 / (t ^ 2 * δ)) := by dsimp [m₀]; ring
        _ ≤ (A ^ 6 * A ^ 2 * A) * A ^ 2 := by
            refine mul_le_mul ?_ hinv_td (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul h2048 hD2 (by positivity) (by positivity))
              hlogA_le_A (Real.log_nonneg (by linarith only [hA_ge4])) (by positivity)
        _ = A ^ 11 := by ring
    calc 4 * (D : ℝ) * (m : ℝ) / δ
        = (4 * (D : ℝ) * m₀ / δ) * c := by rw [hm_eq]; ring
      _ ≤ A ^ 11 * c := mul_le_mul_of_nonneg_right hprod (by linarith only [hc_ge1])
  have hlog_4Dm : Real.log (4 * (D : ℝ) * (m : ℝ) / δ) ≤ 11 * Real.log A + Real.log c := by
    calc Real.log (4 * (D : ℝ) * (m : ℝ) / δ)
        ≤ Real.log (A ^ 11 * c) := Real.log_le_log (by positivity) h4Dm_le
      _ = 11 * Real.log A + Real.log c := by
          rw [Real.log_mul (by positivity) (by linarith only [hc_ge1]), Real.log_pow]
          push_cast
          ring
  have hlog_4Dm_pos : 0 < Real.log (4 * (D : ℝ) * (m : ℝ) / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    nlinarith only [hD_ge1, hm_ge_m₀, hm₀_ge512, hδ0, hδ1]
  have hM₀_pos : 0 < M₀ := by
    rw [hM₀_eq]
    exact Real.sqrt_pos.mpr (by positivity)
  have htail : 4 * (D : ℝ) * (m : ℝ) * Real.exp (-M₀ ^ 2 / (2 * (D : ℝ))) ≤ δ := by
    have hM₀_sq : M₀ ^ 2 = 2 * (D : ℝ) * Real.log (4 * (D : ℝ) * (m : ℝ) / δ) := by
      rw [hM₀_eq]
      exact Real.sq_sqrt (by positivity)
    have hexp_arg : -M₀ ^ 2 / (2 * (D : ℝ)) = -Real.log (4 * (D : ℝ) * (m : ℝ) / δ) := by
      rw [hM₀_sq]
      field_simp
    rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
    have hne : 4 * (D : ℝ) * (m : ℝ) ≠ 0 := by positivity
    field_simp
    rfl
  have hM₀_le : M₀ ≤ 5 * A * c := by
    have hlogc_le : Real.log c ≤ c :=
      (Real.log_le_sub_one_of_pos (by linarith only [hc_ge1])).trans (by linarith only [hc_ge1])
    have hD_le_A : (D : ℝ) ≤ A := by
      dsimp [A]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hD_ge1, hr, ht0, hδ0, htd_lt1]
    have hA_le_A2 : A ≤ A ^ 2 := by nlinarith only [hA_ge4]
    have hc_le_c2 : c ≤ c ^ 2 := by nlinarith only [hc_ge1]
    have hterm1 : 22 * A ^ 2 ≤ 22 * A ^ 2 * c ^ 2 := by
      have h1 : (1 : ℝ) ≤ c ^ 2 := by nlinarith only [hc_ge1]
      nlinarith only [h1, show 0 ≤ 22 * A ^ 2 by positivity]
    have hterm2 : 2 * A * c ≤ 2 * A ^ 2 * c ^ 2 := by
      have hprod : A * c ≤ A ^ 2 * c ^ 2 :=
        mul_le_mul hA_le_A2 hc_le_c2 (by linarith only [hc_ge1]) (by positivity)
      linarith only [hprod]
    have h25 : 22 * A ^ 2 + 2 * A * c ≤ (5 * A * c) ^ 2 := by
      linarith only [hterm1, hterm2, show (5 * A * c) ^ 2 = 25 * A ^ 2 * c ^ 2 by ring,
        show 0 ≤ A ^ 2 * c ^ 2 by positivity]
    have hsq : M₀ ^ 2 ≤ (5 * A * c) ^ 2 := by
      rw [hM₀_eq, Real.sq_sqrt (by positivity)]
      calc 2 * (D : ℝ) * Real.log (4 * (D : ℝ) * (m : ℝ) / δ)
          ≤ 2 * (D : ℝ) * (11 * Real.log A + Real.log c) :=
            mul_le_mul_of_nonneg_left hlog_4Dm (by positivity)
        _ ≤ 2 * A * (11 * A + c) := by
            nlinarith only [hD_ge1, hD_le_A, hlogA_le_A, hlogc_le, hA_ge4, hc_ge1]
        _ = 22 * A ^ 2 + 2 * A * c := by ring
        _ ≤ (5 * A * c) ^ 2 := h25
    have h5Ac : 0 ≤ 5 * A * c := by positivity
    nlinarith only [hsq, hM₀_pos, h5Ac]
  have hK_le : (K : ℝ) ≤ A ^ 7 * c := by
    have hceil_arg : 0 ≤ 32 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / t := by positivity
    have hK_ceil : (K : ℝ) ≤ 32 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / t + 2 := by
      rw [hK_eq]
      push_cast
      linarith only [Nat.ceil_lt_add_one hceil_arg]
    have hD_le_A : (D : ℝ) ≤ A := by
      dsimp [A]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hD_ge1, hr, ht0, hδ0, htd_lt1]
    have hsqrt_le_A : Real.sqrt (D : ℝ) ≤ A := by
      have hsq : Real.sqrt (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith only [hD_ge1]
      have h1 : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
        nlinarith only [hsq, Real.sqrt_nonneg (D : ℝ), hD_ge1]
      linarith only [h1, hD_le_A]
    have hrt_le_A : r / t ≤ A := by
      have hrt_pos : 0 ≤ r * t := by positivity
      dsimp [A]
      rw [div_le_div_iff₀ ht0 (by positivity)]
      nlinarith only [hD_ge1, hr, ht0, hδ0, hδ1, hrt_pos]
    have h194 : (194 : ℝ) ≤ A ^ 4 := by
      calc (194 : ℝ) ≤ (4 : ℝ) ^ 4 := by norm_num
        _ ≤ A ^ 4 := pow_le_pow_left₀ (by norm_num) hA_ge4 4
    have h1_le_A3 : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ (by linarith only [hA_ge4])
    have hM1 : M₀ + 1 ≤ 6 * A * c := by nlinarith only [hM₀_le, hA_ge4, hc_ge1]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg (D : ℝ)
    have hrt_nonneg : 0 ≤ r / t := by positivity
    have hprod1 : (r / t) * Real.sqrt (D : ℝ) ≤ A * A :=
      mul_le_mul hrt_le_A hsqrt_le_A hsqrt_nonneg (by positivity)
    have hprod2 : (r / t) * Real.sqrt (D : ℝ) * (M₀ + 1) ≤ A * A * (6 * A * c) :=
      mul_le_mul hprod1 hM1 (by positivity) (by positivity)
    have h2_le : (2 : ℝ) ≤ 2 * A ^ 3 * c := by nlinarith only [h1_le_A3, hc_ge1]
    have hA3c_nonneg : 0 ≤ A ^ 3 * c :=
      mul_nonneg (pow_nonneg (by positivity) 3) (by linarith only [hc_ge1])
    calc (K : ℝ) ≤ 32 * (r / t) * Real.sqrt (D : ℝ) * (M₀ + 1) + 2 := by
          convert hK_ceil using 1; ring
      _ ≤ 32 * (A * A * (6 * A * c)) + 2 * A ^ 3 * c := by linarith only [hprod2, h2_le]
      _ = 194 * (A ^ 3 * c) := by ring
      _ ≤ A ^ 4 * (A ^ 3 * c) := mul_le_mul_of_nonneg_right h194 hA3c_nonneg
      _ = A ^ 7 * c := by ring
  have hK_pos : 0 < (K : ℝ) := by
    rw [hK_eq]
    exact Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlogK_arg : ((K ^ D : ℝ) ^ 2 / (δ / 2)) ≤ A ^ (15 * D) * c ^ (2 * D) := by
    have h2δ : 2 / δ ≤ A := by
      have h2t : 2 * t ≤ 4 * (D : ℝ) * (r + 1) := by nlinarith only [hD_ge1, hr, ht0, ht1]
      dsimp [A]
      rw [div_le_div_iff₀ hδ0 (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h2t hδ0.le
      linarith only [hmul]
    have hKD : ((K ^ D : ℝ) ^ 2) ≤ A ^ (14 * D) * c ^ (2 * D) := by
      calc ((K ^ D : ℝ) ^ 2) = (K : ℝ) ^ (2 * D) := by rw [← pow_mul]; ring_nf
        _ ≤ (A ^ 7 * c) ^ (2 * D) := pow_le_pow_left₀ hK_pos.le hK_le (2 * D)
        _ = A ^ (14 * D) * c ^ (2 * D) := by rw [mul_pow, ← pow_mul]; ring_nf
    calc ((K ^ D : ℝ) ^ 2 / (δ / 2))
        = (2 / δ) * ((K ^ D : ℝ) ^ 2) := by ring
      _ ≤ A * (A ^ (14 * D) * c ^ (2 * D)) := mul_le_mul h2δ hKD (by positivity) (by positivity)
      _ = A ^ (14 * D + 1) * c ^ (2 * D) := by rw [pow_succ']; ring
      _ ≤ A ^ (15 * D) * c ^ (2 * D) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by linarith only [hA_ge4]) (by omega)
  have hlogK : Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) ≤
      15 * (D : ℝ) * Real.log A + 2 * (D : ℝ) * Real.log c := by
    calc Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2))
        ≤ Real.log (A ^ (15 * D) * c ^ (2 * D)) := Real.log_le_log (by positivity) hlogK_arg
      _ = 15 * (D : ℝ) * Real.log A + 2 * (D : ℝ) * Real.log c := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
  have hceil_m : ⌈8 * Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2⌉₊ ≤ m := by
    rw [Nat.ceil_le]
    have hlogc_sub : Real.log c ≤ c - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hc_ge1])
    have h64 : 64 * (D : ℝ) / t ^ 2 ≤ m₀ := by
      have h : 64 * (D : ℝ) ≤ 512 * (D : ℝ) * Real.log A := by nlinarith only [hD_ge1, hlogA_ge1]
      exact div_le_div_of_nonneg_right h (sq_nonneg t)
    have h480 : 480 * (D : ℝ) * Real.log A / t ^ 2 ≤ m₀ := by
      have h : 480 * (D : ℝ) * Real.log A ≤ 512 * (D : ℝ) * Real.log A := by
        nlinarith only [hD_ge1, hlogA_ge1]
      exact div_le_div_of_nonneg_right h (sq_nonneg t)
    calc 8 * Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2
        = 32 * Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) / t ^ 2 := by ring
      _ ≤ 32 * (15 * (D : ℝ) * Real.log A + 2 * (D : ℝ) * Real.log c) / t ^ 2 :=
          div_le_div_of_nonneg_right (by linarith only [hlogK]) (sq_nonneg t)
      _ = 480 * (D : ℝ) * Real.log A / t ^ 2 + (64 * (D : ℝ) / t ^ 2) * Real.log c := by ring
      _ ≤ m₀ + m₀ * (c - 1) :=
          add_le_add h480
            (mul_le_mul h64 hlogc_sub (Real.log_nonneg hc_ge1) (by linarith only [hm₀_ge512]))
      _ = (m : ℝ) := by linarith only [hm_eq]
  exact ⟨hm_pos, hM₀_pos, htail, hceil_m⟩

/-- **Theorem 9, Case (ii) (ball additive form)**: for any
subset `P` of `Metric.closedBall x₀ (r * σ)` in `EuclideanSpace ℝ (Fin D)` (`D > 0`), `σ > 0`,
`r > 0`, `t, δ ∈ (0, 1)`, and `m ≥ ⌈512 * D * Real.log (4 * D * (r + 1) / (t * δ)) / t ^ 2⌉₊`,
`rffMap m ω` approximates all pairwise squared Gaussian kernel distances on `P` within additive
error `t` with probability at least `1 - δ`. -/
theorem rffMap_uniform_additive_bounded_diam {D m : ℕ} (hD : 0 < D)
    {σ r t δ : ℝ} (hσ : 0 < σ) (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x₀ : EuclideanSpace ℝ (Fin D)} {P : Set (EuclideanSpace ℝ (Fin D))}
    (hP : P ⊆ Metric.closedBall x₀ (r * σ))
    (hm_bound : ⌈512 * (D : ℝ) * Real.log (4 * (D : ℝ) * (r + 1) / (t * δ)) / t ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
  let M₀ : ℝ := Real.sqrt (2 * (D : ℝ) * Real.log (4 * (D : ℝ) * (m : ℝ) / δ))
  let K : ℕ := ⌈32 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / t⌉₊ + 1
  obtain ⟨hm_pos, hM₀_pos, htail, hceil_K⟩ :=
    sample_complexity_bound_sufficient hD hr ht0 ht1 hδ0 hδ1 hm_bound rfl rfl
  let M : ℝ := M₀ / σ
  let η : ℝ := t / (16 * M + 16 / σ)
  have hM_pos : 0 < M := div_pos hM₀_pos hσ
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hM_bound : 4 * (D : ℝ) * (m : ℝ) * Real.exp (-(M * σ) ^ 2 / (2 * (D : ℝ))) ≤ δ := by
    have hMs : M * σ = M₀ := div_mul_cancel₀ _ hσ.ne'
    rw [hMs]
    exact htail
  have hη_bound : (8 * M + 8 / σ) * η ≤ t / 2 := by
    dsimp [η]
    have hden : 0 < 16 * M + 16 / σ := by positivity
    have heq : (8 * M + 8 / σ) * (t / (16 * M + 16 / σ)) = t / 2 := by
      calc (8 * M + 8 / σ) * (t / (16 * M + 16 / σ))
          = (t / 2) * ((16 * M + 16 / σ) / (16 * M + 16 / σ)) := by ring
        _ = t / 2 := by rw [div_self hden.ne', mul_one]
    exact heq.le
  obtain ⟨N, _, hN_card, hN_cover⟩ :=
    exists_finset_net_closedBall D x₀ (R := r * σ) hη_pos
  have hK_eq : ⌈2 * (r * σ) * Real.sqrt (D : ℝ) / η⌉₊ + 1 = K := by
    dsimp [K]
    congr 2
    dsimp [η, M]
    field_simp
    ring
  have hm_net : ⌈8 * Real.log ((N.card : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2⌉₊ ≤ m := by
    by_cases hN0 : N.card = 0
    · simp [hN0]
    · have hN_pos : 0 < (N.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hcard_le : (N.card : ℝ) ≤ ((K ^ D : ℕ) : ℝ) := by
        rw [← hK_eq]
        exact_mod_cast hN_card
      have harg_le : (N.card : ℝ) ^ 2 / (δ / 2) ≤ ((K ^ D : ℝ) ^ 2 / (δ / 2)) := by
        have hpow : (N.card : ℝ) ^ 2 ≤ (K ^ D : ℝ) ^ 2 := by
          simpa [Nat.cast_pow] using pow_le_pow_left₀ hN_pos.le hcard_le 2
        exact div_le_div_of_nonneg_right hpow (by positivity)
      have hlog_le : Real.log ((N.card : ℝ) ^ 2 / (δ / 2)) ≤
          Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) :=
        Real.log_le_log (by positivity) harg_le
      have hceil_le : ⌈8 * Real.log ((N.card : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2⌉₊ ≤
          ⌈8 * Real.log ((K ^ D : ℝ) ^ 2 / (δ / 2)) / (t / 2) ^ 2⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))
      exact hceil_le.trans hceil_K
  exact rffMap_uniform_additive_ball hD hm_pos hσ ht0 hδ0 hM_pos.le
    hM_bound hη_bound hP hN_cover hm_net

/-- **Theorem 9, Case (ii) (diameter additive form)**: for any set `P ⊆ EuclideanSpace ℝ (Fin D)`
(`D > 0`) satisfying `∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r` (`σ > 0`, `r > 0`), `t, δ ∈ (0, 1)`, and
`m ≥ ⌈512 * D * Real.log (4 * D * (r + 1) / (t * δ)) / t ^ 2⌉₊`, `rffMap m ω` approximates all
pairwise squared Gaussian kernel distances on `P` within additive error `t` with probability at
least `1 - δ`. -/
theorem rffMap_uniform_additive_diam {D m : ℕ} (hD : 0 < D)
    {σ r t δ : ℝ} (hσ : 0 < σ) (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : Set (EuclideanSpace ℝ (Fin D)))
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r)
    (hm_bound : ⌈512 * (D : ℝ) * Real.log (4 * (D : ℝ) * (r + 1) / (t * δ)) / t ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} := by
  by_cases hP_ne : P.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP_ne
    have hP_ball : P ⊆ Metric.closedBall x₀ (r * σ) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, ← div_le_iff₀ hσ]
      exact hdiam x hx x₀ hx₀
    exact rffMap_uniform_additive_bounded_diam hD hσ hr ht0 ht1 hδ0 hδ1 hP_ball hm_bound
  · rw [Set.not_nonempty_iff_eq_empty] at hP_ne
    subst hP_ne
    have huniv : {ω : Fin m → EuclideanSpace ℝ (Fin D) |
        ∀ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin D))), ∀ y ∈ (∅ : Set (EuclideanSpace ℝ (Fin D))),
          |‖rffMap m ω x - rffMap m ω y‖ ^ 2 - gaussianKernelDistSq σ x y| ≤ t} = Set.univ := by
      ext ω
      simp
    rw [huniv, probReal_univ]
    linarith

end BoundedDiameterConcentration

end Papers.arxiv_2301_03321
