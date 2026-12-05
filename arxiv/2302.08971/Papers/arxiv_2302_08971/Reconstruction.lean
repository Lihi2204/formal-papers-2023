module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simon-Christian Klein and Thomas Sonar, "Entropy-aware non-oscillatory high-order finite volume
methods using the Dafermos entropy rate criterion", arXiv:2302.08971 (v1),
https://arxiv.org/abs/2302.08971. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.08971/README.md. -/

public import Papers.arxiv_2302_08971.Preliminaries

/-!
# Reconstruction Indicators, Bounding Spheres, and Sphere Surface Discard

This module formalizes Section 3a (`3a_reconstruction.tex`) of Klein and Sonar
(`arXiv:2302.08971v1`):

1. **Classical state-jump conversion (`3a_reconstruction.tex` p. 1)**:
   - `classicalMidpoint` and `classicalJumpRadius` corresponding to
     $\mathcal{U} = \mathrm{conv}(u_l, u_r)$, proving `isChebyshevCenter_classicalMidpoint` and
     `chebyshevRadius_uIcc_eq_classicalJumpRadius`.
2. **Weighted variance indicator (`3a_reconstruction.tex` §3.1.1)**:
   - `weightedMean`, `unweightedMean`, and `varianceRadius`, proving `weightedMean_const`,
     `varianceRadius_nonneg`, `varianceRadius_const`, `varianceRadius_eq_zero_iff`, and the
     Chebyshev-radius upper bound `varianceRadius_unweighted_le_chebyshevRadius`.
3. **Bounding-sphere center and radius indicator (`3a_reconstruction.tex` §3.1.2)**:
   - `boundingSphereCenter` and `boundingSphereRadius` on `EuclideanSpace ℝ (Fin n)` built from
     `OptimalRecovery.exists_isChebyshevCenter_finset` and `IsChebyshevCenter.eq_of_isBounded`,
     proving `boundingSphereCenter_unique`, `boundingSphereCenter_mem_convexHull`,
     `boundingSphereRadius_eq_zero_iff`, and `boundingSphereRadius_le_infoRadius`.
4. **Sphere surface discard outlier removal (`3a_reconstruction.tex` §3.2)**:
   - `surfaceDiscardStep` and iterated `surfaceDiscardIter` using
     `OptimalRecovery.exists_mem_finset_dist_eq_chebyshevRadius`, proving radius monotonicity
     `chebyshevRadius_surfaceDiscardStep_le`, exact cardinality decay
     `card_surfaceDiscardIter`, and a concrete 5-point outlier-removal witness
     `surfaceDiscard_outlier_witness`.

## Main declarations

- `Papers.«arxiv-2302.08971».classicalMidpoint`
- `Papers.«arxiv-2302.08971».classicalJumpRadius`
- `Papers.«arxiv-2302.08971».weightedMean`
- `Papers.«arxiv-2302.08971».unweightedMean`
- `Papers.«arxiv-2302.08971».varianceRadius`
- `Papers.«arxiv-2302.08971».weightedMean_const`
- `Papers.«arxiv-2302.08971».varianceRadius_const`
- `Papers.«arxiv-2302.08971».varianceRadius_eq_zero_iff`
- `Papers.«arxiv-2302.08971».varianceRadius_unweighted_le_chebyshevRadius`
- `Papers.«arxiv-2302.08971».boundingSphereCenter`
- `Papers.«arxiv-2302.08971».boundingSphereRadius`
- `Papers.«arxiv-2302.08971».boundingSphereCenter_isChebyshevCenter`
- `Papers.«arxiv-2302.08971».boundingSphereCenter_unique`
- `Papers.«arxiv-2302.08971».boundingSphereCenter_mem_convexHull`
- `Papers.«arxiv-2302.08971».boundingSphereRadius_eq_zero_iff`
- `Papers.«arxiv-2302.08971».boundingSphereRadius_le_infoRadius`
- `Papers.«arxiv-2302.08971».surfaceDiscardStep`
- `Papers.«arxiv-2302.08971».surfaceDiscardIter`
- `Papers.«arxiv-2302.08971».chebyshevRadius_surfaceDiscardStep_le`
- `Papers.«arxiv-2302.08971».card_surfaceDiscardIter`
- `Papers.«arxiv-2302.08971».surfaceDiscard_outlier_witness`

## Source correspondence

- `3a_reconstruction.tex`:
  - §3.1 (`Choosing the admissible conserved variables`): `classicalMidpoint`,
    `classicalJumpRadius`.
  - §3.1.1 (`Using a weighted variance`): `weightedMean`, `unweightedMean`, `varianceRadius`,
    `weightedMean_const`, `varianceRadius_const`, `varianceRadius_eq_zero_iff`,
    `varianceRadius_unweighted_le_chebyshevRadius`.
  - §3.1.2 (`Using the bounding sphere`): `boundingSphereCenter`, `boundingSphereRadius`,
    `boundingSphereCenter_isChebyshevCenter`, `boundingSphereCenter_unique`,
    `boundingSphereCenter_mem_convexHull`, `boundingSphereRadius_eq_zero_iff`,
    `boundingSphereRadius_le_infoRadius`.
  - §3.2 (`Mixed recovery/radius indicator methods` — sphere surface discard):
    `surfaceDiscardStep`, `surfaceDiscardIter`, `chebyshevRadius_surfaceDiscardStep_le`,
    `card_surfaceDiscardIter`, `surfaceDiscard_outlier_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08971

open NumericalAnalysis.OptimalRecovery

/-! ### 1. Classical State-Jump Conversion -/

section ClassicalConversion

/-- Midpoint center $u_c = \frac{1}{2}(u_l + u_r)$ of a scalar jump interval. -/
noncomputable def classicalMidpoint (u_l u_r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u_l + u_r)

/-- Half-jump radius $\frac{1}{2}|u_r - u_l|$ of $\mathrm{conv}(u_l, u_r)$. -/
noncomputable def classicalJumpRadius (u_l u_r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |u_r - u_l|

theorem isChebyshevCenter_classicalMidpoint (u_l u_r : ℝ) :
    IsChebyshevCenter (Set.uIcc u_l u_r) (classicalMidpoint u_l u_r) := by
  simpa [classicalMidpoint, div_eq_inv_mul, mul_comm] using
    isChebyshevCenter_midpoint_uIcc u_l u_r

theorem chebyshevRadius_uIcc_eq_classicalJumpRadius (u_l u_r : ℝ) :
    chebyshevRadius (Set.uIcc u_l u_r) = classicalJumpRadius u_l u_r := by
  rw [chebyshevRadius_uIcc, classicalJumpRadius]
  ring

end ClassicalConversion

/-! ### 2. Weighted Variance Indicator (`3a_reconstruction.tex` §3.1.1) -/

section WeightedVariance

/-- Weighted mean $\bar{\mathcal{R}} = \frac{\sum_{k=1}^K w_k \mathcal{R}_k}{\sum_{k=1}^K w_k}$
of `K` scalar reconstructions. -/
noncomputable def weightedMean {K : ℕ} (R_val w : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, w j * R_val j) / (∑ j : Fin K, w j)

/-- Unweighted arithmetic mean $\frac{1}{K}\sum_{k=1}^K \mathcal{R}_k$. -/
noncomputable def unweightedMean {K : ℕ} (R_val : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, R_val j) / (K : ℝ)

theorem unweightedMean_eq_weightedMean_ones {K : ℕ} (R_val : Fin K → ℝ) :
    unweightedMean R_val = weightedMean R_val (fun _ ↦ 1) := by
  simp [unweightedMean, weightedMean]

/-- Constant preservation of `weightedMean` when `∑ j, w j ≠ 0`. -/
theorem weightedMean_const {K : ℕ} {w : Fin K → ℝ} (hw : ∑ j : Fin K, w j ≠ 0) (c : ℝ) :
    weightedMean (fun _ ↦ c) w = c := by
  rw [weightedMean, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ c hw]

/-- Variance-based information radius indicator (`3a_reconstruction.tex` §3.1.1):
$\mathcal{S}(\mathcal{I}u) = \sqrt{\frac{1}{K}\sum_{k=1}^K \frac{(\bar{\mathcal{R}} -
\mathcal{R}_k)^2}{K}}$. -/
noncomputable def varianceRadius {K : ℕ} (R_val w : Fin K → ℝ) : ℝ :=
  Real.sqrt ((∑ j : Fin K, (weightedMean R_val w - R_val j) ^ 2 / (K : ℝ)) / (K : ℝ))

theorem varianceRadius_nonneg {K : ℕ} (R_val w : Fin K → ℝ) :
    0 ≤ varianceRadius R_val w :=
  Real.sqrt_nonneg _

/-- Exact vanishing on constant reconstructions whenever `∑ j, w j ≠ 0`. -/
theorem varianceRadius_const {K : ℕ} {w : Fin K → ℝ} (hw : ∑ j : Fin K, w j ≠ 0) (c : ℝ) :
    varianceRadius (fun _ ↦ c) w = 0 := by
  simp [varianceRadius, weightedMean_const hw c]

/-- For nonzero total weight and `0 < K`, `varianceRadius R_val w = 0` holds if and only if all
`K` reconstructions agree. -/
theorem varianceRadius_eq_zero_iff {K : ℕ} (hK : 0 < K) (R_val : Fin K → ℝ) {w : Fin K → ℝ}
    (hw_sum : ∑ j : Fin K, w j ≠ 0) :
    varianceRadius R_val w = 0 ↔ ∀ i j : Fin K, R_val i = R_val j := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  constructor
  · intro hz
    have hnonneg_sum : 0 ≤ (∑ j : Fin K, (weightedMean R_val w - R_val j) ^ 2 / (K : ℝ)) /
        (K : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) hKpos.le) hKpos.le
    have hsq_zero : (∑ j : Fin K, (weightedMean R_val w - R_val j) ^ 2 / (K : ℝ)) / (K : ℝ) = 0 :=
      (Real.sqrt_eq_zero hnonneg_sum).mp hz
    have hsum_zero : ∑ j : Fin K, (weightedMean R_val w - R_val j) ^ 2 / (K : ℝ) = 0 :=
      (div_eq_zero_iff.mp hsq_zero).resolve_right hKpos.ne'
    have hterm_zero : ∀ j ∈ (Finset.univ : Finset (Fin K)),
        (weightedMean R_val w - R_val j) ^ 2 / (K : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (sq_nonneg _) hKpos.le).mp hsum_zero
    have hall_eq : ∀ j : Fin K, R_val j = weightedMean R_val w := by
      intro j
      have hj := (div_eq_zero_iff.mp (hterm_zero j (Finset.mem_univ j))).resolve_right hKpos.ne'
      linarith [sq_eq_zero_iff.mp hj]
    intro i j
    rw [hall_eq i, hall_eq j]
  · intro hall
    have h0 : Fin K := ⟨0, hK⟩
    have hconst : R_val = fun _ ↦ R_val h0 := funext fun j ↦ hall j h0
    rw [hconst]
    exact varianceRadius_const hw_sum (R_val h0)

/-- Upper bound for the unweighted variance indicator in terms of the Chebyshev radius of the
reconstructed point cloud: `varianceRadius R_val (fun _ ↦ 1) ≤ (Real.sqrt K)⁻¹ *
chebyshevRadius (Set.range R_val) ≤ chebyshevRadius (Set.range R_val)` for `1 ≤ K`. -/
theorem varianceRadius_unweighted_le_chebyshevRadius {K : ℕ} (hK : 1 ≤ K) (R_val : Fin K → ℝ) :
    varianceRadius R_val (fun _ ↦ 1) ≤
      (Real.sqrt K)⁻¹ * chebyshevRadius (Set.range R_val) ∧
      varianceRadius R_val (fun _ ↦ 1) ≤ chebyshevRadius (Set.range R_val) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hne : (Set.range R_val).Nonempty := ⟨R_val ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  have hbdd : Bornology.IsBounded (Set.range R_val) := (Set.finite_range R_val).isBounded
  let A := Set.range R_val
  have hmid : IsChebyshevCenter A ((sInf A + sSup A) / 2) :=
    isChebyshevCenter_midpoint_real hne hbdd
  have hvar_center :
      ∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2 ≤
        ∑ j : Fin K, ((sInf A + sSup A) / 2 - R_val j) ^ 2 := by
    let c := (sInf A + sSup A) / 2
    have hsum_mean : ∑ j : Fin K, (unweightedMean R_val - R_val j) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, unweightedMean]
      field_simp [hKpos.ne']
      ring
    have hexp : ∑ j : Fin K, (c - R_val j) ^ 2 =
        ∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2 +
          K * (c - unweightedMean R_val) ^ 2 := by
      have hterm : ∀ j : Fin K, (c - R_val j) ^ 2 =
          (unweightedMean R_val - R_val j) ^ 2 +
            2 * (c - unweightedMean R_val) * (unweightedMean R_val - R_val j) +
            (c - unweightedMean R_val) ^ 2 := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mean, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnonneg : 0 ≤ (K : ℝ) * (c - unweightedMean R_val) ^ 2 :=
      mul_nonneg hKpos.le (sq_nonneg _)
    linarith
  have hcenter_le : ∀ j : Fin K, ((sInf A + sSup A) / 2 - R_val j) ^ 2 ≤ chebyshevRadius A ^ 2 := by
    intro j
    have hd : |(sInf A + sSup A) / 2 - R_val j| ≤ chebyshevRadius A := by
      simpa [Real.dist_eq, A] using dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hmid ⟨j, rfl⟩
    rw [abs_le] at hd
    exact sq_le_sq' hd.1 hd.2
  have hsum_le : ∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2 ≤
      (K : ℝ) * chebyshevRadius A ^ 2 := by
    calc ∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2
        ≤ ∑ j : Fin K, ((sInf A + sSup A) / 2 - R_val j) ^ 2 := hvar_center
      _ ≤ ∑ _j : Fin K, chebyshevRadius A ^ 2 := Finset.sum_le_sum fun j _ ↦ hcenter_le j
      _ = (K : ℝ) * chebyshevRadius A ^ 2 := by simp
  have hrad_var : varianceRadius R_val (fun _ ↦ 1) ≤ (Real.sqrt K)⁻¹ * chebyshevRadius A := by
    rw [varianceRadius, ← unweightedMean_eq_weightedMean_ones]
    have hdiv : (∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2 / (K : ℝ)) / (K : ℝ) ≤
        chebyshevRadius A ^ 2 / (K : ℝ) := by
      calc (∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2 / (K : ℝ)) / (K : ℝ)
          = (∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2) / (K : ℝ) ^ 2 := by
              rw [← Finset.sum_div, div_div, sq]
        _ ≤ ((K : ℝ) * chebyshevRadius A ^ 2) / (K : ℝ) ^ 2 := by
              gcongr
        _ = chebyshevRadius A ^ 2 / (K : ℝ) := by
              field_simp [hKpos.ne']
    calc Real.sqrt ((∑ j : Fin K, (unweightedMean R_val - R_val j) ^ 2 / (K : ℝ)) / (K : ℝ))
        ≤ Real.sqrt (chebyshevRadius A ^ 2 / (K : ℝ)) := Real.sqrt_le_sqrt hdiv
      _ = chebyshevRadius A / Real.sqrt K := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (chebyshevRadius_nonneg A)]
      _ = (Real.sqrt K)⁻¹ * chebyshevRadius A := by rw [div_eq_inv_mul]
  refine ⟨hrad_var, hrad_var.trans ?_⟩
  have hK1 : (1 : ℝ) ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hinv : (Real.sqrt K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  simpa using mul_le_mul_of_nonneg_right hinv (chebyshevRadius_nonneg A)

end WeightedVariance

/-! ### 3. Bounding-Sphere Center and Radius Indicator (`3a_reconstruction.tex` §3.1.2) -/

section BoundingSphere

variable {n : ℕ}

/-- Bounding-sphere center (`3a_reconstruction.tex` §3.1.2) of `K` candidate reconstructions
`R_val : Fin K → EuclideanSpace ℝ (Fin n)` with `0 < K`. -/
noncomputable def boundingSphereCenter {K : ℕ} (hK : 0 < K)
    (R_val : Fin K → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image R_val
  have hF : F.Nonempty := ⟨R_val ⟨0, hK⟩, Finset.mem_image_of_mem R_val (Finset.mem_univ _)⟩
  exact (exists_isChebyshevCenter_finset hF).choose

/-- Bounding-sphere radius (`3a_reconstruction.tex` §3.1.2) of `K` candidate reconstructions
`R_val : Fin K → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def boundingSphereRadius {K : ℕ} (R_val : Fin K → EuclideanSpace ℝ (Fin n)) : ℝ :=
  chebyshevRadius (Set.range R_val)

theorem boundingSphereRadius_def {K : ℕ} (R_val : Fin K → EuclideanSpace ℝ (Fin n)) :
    boundingSphereRadius R_val = chebyshevRadius (Set.range R_val) :=
  rfl

theorem boundingSphereRadius_nonneg {K : ℕ} (R_val : Fin K → EuclideanSpace ℝ (Fin n)) :
    0 ≤ boundingSphereRadius R_val :=
  chebyshevRadius_nonneg _

/-- `boundingSphereCenter hK R_val` is a Chebyshev center of `Set.range R_val`. -/
theorem boundingSphereCenter_isChebyshevCenter {K : ℕ} (hK : 0 < K)
    (R_val : Fin K → EuclideanSpace ℝ (Fin n)) :
    IsChebyshevCenter (Set.range R_val) (boundingSphereCenter hK R_val) := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image R_val
  have hF : F.Nonempty := ⟨R_val ⟨0, hK⟩, Finset.mem_image_of_mem R_val (Finset.mem_univ _)⟩
  have hF_eq : (F : Set (EuclideanSpace ℝ (Fin n))) = Set.range R_val := by
    ext x
    simp [F]
  rw [← hF_eq]
  exact (exists_isChebyshevCenter_finset hF).choose_spec

/-- Uniqueness of the bounding-sphere center in `EuclideanSpace ℝ (Fin n)`. -/
theorem boundingSphereCenter_unique {K : ℕ} (hK : 0 < K)
    (R_val : Fin K → EuclideanSpace ℝ (Fin n)) {c : EuclideanSpace ℝ (Fin n)}
    (hc : IsChebyshevCenter (Set.range R_val) c) :
    c = boundingSphereCenter hK R_val := by
  have hne : (Set.range R_val).Nonempty := ⟨R_val ⟨0, hK⟩, ⟨0, hK⟩, rfl⟩
  have hbdd : Bornology.IsBounded (Set.range R_val) := (Set.finite_range R_val).isBounded
  exact hc.eq_of_isBounded hne hbdd (boundingSphereCenter_isChebyshevCenter hK R_val)

/-- The bounding-sphere center always lies in the convex hull of the candidate reconstructions. -/
theorem boundingSphereCenter_mem_convexHull {K : ℕ} (hK : 0 < K)
    (R_val : Fin K → EuclideanSpace ℝ (Fin n)) :
    boundingSphereCenter hK R_val ∈ convexHull ℝ (Set.range R_val) := by
  let A := Set.range R_val
  let C := convexHull ℝ A
  have hc := boundingSphereCenter_isChebyshevCenter hK R_val
  have hAne : A.Nonempty := ⟨R_val ⟨0, hK⟩, ⟨0, hK⟩, rfl⟩
  have hAbdd : Bornology.IsBounded A := (Set.finite_range R_val).isBounded
  have hCcomp : IsCompact C := (Set.finite_range R_val).isCompact_convexHull ℝ
  have hCne : C.Nonempty := hAne.mono (subset_convexHull ℝ A)
  have hCbdd : Bornology.IsBounded C := hCcomp.isBounded
  have hC_center : IsChebyshevCenter C (boundingSphereCenter hK R_val) := by
    have hrad_le : chebyshevERadius A ≤ chebyshevERadius C :=
      chebyshevERadius_mono (subset_convexHull ℝ A)
    have hball : C ⊆ Metric.closedBall (boundingSphereCenter hK R_val) (chebyshevRadius A) := by
      refine convexHull_min (fun a ha ↦ ?_) (convex_closedBall _ _)
      rw [Metric.mem_closedBall, dist_comm]
      exact dist_le_chebyshevRadius_of_isChebyshevCenter hAbdd hc ha
    have hecc_le : chebyshevEccentricity C (boundingSphereCenter hK R_val) ≤
        chebyshevERadius A := by
      rw [chebyshevEccentricity_def]
      refine iSup₂_le fun y hy ↦ ?_
      have hd : dist (boundingSphereCenter hK R_val) y ≤ chebyshevRadius A := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp (hball hy)
      calc edist (boundingSphereCenter hK R_val) y
          = ENNReal.ofReal (dist (boundingSphereCenter hK R_val) y) := edist_dist _ _
        _ ≤ ENNReal.ofReal (chebyshevRadius A) := ENNReal.ofReal_le_ofReal hd
        _ = chebyshevERadius A := ofReal_chebyshevRadius hAbdd
    exact le_antisymm (hecc_le.trans hrad_le) (chebyshevERadius_le_chebyshevEccentricity C _)
  exact hC_center.mem_of_isClosed_convex hCne hCbdd hCcomp.isClosed (convex_convexHull ℝ A)

/-- For `0 < K`, `boundingSphereRadius R_val = 0` holds if and only if all `K` reconstructions
agree. -/
theorem boundingSphereRadius_eq_zero_iff {K : ℕ} (hK : 0 < K)
    (R_val : Fin K → EuclideanSpace ℝ (Fin n)) :
    boundingSphereRadius R_val = 0 ↔ ∀ i j : Fin K, R_val i = R_val j := by
  have hbdd : Bornology.IsBounded (Set.range R_val) := (Set.finite_range R_val).isBounded
  constructor
  · intro hz i j
    have hc := boundingSphereCenter_isChebyshevCenter hK R_val
    have hi := dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc ⟨i, rfl⟩
    have hj := dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc ⟨j, rfl⟩
    rw [← boundingSphereRadius, hz, dist_le_zero] at hi hj
    rw [← hi, ← hj]
  · intro hall
    have h0 : Fin K := ⟨0, hK⟩
    have hset : Set.range R_val = {R_val h0} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨j, rfl⟩; exact hall j h0, fun hx ↦ ⟨h0, hx.symm⟩⟩
    rw [boundingSphereRadius, hset, chebyshevRadius_singleton]

/-- Consistency with the radius of information (`3a_reconstruction.tex` §3.1.2): if every
candidate reconstruction `R_val j` lies in the admissible target value set `targetValueSet S I W z`
and `infoERadius S I W < ⊤`, then `boundingSphereRadius R_val ≤ infoRadius S I W`. -/
theorem boundingSphereRadius_le_infoRadius {V Y : Type*}
    {S : V → EuclideanSpace ℝ (Fin n)} {I : V → Y} {W : Set V} {z : Y}
    (hz : z ∈ I '' W) (hfin : infoERadius S I W < ⊤)
    {K : ℕ} (R_val : Fin K → EuclideanSpace ℝ (Fin n))
    (hmem : ∀ j : Fin K, R_val j ∈ targetValueSet S I W z) :
    boundingSphereRadius R_val ≤ infoRadius S I W := by
  have hsub : Set.range R_val ⊆ targetValueSet S I W z := by
    rintro _ ⟨j, rfl⟩
    exact hmem j
  have hle_rad : chebyshevERadius (targetValueSet S I W z) ≤ infoERadius S I W := by
    rw [infoERadius_def]
    exact le_iSup₂ (f := fun z _ ↦ chebyshevERadius (targetValueSet S I W z)) z hz
  have he : chebyshevERadius (Set.range R_val) ≤ infoERadius S I W :=
    (chebyshevERadius_mono hsub).trans hle_rad
  rw [boundingSphereRadius, chebyshevRadius_def, infoRadius_def]
  exact ENNReal.toReal_mono hfin.ne he

end BoundingSphere

/-! ### 4. Sphere Surface Discard Outlier Removal (`3a_reconstruction.tex` §3.2) -/

section SurfaceDiscard

variable {n : ℕ}

/-- One step of sphere-surface outlier discard (`3a_reconstruction.tex` §3.2): when `2 ≤ A.card`,
removes one point `a ∈ A` lying on the boundary of the minimum enclosing ball of `A`. -/
noncomputable def surfaceDiscardStep (A : Finset (EuclideanSpace ℝ (Fin n))) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if h : 2 ≤ A.card then
    let hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let hc := (exists_isChebyshevCenter_finset hAne).choose_spec
    A.erase (exists_mem_finset_dist_eq_chebyshevRadius hAne hc).choose
  else A

/-- Iterated `m`-step sphere-surface discard. -/
noncomputable def surfaceDiscardIter (m : ℕ) (A : Finset (EuclideanSpace ℝ (Fin n))) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  Nat.iterate surfaceDiscardStep m A

theorem surfaceDiscardStep_subset (A : Finset (EuclideanSpace ℝ (Fin n))) :
    surfaceDiscardStep A ⊆ A := by
  classical
  dsimp [surfaceDiscardStep]
  split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

/-- Monotonicity of the bounding-sphere radius under sphere-surface outlier discard. -/
theorem chebyshevRadius_surfaceDiscardStep_le (A : Finset (EuclideanSpace ℝ (Fin n))) :
    chebyshevRadius (surfaceDiscardStep A : Set (EuclideanSpace ℝ (Fin n))) ≤
      chebyshevRadius (A : Set (EuclideanSpace ℝ (Fin n))) :=
  chebyshevRadius_mono (by exact_mod_cast surfaceDiscardStep_subset A) A.finite_toSet.isBounded

private theorem surfaceDiscardStep_of_two_le {A : Finset (EuclideanSpace ℝ (Fin n))}
    (h : 2 ≤ A.card) :
    ∃ c a, IsChebyshevCenter (A : Set (EuclideanSpace ℝ (Fin n))) c ∧ a ∈ A ∧
      dist c a = chebyshevRadius (A : Set (EuclideanSpace ℝ (Fin n))) ∧
      surfaceDiscardStep A = A.erase a := by
  classical
  have hpos : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two h)
  let c := (exists_isChebyshevCenter_finset hpos).choose
  have hc : IsChebyshevCenter (A : Set (EuclideanSpace ℝ (Fin n))) c :=
    (exists_isChebyshevCenter_finset hpos).choose_spec
  let a := (exists_mem_finset_dist_eq_chebyshevRadius hpos hc).choose
  have ha := (exists_mem_finset_dist_eq_chebyshevRadius hpos hc).choose_spec
  refine ⟨c, a, hc, ha.1, ha.2, ?_⟩
  simp only [surfaceDiscardStep, h, ↓reduceDIte]
  rfl

theorem card_surfaceDiscardStep {A : Finset (EuclideanSpace ℝ (Fin n))} (h : 2 ≤ A.card) :
    (surfaceDiscardStep A).card = A.card - 1 := by
  obtain ⟨_, a, _, ha, _, heq⟩ := surfaceDiscardStep_of_two_le h
  rw [heq]
  exact Finset.card_erase_of_mem ha

/-- Exact cardinality tracking for `m` steps of sphere-surface discard: as long as `m + 1 ≤ A.card`,
`surfaceDiscardIter m A` retains `A.card - m` elements (hence at least `2` when `m + 2 ≤ A.card`),
while discarding `A.card - 1` elements collapses the set to a singleton of radius `0`. -/
theorem card_surfaceDiscardIter {A : Finset (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (hm : m + 1 ≤ A.card) :
    (surfaceDiscardIter m A).card = A.card - m := by
  induction m generalizing A with
  | zero => simp [surfaceDiscardIter]
  | succ k ih =>
    rw [surfaceDiscardIter, Function.iterate_succ_apply']
    have hk : k + 1 ≤ A.card := by omega
    have hcard_k : (surfaceDiscardIter k A).card = A.card - k := ih hk
    rw [← surfaceDiscardIter]
    have h2 : 2 ≤ (surfaceDiscardIter k A).card := by omega
    rw [card_surfaceDiscardStep h2, hcard_k]
    omega

/-- Discarding all but one element collapses the bounding-sphere radius to `0`
(`3a_reconstruction.tex` line 104). -/
theorem chebyshevRadius_surfaceDiscardIter_singleton {A : Finset (EuclideanSpace ℝ (Fin n))}
    (hA : A.Nonempty) :
    chebyshevRadius (surfaceDiscardIter (A.card - 1) A : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have h1 : (A.card - 1) + 1 ≤ A.card := by have := hA.card_pos; omega
  have hcard : (surfaceDiscardIter (A.card - 1) A).card = 1 := by
    rw [card_surfaceDiscardIter h1]
    have := hA.card_pos
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha, Finset.coe_singleton, chebyshevRadius_singleton]

/-- Canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)` for scalar witness constructions.
-/
noncomputable def embed1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  x • EuclideanSpace.single 0 (1 : ℝ)

@[simp, grind =]
theorem dist_embed1D (x y : ℝ) : dist (embed1D x) (embed1D y) = |x - y| := by
  rw [dist_eq_norm, embed1D, embed1D, ← sub_smul, norm_smul, Real.norm_eq_abs,
    PiLp.norm_single, norm_one, mul_one]

/-- Concrete 5-point outlier-removal witness (`3a_reconstruction.tex` §3.2): given four clustered
estimates `0, 1/10, 1/5, 3/10` and one shock-contaminated outlier `10` in
`EuclideanSpace ℝ (Fin 1)`, one step of `surfaceDiscardStep` reduces the cardinality from `5` to `4`
and strictly reduces the bounding-sphere radius from `5` (to `3/20` if the outlier `10` is
discarded, or `99/20` if `0` is discarded). -/
theorem surfaceDiscard_outlier_witness :
    let A : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {embed1D 0, embed1D (1 / 10), embed1D (2 / 10), embed1D (3 / 10), embed1D 10}
    A.card = 5 ∧
      chebyshevRadius (A : Set (EuclideanSpace ℝ (Fin 1))) = 5 ∧
      (surfaceDiscardStep A).card = 4 ∧
      chebyshevRadius (surfaceDiscardStep A : Set (EuclideanSpace ℝ (Fin 1))) < 5 := by
  intro A
  have hinj : Function.Injective embed1D := by
    intro x y h
    have hd : dist (embed1D x) (embed1D y) = 0 := by rw [h, dist_self]
    rw [dist_embed1D] at hd
    linarith [abs_eq_zero.mp hd]
  have hcardA : A.card = 5 := by
    have h1 : embed1D 0 ∉
        ({embed1D (1 / 10), embed1D (2 / 10), embed1D (3 / 10), embed1D 10} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff]
      norm_num
    have h2 : embed1D (1 / 10) ∉
        ({embed1D (2 / 10), embed1D (3 / 10), embed1D 10} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff]
      norm_num
    have h3 : embed1D (2 / 10) ∉ ({embed1D (3 / 10), embed1D 10} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff]
      norm_num
    have h4 : embed1D (3 / 10) ∉ ({embed1D 10} : Finset _) := by
      simp only [Finset.mem_singleton, hinj.eq_iff]
      norm_num
    dsimp [A]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  have hA_ne : A.Nonempty := ⟨embed1D 0, by simp [A]⟩
  have hA_bdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 1))) := A.finite_toSet.isBounded
  have hradA : chebyshevRadius (A : Set (EuclideanSpace ℝ (Fin 1))) = 5 := by
    refine le_antisymm ?_ ?_
    · refine chebyshevRadius_le_of_forall_dist_le (y := embed1D 5) (by norm_num) ?_
      intro a ha
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rw [dist_embed1D] <;> norm_num
    · have hd := Metric.dist_le_diam_of_mem hA_bdd (x := embed1D 0) (y := embed1D 10)
        (by simp [A]) (by simp [A])
      rw [dist_embed1D] at hd
      have h2 := diam_le_two_mul_chebyshevRadius hA_bdd
      norm_num at hd
      linarith
  have hc5 : IsChebyshevCenter (A : Set (EuclideanSpace ℝ (Fin 1))) (embed1D 5) := by
    rw [isChebyshevCenter_iff_real hA_bdd, hradA]
    intro a ha
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rw [dist_embed1D] <;> norm_num
  have hcard_step : (surfaceDiscardStep A).card = 4 := by
    rw [card_surfaceDiscardStep (by omega), hcardA]
  have hlt : chebyshevRadius (surfaceDiscardStep A : Set (EuclideanSpace ℝ (Fin 1))) < 5 := by
    obtain ⟨c, a, hc, ha_mem, hdist_a, heq_step⟩ :=
      surfaceDiscardStep_of_two_le (by omega : 2 ≤ A.card)
    have hc_eq : c = embed1D 5 := hc.eq_of_isBounded hA_ne hA_bdd hc5
    have hdist : dist (embed1D 5) a = 5 := by
      rw [← hc_eq, hdist_a, hradA]
    rw [heq_step]
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha_mem
    have ha_cases : a = embed1D 0 ∨ a = embed1D 10 := by
      rcases ha_mem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [dist_embed1D] at hdist; norm_num at hdist
      · rw [dist_embed1D] at hdist; norm_num at hdist
      · rw [dist_embed1D] at hdist; norm_num at hdist
      · exact Or.inr rfl
    rcases ha_cases with rfl | rfl
    · have hle : chebyshevRadius (A.erase (embed1D 0) : Set (EuclideanSpace ℝ (Fin 1))) ≤
          99 / 20 := by
        refine chebyshevRadius_le_of_forall_dist_le (y := embed1D (101 / 20)) (by norm_num) ?_
        intro x hx
        rw [Finset.mem_coe, Finset.mem_erase] at hx
        rcases hx with ⟨hxne, hxA⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hxne
        · rw [dist_embed1D]; norm_num
        · rw [dist_embed1D]; norm_num
        · rw [dist_embed1D]; norm_num
        · rw [dist_embed1D]; norm_num
      linarith
    · have hle : chebyshevRadius (A.erase (embed1D 10) : Set (EuclideanSpace ℝ (Fin 1))) ≤
          3 / 20 := by
        refine chebyshevRadius_le_of_forall_dist_le (y := embed1D (3 / 20)) (by norm_num) ?_
        intro x hx
        rw [Finset.mem_coe, Finset.mem_erase] at hx
        rcases hx with ⟨hxne, hxA⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl | rfl | rfl | rfl
        · rw [dist_embed1D]; norm_num
        · rw [dist_embed1D]; norm_num
        · rw [dist_embed1D]; norm_num
        · rw [dist_embed1D]; norm_num
        · exact absurd rfl hxne
      linarith
  exact ⟨hcardA, hradA, hcard_step, hlt⟩

end SurfaceDiscard

end Papers.arxiv_2302_08971
