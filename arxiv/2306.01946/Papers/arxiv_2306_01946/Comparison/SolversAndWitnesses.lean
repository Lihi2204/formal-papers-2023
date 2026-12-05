/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Mathlib.Probability.HasLawExists
public import Papers.arxiv_2306_01946.Comparison.SingularVectorRD
public import Papers.arxiv_2306_01946.SGDAS.Algorithm
public import Papers.arxiv_2306_01946.Sampling.ContinuousLaws
public import Papers.arxiv_2306_01946.Sampling.DiscreteLaws
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Pointwise Solver Comparisons, Spherical–Normal Equivalence, and Joint Witnesses

Formalization of the Section 5 solver comparison properties and
concrete joint intended-domain consistency witnesses for Section 4:

1. **Pointwise RD vs. SGDAS residual optimality**: for every `(A, b, τ, v, x)`,
   `‖A (rdStep A b v x) - b‖ ≤ ‖A (sgdasStep A b τ v x) - b‖`.
2. **Directional-marginal invariance and spherical–normal equivalence**: pathwise 0-homogeneity
   `rdIter_eq_of_smul_ne_zero`, directional pushforward invariance
   `map_rdIter_eq_of_map_sphereDirection`, and exact iterate-law equality
   `map_rdIter_stdGaussian_eq_scaledSphereMeasure` between `stdGaussian` and `scaledSphereMeasure d`
   (together with preconditioner invariance `rdPrecondMatrix_eq_of_map_sphereDirection`).
3. **Joint intended-domain non-vacuity witnesses**: `comparison_joint_singvec_rademacher_witness`
   and `comparison_joint_singvec_coord_witness` instantiating `\label{thm:conv-singvec-lw}`, and
   `semiconvergence_comparison_of_le` on
   `A = !![2, 1; 1, 2]`.

## Main declarations

- **Pointwise comparison**: `norm_toEuclideanLin_rdStep_sub_sq_le_sgdasStep`,
  `norm_toEuclideanLin_rdStep_sub_le_sgdasStep`.
- **Directional invariance & spherical–normal equivalence**: `rdIter_eq_of_smul_ne_zero`,
  `rdIter_eq_sphereDirection_of_ne_zero`, `map_rdIter_eq_map_trajRec`,
  `map_rdIter_eq_of_map_sphereDirection`, `map_rdIter_stdGaussian_eq_scaledSphereMeasure`,
  `rdPrecondMatrix_eq_of_map_sphereDirection`.
- **Joint witnesses**: `comparison_joint_singvec_rademacher_witness`,
  `comparison_joint_singvec_coord_witness`.

## Source correspondence (`ip_article.tex`)

- Section `\label{sec:comparison}` (lines 1110–1170): exact line-search optimality over `sgdasStep`
  and rotational/radial invariance of Random Descent under normal vs. spherical directions.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2306_01946

section SolverComparisons

/-- Pointwise squared-residual comparison between Random Descent and SGDAS:
`‖A (rdStep A b v x) - b‖ ^ 2 ≤ ‖A (sgdasStep A b τ v x) - b‖ ^ 2` for all `τ, v, x`. -/
theorem norm_toEuclideanLin_rdStep_sub_sq_le_sgdasStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ≤
      ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ ^ 2 := by
  have hstep := norm_toEuclideanLin_rdStep_sub_sq_le A b v x
    (-(τ * ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ))
  simpa only [sgdasStep_apply, neg_smul, sub_eq_add_neg] using hstep

/-- Pointwise residual comparison between Random Descent and SGDAS:
`‖A (rdStep A b v x) - b‖ ≤ ‖A (sgdasStep A b τ v x) - b‖` for all `τ, v, x`. -/
theorem norm_toEuclideanLin_rdStep_sub_le_sgdasStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (τ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin (rdStep A b v x) - b‖ ≤
      ‖A.toEuclideanLin (sgdasStep A b τ v x) - b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_toEuclideanLin_rdStep_sub_sq_le_sgdasStep A b τ v x)

/-- Pathwise 0-homogeneity of `rdIter`: rescaling every step direction `j < k` by a nonzero
scalar `c j ω ≠ 0` leaves `rdIter` unchanged. -/
theorem rdIter_eq_of_smul_ne_zero {m d : ℕ} {Ω : Type*} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (X Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (c : ℕ → Ω → ℝ) {k : ℕ} {ω : Ω}
    (hc : ∀ j < k, c j ω ≠ 0) (hY : ∀ j < k, Y j ω = c j ω • X j ω) :
    rdIter A b v₀ Y k ω = rdIter A b v₀ X k ω := by
  induction k with
  | zero => simp [rdIter_zero]
  | succ k ih =>
      rw [rdIter_succ, rdIter_succ,
        ih (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hY j (Nat.lt_succ_of_lt hj)),
        hY k (Nat.lt_succ_self k)]
      exact rdStep_smul_right A b _ (X k ω) (hc k (Nat.lt_succ_self k))

/-- Pathwise normalization invariance of `rdIter` along `sphereDirection e` on
`{ω | ∀ j < k, X j ω ≠ 0}`. -/
theorem rdIter_eq_sphereDirection_of_ne_zero {m d : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {k : ℕ} {ω : Ω}
    (hX : ∀ j < k, X j ω ≠ 0) :
    rdIter A b v₀ (fun j ω' ↦ (sphereDirection e (X j ω') : EuclideanSpace ℝ (Fin d))) k ω =
      rdIter A b v₀ X k ω := by
  refine (rdIter_eq_of_smul_ne_zero A b v₀
    (fun j ω' ↦ (sphereDirection e (X j ω') : EuclideanSpace ℝ (Fin d))) X
    (fun j ω' ↦ ‖X j ω'‖) (fun j hj ↦ norm_ne_zero_iff.mpr (hX j hj)) ?_).symm
  intro j _
  exact (norm_smul_sphereDirection e (X j ω)).symm

/-- For any i.i.d. sequence `X` with marginal `μ`, the law of `rdIter A b v₀ X k` equals the
pushforward of `Measure.pi (fun _ : Fin k ↦ μ)` along `trajRec`. -/
theorem map_rdIter_eq_map_trajRec {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    P.map (rdIter A b v₀ X k) =
      (Measure.pi fun _ : Fin k ↦ μ).map (trajRec (fun _ v x ↦ rdStep A b v x) v₀ k) := by
  have hind_fin : iIndepFun (fun (i : Fin k) ω ↦ X i.1 ω) P := hind.precomp Fin.val_injective
  have hpi : HasLaw (fun ω (i : Fin k) ↦ X i.1 ω) (Measure.pi fun _ : Fin k ↦ μ) P :=
    hind_fin.hasLaw_pi fun i ↦ hX i.1
  have hΦ : Measurable (trajRec (fun _ v x ↦ rdStep A b v x) v₀ k) :=
    measurable_trajRec (fun _ ↦ measurable_rdStep A b) v₀ k
  have hpref : AEMeasurable (fun ω (i : Fin k) ↦ X i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX i.1).aemeasurable
  have heq : rdIter A b v₀ X k =
      trajRec (fun _ v x ↦ rdStep A b v x) v₀ k ∘ fun ω (i : Fin k) ↦ X i.1 ω := by
    ext ω; rw [rdIter_def, seqIter_eq_trajRec]; rfl
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hpref, hpi.map_eq]

private lemma ae_ne_zero_of_measure_singleton_zero {α : Type*} [MeasurableSpace α] [Zero α]
    {μ : Measure α} (h0 : μ {0} = 0) : ∀ᵐ x ∂μ, x ≠ 0 := by
  rw [ae_iff]
  simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using h0

/-- Any two i.i.d. sampling processes whose marginals assign zero mass to `0` and have the same
directional pushforward `μ.map (sphereDirection e)` induce identical `rdIter` laws at every step
`k`. -/
theorem map_rdIter_eq_of_map_sphereDirection {m d : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (h0₁ : μ₁ {0} = 0) (h0₂ : μ₂ {0} = 0)
    (hdir : μ₁.map (sphereDirection e) = μ₂.map (sphereDirection e))
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin d)} {X₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hind₁ : iIndepFun X₁ P₁) (hX₁ : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (hind₂ : iIndepFun X₂ P₂) (hX₂ : ∀ i, HasLaw (X₂ i) μ₂ P₂) (k : ℕ) :
    P₁.map (rdIter A b v₀ X₁ k) = P₂.map (rdIter A b v₀ X₂ k) := by
  let dirMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (sphereDirection e x : EuclideanSpace ℝ (Fin d))
  have hdirMap : Measurable dirMap :=
    continuous_subtype_val.measurable.comp (measurable_sphereDirection e)
  let U₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin d) := fun j ω ↦ dirMap (X₁ j ω)
  let U₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin d) := fun j ω ↦ dirMap (X₂ j ω)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μ₁.map (sphereDirection e)).map Subtype.val
  have hν₂ : (μ₂.map (sphereDirection e)).map Subtype.val = ν := by dsimp only [ν]; rw [hdir]
  have hU₁_law (i : ℕ) : HasLaw (U₁ i) ν P₁ := by
    have hcomp := (HasLaw.comp ⟨(measurable_sphereDirection e).aemeasurable, rfl⟩ (hX₁ i))
    exact HasLaw.comp ⟨continuous_subtype_val.measurable.aemeasurable, rfl⟩ hcomp
  have hU₂_law (i : ℕ) : HasLaw (U₂ i) ν P₂ := by
    have hcomp := (HasLaw.comp ⟨(measurable_sphereDirection e).aemeasurable, rfl⟩ (hX₂ i))
    exact hν₂ ▸ HasLaw.comp ⟨continuous_subtype_val.measurable.aemeasurable, rfl⟩ hcomp
  have hU₁_ind : iIndepFun U₁ P₁ :=
    hind₁.comp (fun _ ↦ dirMap) (fun _ ↦ hdirMap)
  have hU₂_ind : iIndepFun U₂ P₂ :=
    hind₂.comp (fun _ ↦ dirMap) (fun _ ↦ hdirMap)
  have hae₁ : rdIter A b v₀ U₁ k =ᵐ[P₁] rdIter A b v₀ X₁ k := by
    have hne : ∀ j : Fin k, ∀ᵐ ω ∂P₁, X₁ j.1 ω ≠ 0 := fun j ↦
      ((hX₁ j.1).ae_iff (by fun_prop)).mpr (ae_ne_zero_of_measure_singleton_zero h0₁)
    rw [← ae_all_iff] at hne
    filter_upwards [hne] with ω hω
    exact rdIter_eq_sphereDirection_of_ne_zero A b v₀ e X₁ fun j hj ↦ hω ⟨j, hj⟩
  have hae₂ : rdIter A b v₀ U₂ k =ᵐ[P₂] rdIter A b v₀ X₂ k := by
    have hne : ∀ j : Fin k, ∀ᵐ ω ∂P₂, X₂ j.1 ω ≠ 0 := fun j ↦
      ((hX₂ j.1).ae_iff (by fun_prop)).mpr (ae_ne_zero_of_measure_singleton_zero h0₂)
    rw [← ae_all_iff] at hne
    filter_upwards [hne] with ω hω
    exact rdIter_eq_sphereDirection_of_ne_zero A b v₀ e X₂ fun j hj ↦ hω ⟨j, hj⟩
  rw [← Measure.map_congr hae₁, ← Measure.map_congr hae₂,
    map_rdIter_eq_map_trajRec A b v₀ hU₁_ind hU₁_law k,
    map_rdIter_eq_map_trajRec A b v₀ hU₂_ind hU₂_law k]

private lemma stdGaussian_singleton_zero {d : ℕ} [NeZero d] :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {0} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by simp
  simp [hvol]

private lemma scaledSphereMeasure_singleton_zero {d : ℕ} [NeZero d] :
    scaledSphereMeasure d {0} = 0 := by
  have hne : ∀ᵐ x ∂scaledSphereMeasure d, x ≠ 0 := by
    filter_upwards [ae_norm_sq_scaledSphereMeasure d] with x hx h0
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    simp [h0] at hx
    linarith
  simpa only [ae_iff, not_ne_iff, Set.ofPred_eq_eq_singleton] using hne

/-- Spherical vs. Normal Random Descent equivalence: for `[NeZero d]`, Random Descent driven by
i.i.d. `stdGaussian` directions induces the exact same iterate law at every step `k` as Random
Descent driven by i.i.d. `scaledSphereMeasure d` directions. -/
theorem map_rdIter_stdGaussian_eq_scaledSphereMeasure {m d : ℕ} [NeZero d]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin d)} {X₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hind₁ : iIndepFun X₁ P₁)
    (hX₁ : ∀ i, HasLaw (X₁ i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P₁)
    (hind₂ : iIndepFun X₂ P₂)
    (hX₂ : ∀ i, HasLaw (X₂ i) (scaledSphereMeasure d) P₂) (k : ℕ) :
    P₁.map (rdIter A b v₀ X₁ k) = P₂.map (rdIter A b v₀ X₂ k) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hdir : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (sphereDirection e) =
      (scaledSphereMeasure d).map (sphereDirection e) := by
    rw [stdGaussian_map_sphereDirection e, scaledSphereMeasure_map_sphereDirection d e]
  exact map_rdIter_eq_of_map_sphereDirection A b v₀ e
    stdGaussian_singleton_zero scaledSphereMeasure_singleton_zero hdir hind₁ hX₁ hind₂ hX₂ k

/-- Any two distributions giving zero mass to `0` and sharing the same directional marginal
`μ.map (sphereDirection e)` preserve entrywise existence of `rdPrecondMatrix A` and yield the
exact same matrix `rdPrecondMatrix A μ`. -/
theorem rdPrecondMatrix_eq_of_map_sphereDirection {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (h0₁ : μ₁ {0} = 0) (h0₂ : μ₂ {0} = 0)
    (hdir : μ₁.map (sphereDirection e) = μ₂.map (sphereDirection e))
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ₁) :
    (∀ i j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ₂) ∧
      rdPrecondMatrix A μ₁ = rdPrecondMatrix A μ₂ := by
  let φ (i j : Fin d) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun u ↦
    (u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j /
      ‖A.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hφ_meas (i j : Fin d) : Measurable (φ i j) := by
    have hi : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (u : EuclideanSpace ℝ (Fin d)) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    have hj : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (u : EuclideanSpace ℝ (Fin d)) j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
    exact (hi.mul hj).measurable.div ((hlin.comp continuous_subtype_val).norm.pow 2).measurable
  have hhom (i j : Fin d) : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      x i * x j / ‖A.toEuclideanLin x‖ ^ 2 = φ i j (sphereDirection e x) := fun x hx ↦ by
    set u := sphereDirection e x
    have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    conv_lhs => rw [← norm_smul_sphereDirection e x]
    simp only [PiLp.smul_apply, smul_eq_mul, map_smul, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), mul_pow]
    by_cases hAu : ‖A.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ = 0
    · simp [φ, u, hAu]
    · dsimp only [φ, u]; field_simp [hr_ne, hAu]
  have hae₁ (i j : Fin d) :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) =ᵐ[μ₁]
        fun x ↦ φ i j (sphereDirection e x) := by
    filter_upwards [ae_ne_zero_of_measure_singleton_zero h0₁] with x hx; exact hhom i j x hx
  have hae₂ (i j : Fin d) :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) =ᵐ[μ₂]
        fun x ↦ φ i j (sphereDirection e x) := by
    filter_upwards [ae_ne_zero_of_measure_singleton_zero h0₂] with x hx; exact hhom i j x hx
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have h1 := (hM_int i j).congr (hae₁ i j)
    have hmap := (integrable_map_measure (hφ_meas i j).aestronglyMeasurable
      (measurable_sphereDirection e).aemeasurable).mpr h1
    rw [hdir] at hmap
    exact ((integrable_map_measure (hφ_meas i j).aestronglyMeasurable
      (measurable_sphereDirection e).aemeasurable).mp hmap).congr (hae₂ i j).symm
  · ext i j; rw [rdPrecondMatrix_apply, rdPrecondMatrix_apply,
      integral_congr_ae (hae₁ i j), integral_congr_ae (hae₂ i j),
      ← integral_map (measurable_sphereDirection e).aemeasurable
        (hφ_meas i j).aestronglyMeasurable,
      ← integral_map (measurable_sphereDirection e).aemeasurable
        (hφ_meas i j).aestronglyMeasurable, hdir]

end SolverComparisons

/-! ### Concrete Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma witness_two_by_two_svd :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    A.toEuclideanLin u₁ = (3 : ℝ) • u₁ ∧
      (Aᵀ * A).toEuclideanLin u₁ = ((3 : ℝ) ^ 2) • u₁ ∧
      A.toEuclideanLin u₂ = (1 : ℝ) • u₂ ∧
      (Aᵀ * A).toEuclideanLin u₂ = ((1 : ℝ) ^ 2) • u₂ ∧
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℝ = 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  have hAu₁ : A.toEuclideanLin u₁ = (3 : ℝ) • u₁ := by
    ext i; fin_cases i <;> simp [A, u₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring
  have hAu₂ : A.toEuclideanLin u₂ = (1 : ℝ) • u₂ := by
    ext i; fin_cases i <;> simp [A, u₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring
  have hATA : Aᵀ * A = Matrix.of ![![5, 4], ![4, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hATAu₁ : (Aᵀ * A).toEuclideanLin u₁ = ((3 : ℝ) ^ 2) • u₁ := by
    rw [hATA]; ext i; fin_cases i <;>
      simp [u₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring
  have hATAu₂ : (Aᵀ * A).toEuclideanLin u₂ = ((1 : ℝ) ^ 2) • u₂ := by
    rw [hATA]; ext i; fin_cases i <;>
      simp [u₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring
  have hu₁_norm : ‖u₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u₁]; norm_num
  have hu₂_norm : ‖u₂‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u₂]; norm_num
  have h_orth : ⟪u₁, u₂⟫_ℝ = 0 := by
    simp [u₁, u₂, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨hAu₁, hATAu₁, hAu₂, hATAu₂, hu₁_norm, hu₂_norm, h_orth⟩

private lemma rademacherVecMeasure_two_singleton_pm (a b : ℝ)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    rademacherVecMeasure 2 {WithLp.toLp 2 ![a, b]} = (1 / 4 : ℝ≥0∞) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have htoLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' {x₀} =
      Set.univ.pi fun i : Fin 2 ↦ {![a, b] i} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      x₀]
    constructor
    · intro hy i
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hy
      simpa using hi
    · intro hy
      ext i
      exact hy i
  rw [rademacherVecMeasure_def, Measure.map_apply htoLp (measurableSet_singleton x₀), hpre,
    Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rademacherMeasure_singleton]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp))
      (by simp)).mp (by norm_num)

private lemma rademacherVecMeasure_two_integral (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Measurable f) :
    ∫ x, f x ∂rademacherVecMeasure 2 =
      (1 / 4 : ℝ) * (f (WithLp.toLp 2 ![1, 1]) + f (WithLp.toLp 2 ![1, -1]) +
        f (WithLp.toLp 2 ![-1, 1]) + f (WithLp.toLp 2 ![-1, -1])) := by
  let p11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p1m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let pm1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let pmm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  have hne (a b c d : ℝ) (h : a ≠ c ∨ b ≠ d) :
      WithLp.toLp 2 ![a, b] ≠ WithLp.toLp 2 ![c, d] := fun heq ↦ h.elim
    (fun hac ↦ hac (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq))
    (fun hbd ↦ hbd (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq))
  have hne12 : p11 ≠ p1m := hne 1 1 1 (-1) (Or.inr (by norm_num))
  have hne13 : p11 ≠ pm1 := hne 1 1 (-1) 1 (Or.inl (by norm_num))
  have hne14 : p11 ≠ pmm := hne 1 1 (-1) (-1) (Or.inl (by norm_num))
  have hne23 : p1m ≠ pm1 := hne 1 (-1) (-1) 1 (Or.inl (by norm_num))
  have hne24 : p1m ≠ pmm := hne 1 (-1) (-1) (-1) (Or.inl (by norm_num))
  have hne34 : pm1 ≠ pmm := hne (-1) 1 (-1) (-1) (Or.inr (by norm_num))
  have hae : f =ᵐ[rademacherVecMeasure 2] fun x ↦
      ({p11} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x +
        ({p1m} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x +
        ({pm1} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x +
        ({pmm} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x := by
    filter_upwards [ae_coord_eq_neg_one_or_one_rademacherVecMeasure 2] with x hx
    have hcases : x = p11 ∨ x = p1m ∨ x = pm1 ∨ x = pmm := by
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1
      · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [pmm, h0, h1])))
      · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [pm1, h0, h1])))
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [p1m, h0, h1]))
      · exact Or.inl (by ext i; fin_cases i <;> simp [p11, h0, h1])
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [hne12, hne13, hne14]
    · simp [hne12.symm, hne23, hne24]
    · simp [hne13.symm, hne23.symm, hne34]
    · simp [hne14.symm, hne24.symm, hne34.symm]
  have hint_ind (p : EuclideanSpace ℝ (Fin 2)) :
      Integrable (({p} : Set (EuclideanSpace ℝ (Fin 2))).indicator f) (rademacherVecMeasure 2) :=
    integrable_of_aestronglyMeasurable_rademacherVecMeasure
      ((hf.aestronglyMeasurable).indicator (measurableSet_singleton p))
  have hint_sum (p : EuclideanSpace ℝ (Fin 2)) :
      ∫ x, ({p} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x ∂rademacherVecMeasure 2 =
        (rademacherVecMeasure 2 {p}).toReal * f p := by
    rw [integral_indicator (measurableSet_singleton p), MeasureTheory.integral_singleton,
      smul_eq_mul, Measure.real_def]
  have hint12 : Integrable (fun x ↦
      ({p11} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x +
        ({p1m} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x) (rademacherVecMeasure 2) :=
    (hint_ind p11).add (hint_ind p1m)
  have hint123 : Integrable (fun x ↦
      ({p11} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x +
        ({p1m} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x +
        ({pm1} : Set (EuclideanSpace ℝ (Fin 2))).indicator f x) (rademacherVecMeasure 2) :=
    hint12.add (hint_ind pm1)
  rw [integral_congr_ae hae, integral_add hint123 (hint_ind pmm),
    integral_add hint12 (hint_ind pm1), integral_add (hint_ind p11) (hint_ind p1m),
    hint_sum p11, hint_sum p1m, hint_sum pm1, hint_sum pmm,
    rademacherVecMeasure_two_singleton_pm 1 1 (Or.inr rfl) (Or.inr rfl),
    rademacherVecMeasure_two_singleton_pm 1 (-1) (Or.inr rfl) (Or.inl rfl),
    rademacherVecMeasure_two_singleton_pm (-1) 1 (Or.inl rfl) (Or.inr rfl),
    rademacherVecMeasure_two_singleton_pm (-1) (-1) (Or.inl rfl) (Or.inl rfl)]
  norm_num; ring

private lemma witness_rademacher_precond :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    rdPrecondMatrix A (rademacherVecMeasure 2) =
      Matrix.of ![![5 / 18, -4 / 18], ![-4 / 18, 5 / 18]] := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  ext i j
  rw [rdPrecondMatrix_apply]
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      x i * x j / ‖A.toEuclideanLin x‖ ^ 2) := by fun_prop
  rw [rademacherVecMeasure_two_integral _ hm]
  have hnorm_rad (a b : ℝ) : ‖A.toEuclideanLin (WithLp.toLp 2 ![a, b])‖ ^ 2 =
      (2 * a + b) ^ 2 + (a + 2 * b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm_rad 1 1, hnorm_rad 1 (-1), hnorm_rad (-1) 1, hnorm_rad (-1) (-1)]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witness_coord_precond :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    rdPrecondMatrix A (coordVecMeasure 2) = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  ext i j
  rw [rdPrecondMatrix_apply, integral_coordVecMeasure]
  have h0 : ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 =
      10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, Real.norm_eq_abs,
      sq_abs]
    ring_nf; norm_num
  have h1 : ‖A.toEuclideanLin (Real.sqrt 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ ^ 2 =
      10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, Real.norm_eq_abs,
      sq_abs]
    ring_nf; norm_num
  rw [Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]
  dsimp only [A] at h0 h1; rw [h0, h1]
  fin_cases i <;> fin_cases j <;> simp [PiLp.smul_apply] <;> ring_nf

/-- **Joint intended-domain non-vacuity witness (`rademacherVecMeasure 2`)**: on the non-diagonal
`2 × 2` symmetric positive definite matrix `A = Matrix.of ![![2, 1], ![1, 2]]` with Rademacher
directions `μ = rademacherVecMeasure 2`, `M = rdPrecondMatrix A μ` equals
`!![5 / 18, -4 / 18; -4 / 18, 5 / 18]` and shares the singular eigenvectors `u₁, u₂` of `A` with
eigenvalues `μ₁ = 1 / 18` (`σ₁ = 3`) and `μ₂ = 1 / 2` (`σ₂ = 1`). For the canonical Landweber
stepsize `ω = 1 / 9 = ‖A‖⁻²`, `thm:conv-singvec-lw`, `thm:conv-singvec-rd`, and the
semiconvergence speed comparison hold simultaneously on an explicit i.i.d. process `(Ω, P, X)`
with nonzero `b = A v_hat`, `v₀ ≠ v_hat`, and noise `r ≠ 0`. -/
theorem comparison_joint_singvec_rademacher_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let μ := rademacherVecMeasure 2
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin v_hat
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    b ≠ 0 ∧ v₀ ≠ v_hat ∧ r ≠ 0 ∧
      rdPrecondMatrix A μ = Matrix.of ![![5 / 18, -4 / 18], ![-4 / 18, 5 / 18]] ∧
      (rdPrecondMatrix A μ).toEuclideanLin u₁ = (1 / 18 : ℝ) • u₁ ∧
      (rdPrecondMatrix A μ).toEuclideanLin u₂ = (1 / 2 : ℝ) • u₂ ∧
      (∀ i j : Fin 2, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ i, HasLaw (X i) μ P) ∧
        (∀ k : ℕ,
          ⟪landweberIterFinite A (b + r) (1 / 9 : ℝ) v₀ k - v_hat, u₂⟫_ℝ =
            (8 / 9 : ℝ) ^ k * ⟪v₀ - v_hat, u₂⟫_ℝ +
              ((1 - (8 / 9 : ℝ) ^ k) / 1) * ⟪r, u₂⟫_ℝ) ∧
        (∀ k : ℕ,
          ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u₂⟫_ℝ ∂P =
            (1 / 2 : ℝ) ^ k * ⟪v₀ - v_hat, u₂⟫_ℝ +
              ((1 - (1 / 2 : ℝ) ^ k) / 1) * ⟪r, u₂⟫_ℝ) ∧
        (∀ k : ℕ,
          ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u₁⟫_ℝ ∂P =
            (1 / 2 : ℝ) ^ k * ⟪v₀ - v_hat, u₁⟫_ℝ +
              ((1 - (1 / 2 : ℝ) ^ k) / 3) * ⟪r, u₁⟫_ℝ) ∧
        (∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ (8 / 9 : ℝ) ^ k ∧
          (1 - (8 / 9 : ℝ) ^ k) / 1 ≤ (1 - (1 / 2 : ℝ) ^ k) / 1) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let μ := rademacherVecMeasure 2
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin v_hat
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  obtain ⟨hAu₁, hATAu₁, hAu₂, hATAu₂, _, _, _⟩ := witness_two_by_two_svd
  have hM := witness_rademacher_precond
  have hMu₁ : (rdPrecondMatrix A μ).toEuclideanLin u₁ = (1 / 18 : ℝ) • u₁ := by
    rw [hM]; ext i; fin_cases i <;>
      simp [u₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring
  have hMu₂ : (rdPrecondMatrix A μ).toEuclideanLin u₂ = (1 / 2 : ℝ) • u₂ := by
    rw [hM]; ext i; fin_cases i <;>
      simp [u₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> ring
  have hM_int := integrable_rdPrecondMatrix_rademacherVecMeasure A
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  refine ⟨fun h ↦ by
      simpa [b, A, v_hat, Matrix.toLpLin_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
    fun h ↦ by simpa [v₀, v_hat] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
    fun h ↦ by simpa [r] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
    hM, hMu₁, hMu₂, hM_int, Ω, inferInstance, P, X, hX_ind, hX_law, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have h := inner_landweberIterFinite_sub_eq A (v_hat := v_hat) rfl hAu₂ hATAu₂ (by norm_num)
      r (1 / 9) v₀ k
    rw [show (1 - (1 / 9 : ℝ) * 1 ^ 2) = 8 / 9 by norm_num] at h; exact h
  · have h := integral_inner_rdIter_sub_eq A μ hX_ind hX_law hM_int (v_hat := v_hat) rfl hAu₂
      hATAu₂ (by norm_num) hMu₂ r v₀ k
    rw [show (1 - (1 / 2 : ℝ) * 1 ^ 2) = 1 / 2 by norm_num] at h; exact h
  · have h := integral_inner_rdIter_sub_eq A μ hX_ind hX_law hM_int (v_hat := v_hat) rfl hAu₁
      hATAu₁ (by norm_num) hMu₁ r v₀ k
    rw [show (1 - (1 / 18 : ℝ) * 3 ^ 2) = 1 / 2 by norm_num] at h; exact h
  · have hcmp := semiconvergence_comparison_of_le (ω := 1 / 9) (μ_eig := 1 / 2) (σ := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos k
    rw [show (1 - (1 / 2 : ℝ) * 1 ^ 2) = 1 / 2 by norm_num,
      show (1 - (1 / 9 : ℝ) * 1 ^ 2) = 8 / 9 by norm_num] at hcmp
    exact ⟨hcmp.2.2.1, hcmp.2.2.2⟩

/-- **Joint intended-domain non-vacuity witness (`coordVecMeasure 2`)**: on
`A = Matrix.of ![![2, 1], ![1, 2]]` with uniform coordinate sampling `μ = coordVecMeasure 2`,
`rdPrecondMatrix A μ = (1 / 10 : ℝ) • 1` so every eigenvector of `Aᵀ * A` is an eigenvector of `M`
with eigenvalue `1 / 10`. With `ω = 1 / 18 ≤ 1 / 10`, `thm:conv-singvec-lw`, `thm:conv-singvec-rd`,
and the semiconvergence speed comparison hold jointly across both singular modes `(σ₁ = 3, σ₂ = 1)`.
-/
theorem comparison_joint_singvec_coord_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let μ := coordVecMeasure 2
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin v_hat
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    rdPrecondMatrix A μ = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (rdPrecondMatrix A μ).toEuclideanLin u₁ = (1 / 10 : ℝ) • u₁ ∧
      (rdPrecondMatrix A μ).toEuclideanLin u₂ = (1 / 10 : ℝ) • u₂ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X P ∧ (∀ i, HasLaw (X i) μ P) ∧
        (∀ k : ℕ,
          ⟪landweberIterFinite A (b + r) (1 / 18 : ℝ) v₀ k - v_hat, u₁⟫_ℝ =
            (1 / 2 : ℝ) ^ k * ⟪v₀ - v_hat, u₁⟫_ℝ +
              ((1 - (1 / 2 : ℝ) ^ k) / 3) * ⟪r, u₁⟫_ℝ) ∧
        (∀ k : ℕ,
          ∫ ω, ⟪rdIter A (b + r) v₀ X k ω - v_hat, u₁⟫_ℝ ∂P =
            (1 / 10 : ℝ) ^ k * ⟪v₀ - v_hat, u₁⟫_ℝ +
              ((1 - (1 / 10 : ℝ) ^ k) / 3) * ⟪r, u₁⟫_ℝ) ∧
        (∀ k : ℕ, (1 / 10 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k ∧
          (1 - (1 / 2 : ℝ) ^ k) / 3 ≤ (1 - (1 / 10 : ℝ) ^ k) / 3) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let μ := coordVecMeasure 2
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  let v_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin v_hat
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  obtain ⟨hAu₁, hATAu₁, _, _, _, _, _⟩ := witness_two_by_two_svd
  have hM := witness_coord_precond
  have hMu₁ : (rdPrecondMatrix A μ).toEuclideanLin u₁ = (1 / 10 : ℝ) • u₁ := by
    rw [hM, map_smul, LinearMap.smul_apply]; simp [Matrix.toEuclideanLin]
  have hMu₂ : (rdPrecondMatrix A μ).toEuclideanLin u₂ = (1 / 10 : ℝ) • u₂ := by
    rw [hM, map_smul, LinearMap.smul_apply]; simp [Matrix.toEuclideanLin]
  have hM_int := integrable_rdPrecondMatrix_coordVecMeasure A
  obtain ⟨Ω, _, P, X, _, hX_law, hX_ind, _⟩ := exists_iid ℕ μ
  refine ⟨hM, hMu₁, hMu₂, Ω, inferInstance, P, X, hX_ind, hX_law, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · have h := inner_landweberIterFinite_sub_eq A (v_hat := v_hat) rfl hAu₁ hATAu₁ (by norm_num)
      r (1 / 18) v₀ k
    rw [show (1 - (1 / 18 : ℝ) * 3 ^ 2) = 1 / 2 by norm_num] at h; exact h
  · have h := integral_inner_rdIter_sub_eq A μ hX_ind hX_law hM_int (v_hat := v_hat) rfl hAu₁
      hATAu₁ (by norm_num) hMu₁ r v₀ k
    rw [show (1 - (1 / 10 : ℝ) * 3 ^ 2) = 1 / 10 by norm_num] at h; exact h
  · have hcmp := semiconvergence_comparison_of_le (ω := 1 / 18) (μ_eig := 1 / 10) (σ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    rw [show (1 - (1 / 10 : ℝ) * 3 ^ 2) = 1 / 10 by norm_num,
      show (1 - (1 / 18 : ℝ) * 3 ^ 2) = 1 / 2 by norm_num] at hcmp
    exact ⟨hcmp.2.2.1, hcmp.2.2.2⟩

end Witnesses

end Papers.arxiv_2306_01946

end
