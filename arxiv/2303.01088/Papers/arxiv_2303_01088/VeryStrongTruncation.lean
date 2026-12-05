module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
public import PaperLib.Probability.Gaussian.PolyaKernel
public import PaperLib.Probability.Gaussian.BivariateComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Truncation Lemma for Very Strongly Dependent Gaussian Sequences

This file formalizes the boundary normalization, window events, convex-decomposition Gaussian
coupling, and repaired truncation lemma (Lemma 3.6) for very strongly dependent Gaussian sequences
in Ning and Tan, *"The asymptotic relation between the first crossing point and the last exit time
of Gaussian order statistics sequences"* (`arXiv:2303.01088v1`). All results use standard Lean
axioms.

## Main definitions and results

* `rhoFloor`: correlation level `ρ_β = r ⌊β⁻¹⌋₊`.
* `uStrongSeq`: normalization level `u_β(x)` for Theorem 2.3 (`d = 1`, `ρ_β = r ⌊β⁻¹⌋₊`).
* `negFloorWindowEvent`, `posFloorWindowEvent`: truncated integer-part window events.
* `tendsto_inv_mul_log_zero_and_eventually_antitone_iff`: equivalence of the strong-dependence
  monotonicity assumptions.
* `lemma_3_6_tail_lastExit`, `lemma_3_6_tail_firstCrossing`, `lemma_3_6`: repaired Lemma 3.6.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Definitions, Window Events, and Hypothesis Equivalence -/

/-- Correlation level `ρ_β = r ⌊β⁻¹⌋₊` for Theorem 2.3. -/
noncomputable def rhoFloor (r : ℕ → ℝ) (β : ℝ) : ℝ :=
  r ⌊β⁻¹⌋₊

/-- Definitional unfolding of `rhoFloor`. -/
theorem rhoFloor_def (r : ℕ → ℝ) : rhoFloor r = fun β ↦ r ⌊β⁻¹⌋₊ := by
  rfl

/-- Applied form of `rhoFloor`. -/
@[simp]
theorem rhoFloor_apply (r : ℕ → ℝ) (β : ℝ) : rhoFloor r β = r ⌊β⁻¹⌋₊ := by
  rfl

/-- Boundary normalization `u_β(x)` for Theorem 2.3 (`d = 1`, `ρ_β = r ⌊β⁻¹⌋₊`). -/
noncomputable def uStrongSeq (r : ℕ → ℝ) (β x : ℝ) : ℝ :=
  normUStrongFull 1 β (rhoFloor r β) x

/-- Definitional unfolding of `uStrongSeq`. -/
theorem uStrongSeq_def (r : ℕ → ℝ) :
    uStrongSeq r = fun β x ↦ normUStrongFull 1 β (rhoFloor r β) x := by
  rfl

/-- Applied form of `uStrongSeq`. -/
@[simp]
theorem uStrongSeq_apply (r : ℕ → ℝ) (β x : ℝ) :
    uStrongSeq r β x = normUStrongFull 1 β (rhoFloor r β) x := by
  rfl

/-- Negative-side truncated window event
`{ω | ∀ i : ℤ, -u - ⌊β⁻¹⌋₊ < i ≤ -u → Y i ω ≤ -β * i}`. -/
def negFloorWindowEvent {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) : Set Ω :=
  {ω | ∀ i : ℤ, -u - (⌊β⁻¹⌋₊ : ℝ) < (i : ℝ) → (i : ℝ) ≤ -u → Y i ω ≤ -β * (i : ℝ)}

/-- Definitional unfolding of `negFloorWindowEvent`. -/
theorem negFloorWindowEvent_def {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) :
    negFloorWindowEvent β u Y =
      {ω | ∀ i : ℤ, -u - (⌊β⁻¹⌋₊ : ℝ) < (i : ℝ) → (i : ℝ) ≤ -u → Y i ω ≤ -β * (i : ℝ)} := by
  rfl

/-- Membership characterization for `negFloorWindowEvent`. -/
@[simp]
theorem mem_negFloorWindowEvent_iff {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) :
    ω ∈ negFloorWindowEvent β u Y ↔
      ∀ i : ℤ, -u - (⌊β⁻¹⌋₊ : ℝ) < (i : ℝ) → (i : ℝ) ≤ -u → Y i ω ≤ -β * (i : ℝ) := by
  rfl

/-- Measurability of `negFloorWindowEvent`. -/
theorem measurableSet_negFloorWindowEvent {Ω : Type*} [MeasurableSpace Ω]
    (β u : ℝ) {Y : ℤ → Ω → ℝ} (hY : ∀ i : ℤ, Measurable (Y i)) :
    MeasurableSet (negFloorWindowEvent β u Y) := by
  have heq : negFloorWindowEvent β u Y =
      ⋂ i : ℤ, ⋂ (_ : -u - (⌊β⁻¹⌋₊ : ℝ) < (i : ℝ)),
        ⋂ (_ : (i : ℝ) ≤ -u), {ω | Y i ω ≤ -β * (i : ℝ)} := by
    ext ω; simp only [mem_negFloorWindowEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hY i) measurable_const

/-- Positive-side truncated window event
`{ω | ∀ j : ℤ, u ≤ j < u + ⌊β⁻¹⌋₊ → Y j ω ≤ β * j}`. -/
def posFloorWindowEvent {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) : Set Ω :=
  {ω | ∀ j : ℤ, u ≤ (j : ℝ) → (j : ℝ) < u + (⌊β⁻¹⌋₊ : ℝ) → Y j ω ≤ β * (j : ℝ)}

/-- Definitional unfolding of `posFloorWindowEvent`. -/
theorem posFloorWindowEvent_def {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) :
    posFloorWindowEvent β u Y =
      {ω | ∀ j : ℤ, u ≤ (j : ℝ) → (j : ℝ) < u + (⌊β⁻¹⌋₊ : ℝ) → Y j ω ≤ β * (j : ℝ)} := by
  rfl

/-- Membership characterization for `posFloorWindowEvent`. -/
@[simp]
theorem mem_posFloorWindowEvent_iff {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) :
    ω ∈ posFloorWindowEvent β u Y ↔
      ∀ j : ℤ, u ≤ (j : ℝ) → (j : ℝ) < u + (⌊β⁻¹⌋₊ : ℝ) → Y j ω ≤ β * (j : ℝ) := by
  rfl

/-- Measurability of `posFloorWindowEvent`. -/
theorem measurableSet_posFloorWindowEvent {Ω : Type*} [MeasurableSpace Ω]
    (β u : ℝ) {Y : ℤ → Ω → ℝ} (hY : ∀ j : ℤ, Measurable (Y j)) :
    MeasurableSet (posFloorWindowEvent β u Y) := by
  have heq : posFloorWindowEvent β u Y =
      ⋂ j : ℤ, ⋂ (_ : u ≤ (j : ℝ)),
        ⋂ (_ : (j : ℝ) < u + (⌊β⁻¹⌋₊ : ℝ)), {ω | Y j ω ≤ β * (j : ℝ)} := by
    ext ω; simp only [mem_posFloorWindowEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hY j) measurable_const

/-- Under eventual positivity `∀ᶠ n, 0 < r n`, the condition that `(r n * log n)⁻¹ → 0` and is
eventually antitone is equivalent to `r n * log n → +∞` and is eventually monotone. -/
theorem tendsto_inv_mul_log_zero_and_eventually_antitone_iff {r : ℕ → ℝ}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < r n) :
    (Tendsto (fun n : ℕ ↦ (r n * Real.log n)⁻¹) atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
        (r n * Real.log n)⁻¹ ≤ (r m * Real.log m)⁻¹) ↔
    (Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop ∧
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
        r m * Real.log m ≤ r n * Real.log n) := by
  have hlog_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hmul_pos : ∀ᶠ n : ℕ in atTop, 0 < r n * Real.log n := by
    filter_upwards [hpos, hlog_pos] with n hr hl
    exact mul_pos hr hl
  rcases eventually_atTop.mp hmul_pos with ⟨N₀, hN₀⟩
  constructor
  · rintro ⟨ht, N, hanti⟩
    refine ⟨?_, max N N₀, fun m n hm hmn ↦ ?_⟩
    · rw [tendsto_atTop]
      intro M
      have hM : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      filter_upwards [ht.eventually (Iio_mem_nhds (inv_pos.mpr hM)), hmul_pos] with n hlt hpos_n
      have h1 : max M 1 < r n * Real.log n := (inv_lt_inv₀ hpos_n hM).mp hlt
      exact le_trans (le_max_left M 1) h1.le
    · have hm0 : 0 < r m * Real.log m := hN₀ m (le_trans (le_max_right N N₀) hm)
      have hn0 : 0 < r n * Real.log n := hN₀ n (le_trans (le_trans (le_max_right N N₀) hm) hmn)
      have hle := hanti m n (le_trans (le_max_left N N₀) hm) hmn
      exact (inv_le_inv₀ hn0 hm0).mp hle
  · rintro ⟨ht, N, hmono⟩
    refine ⟨tendsto_inv_atTop_zero.comp ht, max N N₀, fun m n hm hmn ↦ ?_⟩
    have hm0 : 0 < r m * Real.log m := hN₀ m (le_trans (le_max_right N N₀) hm)
    have hn0 : 0 < r n * Real.log n := hN₀ n (le_trans (le_trans (le_max_right N N₀) hm) hmn)
    have hle := hmono m n (le_trans (le_max_left N N₀) hm) hmn
    exact (inv_le_inv₀ hn0 hm0).mpr hle

/-! ### 2. Stationarity Symmetries and Convex-Decomposition Gaussian Coupling -/

/-- Time reversal of a stationary standardized Gaussian sequence preserves stationarity and the
autocorrelation sequence. -/
theorem isStationaryStdGaussianSeq_neg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r) :
    IsStationaryStdGaussianSeq (fun i ↦ X (-i)) P r where
  isProb := hX.isProb
  measurable i := hX.measurable (-i)
  isGaussianProcess := hX.isGaussianProcess.comp_right Neg.neg
  mean_zero i := hX.mean_zero (-i)
  cov_eq i j := by
    rw [hX.cov_eq (-i) (-j), show -i - -j = -(i - j) by ring, Int.natAbs_neg]
  corr_zero := hX.corr_zero

/-- Rewriting the negative-side truncated window event as the positive-side window event of the
time-reversed process. -/
theorem negFloorWindowEvent_eq_posFloorWindowEvent_neg {Ω : Type*}
    (β u : ℝ) (Y : ℤ → Ω → ℝ) :
    negFloorWindowEvent β u Y = posFloorWindowEvent β u (fun j ↦ Y (-j)) := by
  ext ω; simp only [mem_negFloorWindowEvent_iff, mem_posFloorWindowEvent_iff]
  constructor
  · intro h j h1 h2
    simpa [mul_neg, neg_mul] using h (-j) (by push_cast; linarith) (by push_cast; linarith)
  · intro h i h1 h2
    simpa [neg_neg, mul_neg, neg_mul] using
      h (-i) (by push_cast; linarith) (by push_cast; linarith)

private theorem isCovarianceKernel_option_add {K : ℤ → ℤ → ℝ} (hK : IsCovarianceKernel K) :
    IsCovarianceKernel (fun p q : Option ℤ ↦
      match p, q with
      | none, none => 1
      | some i, some j => K i j
      | _, _ => 0) := by
  have h1 : IsCovarianceKernel (fun p q : Option ℤ ↦
      (if p = none then (1 : ℝ) else 0) * (if q = none then (1 : ℝ) else 0)) := by
    convert isCovarianceKernel_inner
      (φ := fun p : Option ℤ ↦ if p = none then (1 : ℝ) else 0) using 1
    ext p q; simp [mul_comm]
  have h2 : IsCovarianceKernel (fun p q : Option ℤ ↦
      (if p.isSome then (1 : ℝ) else 0) * (if q.isSome then (1 : ℝ) else 0) *
        K (p.getD 0) (q.getD 0)) := by
    rw [isCovarianceKernel_iff]; intro I
    have hKg := (isCovarianceKernel_iff.mp (hK.comp fun p : Option ℤ ↦ p.getD 0)) I
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hKg ⊢
    refine ⟨?_, fun x ↦ ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [hK.symm (q.1.getD 0) (p.1.getD 0)]
      ring
    · convert hKg.2 (fun p ↦ (if p.1.isSome then (1 : ℝ) else 0) * x p) using 1
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  convert h1.add h2 using 1; ext p q; cases p <;> cases q <;> simp

private theorem hasLaw_pair_bivariateStdNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℤ → Ω → ℝ} {ϱ : ℕ → ℝ} (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    (hZ : IsGaussianProcess Z P) (hmean : ∀ i : ℤ, ∫ ω, Z i ω ∂P = 0)
    (hcov : ∀ i j : ℤ, cov[Z i, Z j; P] = ϱ (i - j).natAbs) (hϱ0 : ϱ 0 = 1) (i j : ℤ) :
    P.map (fun ω ↦ (Z i ω, Z j ω)) = bivariateStdNormal (ϱ (i - j).natAbs) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let ρ : ℝ := ϱ (i - j).natAbs
  have hsym : (j - i).natAbs = (i - j).natAbs := by
    rw [show j - i = -(i - j) by ring, Int.natAbs_neg]
  have hK : IsCovarianceKernel (fun s t : Fin 2 ↦ corrMatrix ρ s t) := by
    have hZcov : IsCovarianceKernel (fun a b : ℤ ↦ ϱ (a - b).natAbs) := by
      rw [show (fun a b : ℤ ↦ ϱ (a - b).natAbs) = fun a b ↦ cov[Z a, Z b; P] from
        funext fun a ↦ funext fun b ↦ (hcov a b).symm]
      exact isCovarianceKernel_covariance P fun a ↦ (hZ.hasGaussianLaw_eval a).memLp_two
    convert hZcov.comp (fun s : Fin 2 ↦ if s = 0 then i else j) using 1
    ext s t; fin_cases s <;> fin_cases t <;> simp [ρ, hϱ0, hsym]
  have hpos : (corrMatrix ρ).PosSemidef := by
    have hM := (isCovarianceKernel_iff.mp hK) (Finset.univ : Finset (Fin 2))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨isHermitian_corrMatrix ρ, fun x ↦ ?_⟩
    convert hM.2 (fun k ↦ x k.1) using 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach (f := fun s : Fin 2 ↦
      ∑ t : (Finset.univ : Finset (Fin 2)), x s * (corrMatrix ρ s t.1 * x t.1))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_coe_sort_eq_attach,
      Finset.sum_attach (f := fun t : Fin 2 ↦ x s * (corrMatrix ρ s t * x t))]
  let idx : Fin 2 → ℤ := fun s ↦ if s = 0 then i else j
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  let f : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ eLp (fun s ↦ Z (idx s) ω)
  have hf_meas : Measurable f :=
    eLp.continuous.measurable.comp (measurable_pi_iff.mpr fun s ↦ hZ_meas (idx s))
  have hG2 : HasGaussianLaw (fun ω (s : Fin 2) ↦ Z (idx s) ω) P :=
    HasGaussianLaw.map_of_measurable (ContinuousLinearMap.pi fun s : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Finset.univ : Finset (Fin 2)) ↦ ℝ)
        ⟨s, Finset.mem_univ s⟩)
      ((hZ.comp_right idx).hasGaussianLaw Finset.univ)
      (ContinuousLinearMap.continuous _).measurable
  have hGf : IsGaussian (P.map f) := (hG2.map_equiv eLp).isGaussian_map
  have hmap_lp : P.map f = multivariateGaussian 0 (corrMatrix ρ) := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [integral_map hf_meas.aemeasurable (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
        (by fun_prop), integral_id_multivariateGaussian, ContinuousLinearEquiv.integral_comp_comm]
      have h0 : ∫ ω, (fun s : Fin 2 ↦ Z (idx s) ω) ∂P = 0 := by
        ext s; rw [eval_integral (fun k ↦ (hZ.hasGaussianLaw_eval (idx k)).integrable)]
        simpa using hmean (idx s)
      rw [h0, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis fun s t ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hpos,
        covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)) hf_meas.aemeasurable]
      have hproj (k : Fin 2) : (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ⟪(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k, u⟫) ∘ f = Z (idx k) := by
        ext ω; simp [f, eLp, PiLp.inner_apply]
      rw [hproj s, hproj t, hcov (idx s) (idx t)]
      fin_cases s <;> fin_cases t <;> simp [idx, ρ, hϱ0, hsym]
  rw [bivariateStdNormal_def, ← hmap_lp,
    Measure.map_map (Measurable.prodMk (by fun_prop) (by fun_prop)) hf_meas]; rfl

/-- Convex-truncation Gaussian coupling on blocks of length `m`: represents
`(X_{i₀}, …, X_{i₀+m-1})` in distribution as `√(1 - r m) * Z_k + √(r m) * V` with `V` standard
normal and `Z` a stationary Gaussian process whose correlations equal `convexTruncCorr r m`. -/
theorem exists_convex_decomp_block {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0)) {m : ℕ} (hrm : r m < 1) (i₀ : ℤ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Z : ℤ → Ω' → ℝ) (V : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ i : ℤ, Measurable (Z i)) ∧ Measurable V ∧
      HasLaw V (gaussianReal 0 1) P' ∧ (∀ i : ℤ, HasLaw (Z i) (gaussianReal 0 1) P') ∧
      (∀ i j : ℤ, P'.map (fun ω ↦ (Z i ω, Z j ω)) =
        bivariateStdNormal (convexTruncCorr r m (i - j).natAbs)) ∧
      P.map (fun ω (k : Fin m) ↦ X (i₀ + (k : ℤ)) ω) =
        P'.map (fun ω (k : Fin m) ↦
          Real.sqrt (1 - r m) * Z (k : ℤ) ω + Real.sqrt (r m) * V ω) := by
  have : IsProbabilityMeasure P := hX.isProb
  have hrm0 : 0 ≤ r m := hconv.nonneg_of_tendsto_zero hr0 m
  let K : Option ℤ → Option ℤ → ℝ := fun p q ↦ match p, q with
    | none, none => 1 | some i, some j => convexTruncCorr r m (i - j).natAbs | _, _ => 0
  have hK : IsCovarianceKernel K :=
    isCovarianceKernel_option_add (isCovarianceKernel_convexTruncCorr hconv hr0 hrm)
  let P' : Measure (Option ℤ → ℝ) := gaussianProcessLaw 0 K hK
  let Z : ℤ → (Option ℤ → ℝ) → ℝ := fun i ω ↦ ω (some i)
  let V : (Option ℤ → ℝ) → ℝ := fun ω ↦ ω none
  have hGP_full := isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hZ_meas : ∀ i : ℤ, Measurable (Z i) := fun i ↦ measurable_pi_apply (some i)
  have hV_meas : Measurable V := measurable_pi_apply none
  have hV_law : HasLaw V (gaussianReal 0 1) P' := by
    simpa [V, P', K] using hasLaw_eval_gaussianProcessLaw 0 K hK none
  have hZ_law : ∀ i : ℤ, HasLaw (Z i) (gaussianReal 0 1) P' := fun i ↦ by
    have hl := hasLaw_eval_gaussianProcessLaw 0 K hK (some i)
    rw [show K (some i) (some i) = 1 by
      change convexTruncCorr r m (i - i).natAbs = 1
      rw [sub_self, Int.natAbs_zero, convexTruncCorr_zero hX.corr_zero hrm]] at hl
    simpa [Z, P'] using hl
  have hZ_mean : ∀ i : ℤ, ∫ ω, Z i ω ∂P' = 0 := fun i ↦
    integral_eval_gaussianProcessLaw 0 K hK (some i)
  have hZ_cov : ∀ i j : ℤ, cov[Z i, Z j; P'] = convexTruncCorr r m (i - j).natAbs := fun i j ↦
    covariance_eval_gaussianProcessLaw 0 K hK (some i) (some j)
  have hpair := hasLaw_pair_bivariateStdNormal hZ_meas (hGP_full.comp_right Option.some)
    hZ_mean hZ_cov (convexTruncCorr_zero hX.corr_zero hrm)
  let Y : Fin m → (Option ℤ → ℝ) → ℝ := fun k ω ↦
    Real.sqrt (1 - r m) * Z (k : ℤ) ω + Real.sqrt (r m) * V ω
  have hY_meas : ∀ k : Fin m, Measurable (Y k) := fun k ↦
    ((hZ_meas (k : ℤ)).const_mul _).add (hV_meas.const_mul _)
  have hY_gp : IsGaussianProcess Y P' := hGP_full.of_isGaussianProcess fun k ↦
    ⟨{some (k : ℤ), none},
      Real.sqrt (1 - r m) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({some (k : ℤ), none} : Finset (Option ℤ)) ↦ ℝ)
          ⟨some (k : ℤ), by simp⟩ +
      Real.sqrt (r m) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({some (k : ℤ), none} : Finset (Option ℤ)) ↦ ℝ) ⟨none, by simp⟩,
      fun ω ↦ by simp [Y, Z, V, Finset.restrict_def]⟩
  have hY_mean : ∀ k : Fin m, ∫ ω, Y k ω ∂P' = 0 := fun k ↦ by
    dsimp only [Y]
    rw [integral_add ((hGP_full.hasGaussianLaw_eval (some (k : ℤ))).integrable.const_mul _)
      ((hGP_full.hasGaussianLaw_eval none).integrable.const_mul _),
      integral_const_mul, integral_const_mul, hZ_mean (k : ℤ),
      integral_eval_gaussianProcessLaw 0 K hK none]; simp
  have hY_cov : ∀ k l : Fin m, cov[Y k, Y l; P'] = r ((k : ℤ) - (l : ℤ)).natAbs := fun k l ↦ by
    have hZk := (hGP_full.hasGaussianLaw_eval (some (k : ℤ))).memLp_two
    have hZl := (hGP_full.hasGaussianLaw_eval (some (l : ℤ))).memLp_two
    have hVm := (hGP_full.hasGaussianLaw_eval none).memLp_two
    change cov[(fun ω ↦ Real.sqrt (1 - r m) * Z (k : ℤ) ω) + (fun ω ↦ Real.sqrt (r m) * V ω),
      (fun ω ↦ Real.sqrt (1 - r m) * Z (l : ℤ) ω) + (fun ω ↦ Real.sqrt (r m) * V ω); P'] = _
    rw [covariance_add_left (hZk.const_mul _) (hVm.const_mul _)
        ((hZl.const_mul _).add (hVm.const_mul _)),
      covariance_add_right (hZk.const_mul _) (hZl.const_mul _) (hVm.const_mul _),
      covariance_add_right (hVm.const_mul _) (hZl.const_mul _) (hVm.const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right, hZ_cov (k : ℤ) (l : ℤ),
      covariance_eval_gaussianProcessLaw 0 K hK (some (k : ℤ)) none,
      covariance_eval_gaussianProcessLaw 0 K hK none (some (l : ℤ)),
      covariance_eval_gaussianProcessLaw 0 K hK none none]
    simp only [K, mul_zero, add_zero, zero_add, mul_one]
    rw [show Real.sqrt (1 - r m) * (Real.sqrt (1 - r m) *
          convexTruncCorr r m ((k : ℤ) - (l : ℤ)).natAbs) + Real.sqrt (r m) * Real.sqrt (r m) =
        (Real.sqrt (1 - r m) * Real.sqrt (1 - r m)) *
          convexTruncCorr r m ((k : ℤ) - (l : ℤ)).natAbs +
        (Real.sqrt (r m) * Real.sqrt (r m)) by ring,
      Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hrm0]
    exact (corr_eq_convex_combo_of_le hconv hr0 hrm (by omega)).symm
  obtain ⟨_, hmapX⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun k : Fin m ↦ hX.measurable (i₀ + (k : ℤ)))
    (hX.isGaussianProcess.comp_right (fun k : Fin m ↦ i₀ + (k : ℤ)))
    (fun k : Fin m ↦ hX.mean_zero (i₀ + (k : ℤ)))
    (fun k l ↦ by
      rw [hX.cov_eq, show (i₀ + (k : ℤ)) - (i₀ + (l : ℤ)) = (k : ℤ) - (l : ℤ) by ring])
  obtain ⟨_, hmapY⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  exact ⟨Option ℤ → ℝ, inferInstance, P', Z, V, inferInstance, hZ_meas, hV_meas, hV_law, hZ_law,
    hpair, hmapX.trans hmapY.symm⟩

private theorem measureReal_preimage_eq_of_map_eq {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → α} {g : Ω' → α} {S : Set α} (hf : Measurable f) (hg : Measurable g)
    (hS : MeasurableSet S) (hmap : P.map f = P'.map g) :
    P.real (f ⁻¹' S) = P'.real (g ⁻¹' S) := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf hS, hmap, Measure.map_apply hg hS]

/-! ### 3. Asymptotics of Normalization Sequences and Lemma 3.6 -/

private theorem tendsto_floor_inv_atTop : Tendsto (fun β : ℝ ↦ ⌊β⁻¹⌋₊) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro N
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop (N : ℝ)] with β hβ
  exact Nat.le_floor hβ

private theorem tendsto_log_inv_atTop_nhdsGT :
    Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Convergence `rhoFloor r β → 0` as `β → 0⁺` whenever `r n → 0`. -/
theorem tendsto_rhoFloor_zero {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (rhoFloor r) (𝓝[>] 0) (𝓝 0) := hr0.comp tendsto_floor_inv_atTop

/-- Eventual positivity `0 < rhoFloor r β` as `β → 0⁺` when `r n * Real.log n → +∞`. -/
theorem eventually_rhoFloor_pos {r : ℕ → ℝ}
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < rhoFloor r β :=
  tendsto_floor_inv_atTop.eventually <| by
    filter_upwards [hlog_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hn h2
    exact pos_of_mul_pos_left hn (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le

/-- Divergence `rhoFloor r β * Real.log β⁻¹ → +∞` as `β → 0⁺`. -/
theorem tendsto_rhoFloor_mul_log_atTop {r : ℕ → ℝ} (hconv : IsConvexSeq r)
    (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) :
    Tendsto (fun β : ℝ ↦ rhoFloor r β * Real.log β⁻¹) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (hlog_top.comp tendsto_floor_inv_atTop)
  filter_upwards [self_mem_nhdsWithin, tendsto_floor_inv_atTop.eventually_ge_atTop 1]
    with β (hβ : 0 < β) hm1
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hm1) (Nat.floor_le (inv_nonneg.mpr hβ.le)))
    (hconv.nonneg_of_tendsto_zero hr0 ⌊β⁻¹⌋₊)

/-- Convergence `β / √(1 - ρ β) → 0⁺` as `β → 0⁺` whenever `ρ β → 0`. -/
theorem tendsto_div_sqrt_one_sub {ρ : ℝ → ℝ} (hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun β : ℝ ↦ β / Real.sqrt (1 - ρ β)) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · have h1m : Tendsto (fun β : ℝ ↦ 1 - ρ β) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ0
    have hsqrt : Tendsto (fun β : ℝ ↦ Real.sqrt (1 - ρ β)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1m
    have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hdiv := hid.div hsqrt one_ne_zero
    rwa [zero_div] at hdiv
  · filter_upwards [self_mem_nhdsWithin, hρ0.eventually (Iio_mem_nhds zero_lt_one)]
      with β (hβ : 0 < β) hρ1
    exact div_pos hβ (Real.sqrt_pos.mpr (by linarith))

/-- First-order asymptotic `normA 1 1 (β / √(1 - ρ β)) / √(2 * Real.log β⁻¹) → 1`. -/
theorem tendsto_normA_div_sqrt_two_log_scaled {ρ : ℝ → ℝ}
    (hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun β : ℝ ↦ normA 1 1 (β / Real.sqrt (1 - ρ β)) / Real.sqrt (2 * Real.log β⁻¹))
      (𝓝[>] 0) (𝓝 1) := by
  have hscaled := tendsto_div_sqrt_one_sub hρ0
  have hlog_rat : Tendsto (fun β : ℝ ↦
      Real.log (β / Real.sqrt (1 - ρ β))⁻¹ / Real.log β⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h1m : Tendsto (fun β : ℝ ↦ 1 - ρ β) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ0
    have h1 : Tendsto (fun β : ℝ ↦ Real.sqrt (1 - ρ β)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1m
    have hlog1 : Tendsto (fun β : ℝ ↦ Real.log (Real.sqrt (1 - ρ β))) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hsum : Tendsto (fun β : ℝ ↦ 1 + Real.log (Real.sqrt (1 - ρ β)) / Real.log β⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog1.div_atTop tendsto_log_inv_atTop_nhdsGT)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hρ0.eventually (Iio_mem_nhds zero_lt_one),
      tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β (hβ : 0 < β) hρ1 hL
    have hs : 0 < Real.sqrt (1 - ρ β) := Real.sqrt_pos.mpr (by linarith)
    rw [show (β / Real.sqrt (1 - ρ β))⁻¹ = β⁻¹ * Real.sqrt (1 - ρ β) by
        field_simp [hβ.ne', hs.ne'],
      Real.log_mul (inv_pos.mpr hβ).ne' hs.ne', add_div, div_self hL.ne']
  have hsqrt_rat : Tendsto (fun β : ℝ ↦
      Real.sqrt (Real.log (β / Real.sqrt (1 - ρ β))⁻¹ / Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hlog_rat
  have hprod :=
    ((tendsto_normA_div_sqrt_log (d := 1) (r := 1) le_rfl le_rfl).comp hscaled).mul hsqrt_rat
  rw [mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [hscaled.eventually (tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0),
    tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hL1 hL0
  simp only [Function.comp_apply, Nat.cast_one, div_one]
  rw [Real.sqrt_div hL1.le, Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le]
  have hs1 := (Real.sqrt_pos.mpr hL1).ne'; have hs2 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs0 := (Real.sqrt_pos.mpr hL0).ne'
  have hcancel : ∀ a b c d : ℝ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
      (a / (b * c)) * (c / d) = a / (b * d) := fun a b c d hb hc hd ↦ by field_simp [hb, hc, hd]
  exact hcancel _ _ _ _ hs2 hs1 hs0

/-- First-order asymptotic `normB 1 1 β (ρ β) / √(2 * Real.log β⁻¹) → 1`. -/
theorem tendsto_normB_div_sqrt_two_log {ρ : ℝ → ℝ} (hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun β : ℝ ↦ normB 1 1 β (ρ β) / Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1) := by
  have h1m : Tendsto (fun β : ℝ ↦ 1 - ρ β) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ0
  have hsqrt : Tendsto (fun β : ℝ ↦ Real.sqrt (1 - ρ β)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1m
  simpa [normB_apply, mul_div_assoc] using hsqrt.mul (tendsto_normA_div_sqrt_two_log_scaled hρ0)

/-- Eventual lower bound `√(Real.log β⁻¹) ≤ f β` whenever `f β / √(2 * Real.log β⁻¹) → 1`. -/
theorem eventually_sqrt_log_le_of_div_sqrt_two_log {f : ℝ → ℝ}
    (hf : Tendsto (fun β : ℝ ↦ f β / Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1)) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), Real.sqrt (Real.log β⁻¹) ≤ f β := by
  filter_upwards [hf.eventually (Ioi_mem_nhds (show (1 / Real.sqrt 2 : ℝ) < 1 by
      rw [div_lt_one (Real.sqrt_pos.mpr two_pos), Real.lt_sqrt zero_le_one]; norm_num)),
    tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hrat hL
  have hmul := (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hrat
  rw [Real.sqrt_mul two_pos.le] at hmul
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have heq : (1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (Real.log β⁻¹)) =
      Real.sqrt (Real.log β⁻¹) := by field_simp [hs2]
  linarith

/-- Bounds comparing `Real.log (β / √(1 - ρ))⁻¹` with `Real.log β⁻¹`. -/
theorem log_inv_div_sqrt_bounds {β ρ : ℝ} (hβ : 0 < β) (hL4 : 4 ≤ Real.log β⁻¹)
    (hρ0 : 0 ≤ ρ) (hρ_half : ρ < 1 / 2) :
    Real.log (β / Real.sqrt (1 - ρ))⁻¹ = Real.log β⁻¹ + (1 / 2 : ℝ) * Real.log (1 - ρ) ∧
    Real.log β⁻¹ / 2 ≤ Real.log (β / Real.sqrt (1 - ρ))⁻¹ ∧
    Real.log (β / Real.sqrt (1 - ρ))⁻¹ ≤ Real.log β⁻¹ := by
  have h1mρ : 0 < 1 - ρ := by linarith
  have hs : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr h1mρ
  have heq :
      Real.log (β / Real.sqrt (1 - ρ))⁻¹ = Real.log β⁻¹ + (1 / 2 : ℝ) * Real.log (1 - ρ) := by
    rw [show (β / Real.sqrt (1 - ρ))⁻¹ = β⁻¹ * Real.sqrt (1 - ρ) by field_simp [hβ.ne', hs.ne'],
      Real.log_mul (inv_pos.mpr hβ).ne' hs.ne', Real.log_sqrt h1mρ.le]; ring
  have hlog_ge : -1 ≤ Real.log (1 - ρ) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mρ)
    rw [Real.log_inv] at this
    have hinv : (1 - ρ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1mρ two_pos]; linarith
    linarith
  exact ⟨heq, by linarith, by rw [heq]; linarith [Real.log_nonpos h1mρ.le (by linarith)]⟩

/-- Divergence `β * uStrongSeq r β x → +∞` as `β → 0⁺`. -/
theorem tendsto_beta_mul_uStrongSeq_atTop {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun β : ℝ ↦ β * uStrongSeq r β x) (𝓝[>] 0) atTop := by
  have hρ0 := tendsto_rhoFloor_zero hr0
  have hB_top : Tendsto (fun β : ℝ ↦ normB 1 1 β (rhoFloor r β)) (𝓝[>] 0) atTop := by
    have hlog_sqrt : Tendsto (fun β : ℝ ↦ Real.sqrt (2 * Real.log β⁻¹)) (𝓝[>] 0) atTop :=
      Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop two_pos tendsto_log_inv_atTop_nhdsGT)
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_normB_div_sqrt_two_log hρ0)
      hlog_sqrt).congr' ?_
    filter_upwards [tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hL
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrem : Tendsto (fun β : ℝ ↦ Real.sqrt (rhoFloor r β) * x) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun β : ℝ ↦ Real.sqrt (rhoFloor r β)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hρ0
    simpa using hs.mul (tendsto_const_nhds (x := x))
  refine (hB_top.atTop_add hrem).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  simp only [uStrongSeq_apply, normUStrongFull_apply, Nat.cast_one, inv_one, mul_one]
  field_simp [hβ.ne']

/-- Exact exponential identity for `Real.exp (-(normA 1 1 t) ^ 2 / 2)` as `t → 0⁺`. -/
theorem eventually_normA_one_one_exp_neg_sq_div_two :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.exp (-(normA 1 1 t) ^ 2 / 2) = t * (2 * Real.log t⁻¹) * Real.sqrt (2 * Real.pi) := by
  filter_upwards [self_mem_nhdsWithin, eventually_normA_sq_eq (d := 1) (r := 1) le_rfl le_rfl,
    tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with t (ht : 0 < t) hsq hL
  have harg : -(normA 1 1 t) ^ 2 / 2 =
      -Real.log t⁻¹ + Real.log (2 * Real.log t⁻¹) -
        Real.log ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) := by
    rw [hsq]; simp only [Nat.choose_self, Nat.cast_one, inv_one, one_mul, div_one]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring]; ring
  rw [harg, Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_log (inv_pos.mpr ht), inv_inv,
    Real.exp_log (by positivity), Real.exp_log (Real.rpow_pos_of_pos (by positivity) _),
    Real.rpow_neg (by positivity), div_inv_eq_mul, ← Real.sqrt_eq_rpow]

private theorem sum_Icc_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ l ∈ Finset.Icc 1 K, q ^ l ≤ q / (1 - q) := by
  have htsum : ∑' l : ℕ, q ^ (l + 1) = q / (1 - q) := by
    rw [show (fun l : ℕ ↦ q ^ (l + 1)) = fun l ↦ q * q ^ l by ext l; ring,
      tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rw [← htsum, show ∑ l ∈ Finset.Icc 1 K, q ^ l = ∑ j ∈ Finset.range K, q ^ (j + 1) from
    Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
      (fun l₁ hl₁ l₂ hl₂ _ ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; congr 1; omega)]
  exact ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective).sum_le_tsum
    (Finset.range K) (fun _ _ ↦ pow_nonneg hq0 _)

/-- Tail probability `P.real {ω | t < Y ω} = gaussianQ t` for a standard normal variable `Y`. -/
theorem measureReal_Ioi_of_hasLaw_stdNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY : HasLaw Y (gaussianReal 0 1) P) (t : ℝ) :
    P.real {ω | t < Y ω} = gaussianQ t := by
  change P.real (Y ⁻¹' Set.Ioi t) = gaussianQ t
  rw [gaussianQ_eq_measureReal_Ioi, measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply hYm measurableSet_Ioi]

/-- Lower-tail probability `P.real {ω | Y ω ≤ t} = cdf (gaussianReal 0 1) t` for a standard normal
variable `Y`. -/
theorem measureReal_Iic_of_hasLaw_stdNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY : HasLaw Y (gaussianReal 0 1) P) (t : ℝ) :
    P.real {ω | Y ω ≤ t} = cdf (gaussianReal 0 1) t := by
  change P.real (Y ⁻¹' Set.Iic t) = cdf (gaussianReal 0 1) t
  rw [cdf_eq_real, measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply hYm measurableSet_Iic]

private theorem measureReal_eval_gt_eq_gaussianQ {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r) (i : ℤ) (t : ℝ) :
    P.real {ω | t < X i ω} = gaussianQ t :=
  measureReal_Ioi_of_hasLaw_stdNormal (hX.measurable i)
    (hX.toIndepCopyOne.hasLaw_eval i ⟨0, Nat.zero_lt_one⟩) t

private theorem far_tail_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    {β : ℝ} (hβ : 0 < β) (hL4 : 4 ≤ Real.log β⁻¹) :
    let N_far := ⌈2 * β⁻¹ * Real.sqrt (Real.log β⁻¹)⌉₊
    P.real (⋃ k : ℕ, {ω | β * ((N_far + k : ℕ) : ℝ) < X (N_far + k : ℤ) ω}) ≤ β ^ 2 + β := by
  have : IsProbabilityMeasure P := hX.isProb
  set L : ℝ := Real.log β⁻¹; set N_far : ℕ := ⌈2 * β⁻¹ * Real.sqrt L⌉₊
  have hL_pos : 0 < L := by linarith
  have hNfar_ge : 2 * β⁻¹ * Real.sqrt L ≤ (N_far : ℝ) := Nat.le_ceil _
  have hNfar_pos : (0 : ℝ) < (N_far : ℝ) := lt_of_lt_of_le (by positivity) hNfar_ge
  have hNfarβ : 2 * Real.sqrt L ≤ (N_far : ℝ) * β :=
    le_trans (le_of_eq (by field_simp [hβ.ne'])) (mul_le_mul_of_nonneg_right hNfar_ge hβ.le)
  have htsum_bound : ∑' k : ℕ, ((N_far + (k : ℝ)) * β) ^ (-(0 : ℝ)) *
      Real.exp (-(1 / 2 : ℝ) * ((N_far + (k : ℝ)) * β) ^ 2) ≤ β ^ 2 + β := by
    refine le_trans (tsum_pow_exp_neg_sq_le (β := β) (c := 1 / 2) (p := 0) (u := (N_far : ℝ))
      hβ (by norm_num) le_rfl hNfar_pos) ?_
    simp only [neg_zero, Real.rpow_zero, one_mul]
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * ((N_far : ℝ) * β) ^ 2) ≤ β ^ 2 := by
      have h1 : (2 * Real.sqrt L) ^ 2 ≤ ((N_far : ℝ) * β) ^ 2 := by nlinarith [Real.sqrt_nonneg L]
      rw [mul_pow, Real.sq_sqrt hL_pos.le] at h1
      calc
        Real.exp (-(1 / 2 : ℝ) * ((N_far : ℝ) * β) ^ 2) ≤ Real.exp (-(2 * L)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = β ^ 2 := by
          rw [show -(2 * L) = ((2 : ℕ) : ℝ) * Real.log β by simp only [L, Real.log_inv]; norm_num,
            Real.exp_nat_mul, Real.exp_log hβ]
    have hinv_le : (2 * (1 / 2 : ℝ) * (N_far : ℝ) * β ^ 2)⁻¹ ≤ β⁻¹ := by
      have h2 : (2 : ℝ) ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      exact inv_anti₀ hβ (by nlinarith)
    have h1p_le : 1 + (2 * (1 / 2 : ℝ) * (N_far : ℝ) * β ^ 2)⁻¹ ≤ 1 + β⁻¹ := by linarith
    exact le_trans (mul_le_mul hexp_le h1p_le (by positivity) (by positivity))
      (le_of_eq (by field_simp [hβ.ne']))
  have hterm_le : ∀ k : ℕ, P.real {ω | β * ((N_far + k : ℕ) : ℝ) < X (N_far + k : ℤ) ω} ≤
      ((N_far + (k : ℝ)) * β) ^ (-(0 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * ((N_far + (k : ℝ)) * β) ^ 2) := fun k ↦ by
    rw [measureReal_eval_gt_eq_gaussianQ hX,
      show β * ((N_far + k : ℕ) : ℝ) = (N_far + (k : ℝ)) * β by push_cast; ring]
    simp only [neg_zero, Real.rpow_zero, one_mul]
    have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two
      (show 0 ≤ (N_far + (k : ℝ)) * β by positivity)
    rw [show -((N_far + (k : ℝ)) * β) ^ 2 / 2 =
      -(1 / 2 : ℝ) * ((N_far + (k : ℝ)) * β) ^ 2 by ring] at hq
    linarith [Real.exp_nonneg (-(1 / 2 : ℝ) * ((N_far + (k : ℝ)) * β) ^ 2)]
  have hsumm_rhs : Summable (fun k : ℕ ↦ ((N_far + (k : ℝ)) * β) ^ (-(0 : ℝ)) *
      Real.exp (-(1 / 2 : ℝ) * ((N_far + (k : ℝ)) * β) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (r := Real.exp (-(1 / 2 : ℝ) * β ^ 2))
        (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [sq_pos_of_pos hβ] : -(1 / 2 : ℝ) * β ^ 2 < 0)))
    simp only [neg_zero, Real.rpow_zero, one_mul]; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hN1 : (1 : ℝ) ≤ (N_far : ℝ) := by
      exact_mod_cast (show 0 < N_far by exact_mod_cast hNfar_pos)
    have h1 : (k : ℝ) ≤ (N_far + (k : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [sq_nonneg β]
  have hsumm_lhs := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm_le hsumm_rhs
  refine le_trans ?_ (le_trans (hsumm_lhs.tsum_le_tsum hterm_le hsumm_rhs) htsum_bound)
  rw [measureReal_def]
  have h1 := measure_iUnion_le (μ := P)
    (fun k : ℕ ↦ {ω | β * ((N_far + k : ℕ) : ℝ) < X (N_far + k : ℤ) ω})
  rw [show (∑' k : ℕ, P {ω | β * ((N_far + k : ℕ) : ℝ) < X (N_far + k : ℤ) ω}) =
      ENNReal.ofReal (∑' k : ℕ, P.real {ω | β * ((N_far + k : ℕ) : ℝ) < X (N_far + k : ℤ) ω}) by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_lhs]
    exact tsum_congr fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm] at h1
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg) h1

private theorem single_block_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    {β y : ℝ} (hβ : 0 < β) (hβ_half : β < 1 / 2)
    (hρp : 0 < rhoFloor r β) (hρ_half : rhoFloor r β < 1 / 2)
    (hρy : |Real.sqrt (rhoFloor r β) * y| ≤ 1 / 8) (hL4 : 4 ≤ Real.log β⁻¹)
    (hAge : Real.sqrt (Real.log β⁻¹) ≤ normA 1 1 (β / Real.sqrt (1 - rhoFloor r β)))
    (hexpA : Real.exp (-(normA 1 1 (β / Real.sqrt (1 - rhoFloor r β))) ^ 2 / 2) =
      (β / Real.sqrt (1 - rhoFloor r β)) *
        (2 * Real.log (β / Real.sqrt (1 - rhoFloor r β))⁻¹) * Real.sqrt (2 * Real.pi))
    {l : ℕ} (hl1 : 1 ≤ l) (i₀ : ℤ) :
    let ρ := rhoFloor r β; let m := ⌊β⁻¹⌋₊
    let T_l := normB 1 1 β ρ + Real.sqrt ρ * y + (l : ℝ) / 2
    P.real {ω | ∃ k : Fin m, T_l < X (i₀ + (k : ℤ)) ω} ≤
      (1 / 2 : ℝ) * (Real.exp (-(32 * ρ)⁻¹)) ^ l +
        8 * Real.sqrt (2 * Real.pi) * Real.log β⁻¹ *
          (Real.exp (-Real.sqrt (Real.log β⁻¹) / 8)) ^ l := by
  have : IsProbabilityMeasure P := hX.isProb
  set L : ℝ := Real.log β⁻¹; set m : ℕ := ⌊β⁻¹⌋₊; set ρ : ℝ := rhoFloor r β
  set a' : ℝ := normA 1 1 (β / Real.sqrt (1 - ρ))
  set T_l : ℝ := normB 1 1 β ρ + Real.sqrt ρ * y + (l : ℝ) / 2
  set M_l : ℝ := (l : ℝ) / (4 * Real.sqrt ρ)
  have hL_pos : 0 < L := by linarith
  have hsqrt1mρ_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt1mρ_le1 : Real.sqrt (1 - ρ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hsqrt1mρ_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ρ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hl1_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  obtain ⟨Ω', _, P', Z, V, hP', hZ_meas, hV_meas, hV_law, hZ_law, _, hmap⟩ :=
    exists_convex_decomp_block hX hconv hr0 (by linarith : ρ < 1) i₀
  have hP_eq : P.real {ω | ∃ k : Fin m, T_l < X (i₀ + (k : ℤ)) ω} =
      P'.real {ω | ∃ k : Fin m, T_l < Real.sqrt (1 - ρ) * Z (k : ℤ) ω + Real.sqrt ρ * V ω} :=
    measureReal_preimage_eq_of_map_eq (S := {v : Fin m → ℝ | ∃ k : Fin m, T_l < v k})
      (measurable_pi_iff.mpr fun k ↦ hX.measurable _)
      (measurable_pi_iff.mpr fun k ↦ ((hZ_meas (k : ℤ)).const_mul _).add (hV_meas.const_mul _))
      (by rw [show {v : Fin m → ℝ | ∃ k : Fin m, T_l < v k} = ⋃ k : Fin m, {v | T_l < v k} by
            ext v; simp]
          exact MeasurableSet.iUnion fun k ↦
            measurableSet_lt measurable_const (measurable_pi_apply k))
      hmap
  have hsplit : {ω | ∃ k : Fin m, T_l < Real.sqrt (1 - ρ) * Z (k : ℤ) ω + Real.sqrt ρ * V ω} ⊆
      {ω | M_l < V ω} ∪ ⋃ k : Fin m, {ω | a' + (l : ℝ) / 8 < Z (k : ℤ) ω} := by
    intro ω ⟨k, hk⟩
    by_cases hV : M_l < V ω
    · exact Or.inl hV
    · right; push Not at hV; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      have hsqrtρ_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρp
      have hVM : Real.sqrt ρ * V ω ≤ (l : ℝ) / 4 :=
        le_trans (mul_le_mul_of_nonneg_left hV hsqrtρ_pos.le)
          (le_of_eq (by dsimp only [M_l]; field_simp [hsqrtρ_pos.ne']))
      have hrem_ge : (l : ℝ) / 8 ≤ Real.sqrt ρ * y + (l : ℝ) / 4 := by
        linarith [neg_le_of_abs_le hρy]
      have h1 : Real.sqrt (1 - ρ) * ((l : ℝ) / 8) ≤ (l : ℝ) / 8 := by nlinarith
      dsimp only [T_l] at hk; rw [normB_apply] at hk
      exact lt_of_mul_lt_mul_left (by linarith) hsqrt1mρ_pos.le
  have hV_prob : P'.real {ω | M_l < V ω} ≤ (1 / 2 : ℝ) * (Real.exp (-(32 * ρ)⁻¹)) ^ l := by
    rw [measureReal_Ioi_of_hasLaw_stdNormal hV_meas hV_law]
    refine le_trans (gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity)) ?_
    rw [← Real.exp_nat_mul]; gcongr
    rw [show -M_l ^ 2 / 2 = -((l : ℝ) ^ 2 / (32 * ρ)) by
      dsimp only [M_l]; rw [div_pow, mul_pow, Real.sq_sqrt hρp.le]; ring]
    have hle : (l : ℝ) * (32 * ρ)⁻¹ ≤ (l : ℝ) ^ 2 / (32 * ρ) := by
      rw [div_eq_mul_inv]; gcongr; nlinarith
    linarith
  have hZ_prob : P'.real (⋃ k : Fin m, {ω | a' + (l : ℝ) / 8 < Z (k : ℤ) ω}) ≤
      8 * Real.sqrt (2 * Real.pi) * L * (Real.exp (-Real.sqrt L / 8)) ^ l := by
    have ⟨_, hlog_ge, hlog_le⟩ := log_inv_div_sqrt_bounds hβ hL4 hρp.le hρ_half
    have hinv_le : (Real.sqrt (1 - ρ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hsqrt1mρ_pos two_pos]; linarith
    calc
      P'.real (⋃ k : Fin m, {ω | a' + (l : ℝ) / 8 < Z (k : ℤ) ω})
          ≤ ∑ k : Fin m, P'.real {ω | a' + (l : ℝ) / 8 < Z (k : ℤ) ω} :=
            measureReal_iUnion_fintype_le _
      _ = (m : ℝ) * gaussianQ (a' + (l : ℝ) / 8) := by
            simp [fun k : Fin m ↦ measureReal_Ioi_of_hasLaw_stdNormal (hZ_meas (k : ℤ))
              (hZ_law (k : ℤ)) (a' + (l : ℝ) / 8)]
      _ ≤ β⁻¹ * Real.exp (-(a' + (l : ℝ) / 8) ^ 2 / 2) := by
            have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two
              (show 0 ≤ a' + (l : ℝ) / 8 by linarith [Real.sqrt_nonneg L])
            exact mul_le_mul (Nat.floor_le (inv_nonneg.mpr hβ.le))
              (by linarith [Real.exp_nonneg (-(a' + (l : ℝ) / 8) ^ 2 / 2)])
              (gaussianQ_nonneg _) (inv_nonneg.mpr hβ.le)
      _ ≤ β⁻¹ * (Real.exp (-a' ^ 2 / 2) * Real.exp (-(Real.sqrt L / 8) * (l : ℝ))) := by
            gcongr; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have : Real.sqrt L / 8 * (l : ℝ) ≤ a' * ((l : ℝ) / 8) := by nlinarith
            nlinarith [sq_nonneg ((l : ℝ) / 8)]
      _ = (Real.sqrt (1 - ρ))⁻¹ * (2 * Real.log (β / Real.sqrt (1 - ρ))⁻¹) *
            Real.sqrt (2 * Real.pi) * (Real.exp (-Real.sqrt L / 8)) ^ l := by
            rw [hexpA, ← Real.exp_nat_mul,
              show (l : ℝ) * (-Real.sqrt L / 8) = -(Real.sqrt L / 8) * (l : ℝ) by ring]
            field_simp [hβ.ne', hsqrt1mρ_pos.ne']
      _ ≤ 8 * Real.sqrt (2 * Real.pi) * L * (Real.exp (-Real.sqrt L / 8)) ^ l := by
            have h1 : (Real.sqrt (1 - ρ))⁻¹ * (2 * Real.log (β / Real.sqrt (1 - ρ))⁻¹) ≤
                2 * (2 * L) := mul_le_mul hinv_le (by linarith) (by linarith) (by norm_num)
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [Real.sqrt_nonneg (2 * Real.pi)]) (by positivity)
  dsimp only
  change P.real {ω | ∃ k : Fin m, T_l < X (i₀ + (k : ℤ)) ω} ≤
    (1 / 2 : ℝ) * (Real.exp (-(32 * ρ)⁻¹)) ^ l +
      8 * Real.sqrt (2 * Real.pi) * L * (Real.exp (-Real.sqrt L / 8)) ^ l
  rw [hP_eq]
  exact (measureReal_mono hsplit (measure_ne_top P' _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hV_prob hZ_prob))

/-- **Repaired Lemma 3.6 (last-exit tail)**: under the convexity and strong-dependence hypotheses
of Theorem 2.3, `P(τ_β(X) ≤ u_β(y) + ⌊β⁻¹⌋₊) → 1` as `β → 0⁺`. -/
theorem lemma_3_6_tail_lastExit {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) (y : ℝ) :
    Tendsto (fun β : ℝ ↦
        P.real {ω | lastExit β X ω ≤ ((uStrongSeq r β y + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal)})
      (𝓝[>] 0) (𝓝 1) := by
  have : IsProbabilityMeasure P := hX.isProb
  have hρ0 := tendsto_rhoFloor_zero hr0; have hρ_pos := eventually_rhoFloor_pos hlog_top
  have hscaled := tendsto_div_sqrt_one_sub hρ0
  suffices hcompl : Tendsto (fun β : ℝ ↦
      P.real {ω | ¬ lastExit β X ω ≤ ((uStrongSeq r β y + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal)})
      (𝓝[>] 0) (𝓝 0) by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl; rw [sub_zero] at h1
    refine h1.congr' (Eventually.of_forall fun β ↦ ?_)
    have hm := measurableSet_lastExit_le β (fun n ↦ hX.measurable n)
      (uStrongSeq r β y + (⌊β⁻¹⌋₊ : ℝ))
    change 1 -
      P.real {ω | lastExit β X ω ≤ ((uStrongSeq r β y + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal)}ᶜ = _
    rw [probReal_compl_eq_one_sub hm]; ring
  let bound : ℝ → ℝ := fun β ↦ (β ^ 2 + β) +
      ((1 / 2 : ℝ) * (Real.exp (-(32 * rhoFloor r β)⁻¹) /
          (1 - Real.exp (-(32 * rhoFloor r β)⁻¹))) +
        8 * Real.sqrt (2 * Real.pi) * Real.log β⁻¹ *
          (Real.exp (-Real.sqrt (Real.log β⁻¹) / 8) /
            (1 - Real.exp (-Real.sqrt (Real.log β⁻¹) / 8))))
  have hbound_zero : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hfar : Tendsto (fun β : ℝ ↦ β ^ 2 + β) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.pow 2).add hid
    have hqρ : Tendsto (fun β : ℝ ↦ Real.exp (-(32 * rhoFloor r β)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      rw [tendsto_atTop]; intro M
      have hM : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      filter_upwards [hρ_pos,
        hρ0.eventually (Iio_mem_nhds (show (0 : ℝ) < (32 * max M 1)⁻¹ by positivity))]
        with β hρp hρlt
      have hle : 32 * rhoFloor r β < (max M 1)⁻¹ := by
        have := mul_lt_mul_of_pos_left hρlt (by norm_num : (0 : ℝ) < 32)
        rwa [show 32 * (32 * max M 1)⁻¹ = (max M 1)⁻¹ by field_simp [hM.ne']] at this
      have hinv := (inv_lt_inv₀ (inv_pos.mpr hM) (by positivity)).mpr hle
      rw [inv_inv] at hinv; exact le_trans (le_max_left M 1) hinv.le
    have hterm1 : Tendsto (fun β : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (-(32 * rhoFloor r β)⁻¹) /
        (1 - Real.exp (-(32 * rhoFloor r β)⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (hqρ.div (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hqρ) one_ne_zero)
    have hsL : Tendsto (fun β : ℝ ↦ Real.sqrt (Real.log β⁻¹) / 8) (𝓝[>] 0) atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_log_inv_atTop_nhdsGT).atTop_div_const (by norm_num)
    have hqL : Tendsto (fun β : ℝ ↦ Real.exp (-Real.sqrt (Real.log β⁻¹) / 8)) (𝓝[>] 0) (𝓝 0) := by
      rw [show (fun β : ℝ ↦ Real.exp (-Real.sqrt (Real.log β⁻¹) / 8)) =
        fun β ↦ Real.exp (-(Real.sqrt (Real.log β⁻¹) / 8)) by ext β; rw [neg_div]]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsL)
    have hL_exp : Tendsto (fun β : ℝ ↦
        Real.log β⁻¹ * Real.exp (-Real.sqrt (Real.log β⁻¹) / 8)) (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun β : ℝ ↦ 64 * ((Real.sqrt (Real.log β⁻¹) / 8) ^ 2 *
          Real.exp (-(Real.sqrt (Real.log β⁻¹) / 8)))) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using (tendsto_const_nhds (x := (64 : ℝ))).mul
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hsL)
      refine hlim.congr' ?_
      filter_upwards [tendsto_log_inv_atTop_nhdsGT.eventually_gt_atTop 0] with β hL
      rw [div_pow, Real.sq_sqrt hL.le, neg_div]; ring
    have hterm2 : Tendsto (fun β : ℝ ↦ 8 * Real.sqrt (2 * Real.pi) * Real.log β⁻¹ *
        (Real.exp (-Real.sqrt (Real.log β⁻¹) / 8) /
          (1 - Real.exp (-Real.sqrt (Real.log β⁻¹) / 8)))) (𝓝[>] 0) (𝓝 0) := by
      have hden : Tendsto (fun β : ℝ ↦ 1 - Real.exp (-Real.sqrt (Real.log β⁻¹) / 8))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hqL
      have hdiv := ((tendsto_const_nhds (x := 8 * Real.sqrt (2 * Real.pi))).mul hL_exp).div
        hden one_ne_zero
      rw [mul_zero, zero_div] at hdiv
      exact hdiv.congr' (Eventually.of_forall fun β ↦ by simp only [Pi.div_apply]; ring)
    simpa [bound] using hfar.add (hterm1.add hterm2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_zero
  have hsqrtρ_y : ∀ᶠ β in 𝓝[>] (0 : ℝ), |Real.sqrt (rhoFloor r β) * y| ≤ 1 / 8 := by
    have hs : Tendsto (fun β : ℝ ↦ Real.sqrt (rhoFloor r β)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hρ0
    have ha : Tendsto (fun β : ℝ ↦ |Real.sqrt (rhoFloor r β) * y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hs.mul (tendsto_const_nhds (x := y))).abs
    exact ha.eventually (Iic_mem_nhds (by norm_num))
  have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin,
    hid.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hρ_pos, hρ0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hsqrtρ_y,
    tendsto_log_inv_atTop_nhdsGT.eventually_ge_atTop 4,
    eventually_sqrt_log_le_of_div_sqrt_two_log (tendsto_normA_div_sqrt_two_log_scaled hρ0),
    hscaled.eventually eventually_normA_one_one_exp_neg_sq_div_two,
    (tendsto_beta_mul_uStrongSeq_atTop hr0 y).eventually_gt_atTop 0,
    tendsto_floor_inv_atTop.eventually_ge_atTop 1]
    with β (hβ : 0 < β) hβ_half hρp hρ_half hρy hL4 hAge hexpA hβu_pos hm1
  set L : ℝ := Real.log β⁻¹; set m : ℕ := ⌊β⁻¹⌋₊; set ρ : ℝ := rhoFloor r β
  set u : ℝ := uStrongSeq r β y; set N_far : ℕ := ⌈2 * β⁻¹ * Real.sqrt L⌉₊
  set n₀ : ℕ := ⌊u⌋₊ + 1; set K : ℕ := ⌈4 * Real.sqrt L⌉₊ + 1
  have hL_pos : 0 < L := by linarith
  have hu_pos : 0 < u := pos_of_mul_pos_right hβu_pos hβ.le
  have hsub : {ω | ¬ lastExit β X ω ≤ ((u + (m : ℝ) : ℝ) : EReal)} ⊆
      (⋃ k : ℕ, {ω | β * ((N_far + k : ℕ) : ℝ) < X (N_far + k : ℤ) ω}) ∪
      (⋃ l ∈ Finset.Icc 1 K, {ω | ∃ k : Fin m,
        normB 1 1 β ρ + Real.sqrt ρ * y + (l : ℝ) / 2 < X ((n₀ + l * m : ℤ) + (k : ℤ)) ω}) := by
    intro ω hω; rw [Set.mem_ofPred_eq, lastExit_le_iff] at hω; push Not at hω
    rcases hω with ⟨n, hn_gt, hXn⟩
    by_cases hfar : N_far ≤ n
    · left; refine Set.mem_iUnion.mpr ⟨n - N_far, ?_⟩; rw [Set.mem_ofPred_eq]
      have hadd : N_far + (n - N_far) = n := Nat.add_sub_cancel' hfar
      rw [hadd, show (N_far : ℤ) + ((n - N_far : ℕ) : ℤ) = (n : ℤ) by exact_mod_cast hadd]
      exact hXn
    · right; push Not at hfar
      have hfloor_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_pos.le
      have hn_ge_n0m : n₀ + m ≤ n := by
        have : ⌊u⌋₊ + m < n := by
          exact_mod_cast (show ((⌊u⌋₊ + m : ℕ) : ℝ) < (n : ℝ) by push_cast; linarith)
        omega
      let d : ℕ := n - n₀; let l : ℕ := d / m; let k : ℕ := d % m
      have hm_pos : 0 < m := by omega
      have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
      have hm_ge_half : β⁻¹ / 2 ≤ (m : ℝ) := by
        have := Nat.lt_floor_add_one β⁻¹
        have : (2 : ℝ) < β⁻¹ := by rw [lt_inv_comm₀ zero_lt_two hβ]; linarith
        linarith
      have hNfar_le : (N_far : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (m : ℝ) := by
        have hN_lt := Nat.ceil_lt_add_one (show 0 ≤ 2 * β⁻¹ * Real.sqrt L by positivity)
        have hK_ge : 4 * Real.sqrt L + 1 ≤ (K : ℝ) := by
          have := Nat.le_ceil (4 * Real.sqrt L); dsimp only [K]; push_cast; linarith
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have : 2 * β⁻¹ * Real.sqrt L + 1 ≤ (K : ℝ) * (m : ℝ) := by nlinarith [Real.sqrt_nonneg L]
        push_cast; nlinarith
      have hlK : l ≤ K := by
        have hd_lt : d < (K + 1) * m := by
          have h1 : (d : ℝ) < (N_far : ℝ) := by exact_mod_cast (show d < N_far by omega)
          exact_mod_cast (show (d : ℝ) < (((K + 1) * m : ℕ) : ℝ) by
            push_cast at hNfar_le ⊢; linarith)
        have := (Nat.div_lt_iff_lt_mul hm_pos).mpr hd_lt; omega
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hl1, hlK⟩) ⟨⟨k, Nat.mod_lt d hm_pos⟩, ?_⟩
      have hn_eq : n₀ + l * m + k = n := by
        have hdm := Nat.div_add_mod d m
        change m * l + k = d at hdm
        dsimp only [d] at hdm
        rw [Nat.mul_comm] at hdm
        omega
      rw [show (n₀ + l * m : ℤ) + (k : ℤ) = (n : ℤ) by exact_mod_cast hn_eq]
      have hβm_ge : (1 / 2 : ℝ) ≤ β * (m : ℝ) := by
        have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one β⁻¹) hβ
        rw [mul_inv_cancel₀ hβ.ne', mul_add, mul_one] at this; linarith
      have hn0_gt : u < (n₀ : ℝ) := by
        dsimp only [n₀]; push_cast; exact Nat.lt_floor_add_one u
      have hβu_eq : β * u = normB 1 1 β ρ + Real.sqrt ρ * y := by
        simp only [u, ρ, uStrongSeq_apply, normUStrongFull_apply, Nat.cast_one, inv_one, mul_one]
        field_simp [hβ.ne']
      refine lt_of_le_of_lt ?_ hXn
      rw [show (n : ℝ) = (n₀ : ℝ) + (l : ℝ) * (m : ℝ) + (k : ℝ) by exact_mod_cast hn_eq.symm,
        ← hβu_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
  have hblocks_sum : P.real (⋃ l ∈ Finset.Icc 1 K, {ω | ∃ k : Fin m,
        normB 1 1 β ρ + Real.sqrt ρ * y + (l : ℝ) / 2 < X ((n₀ + l * m : ℤ) + (k : ℤ)) ω}) ≤
      (1 / 2 : ℝ) * (Real.exp (-(32 * ρ)⁻¹) / (1 - Real.exp (-(32 * ρ)⁻¹))) +
        8 * Real.sqrt (2 * Real.pi) * L *
          (Real.exp (-Real.sqrt L / 8) / (1 - Real.exp (-Real.sqrt L / 8))) := by
    calc
      _ ≤ ∑ l ∈ Finset.Icc 1 K, P.real {ω | ∃ k : Fin m,
            normB 1 1 β ρ + Real.sqrt ρ * y + (l : ℝ) / 2 < X ((n₀ + l * m : ℤ) + (k : ℤ)) ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) * (Real.exp (-(32 * ρ)⁻¹)) ^ l +
            8 * Real.sqrt (2 * Real.pi) * L * (Real.exp (-Real.sqrt L / 8)) ^ l) :=
          Finset.sum_le_sum fun l hl ↦ single_block_tail_le hX hconv hr0 hβ hβ_half hρp hρ_half
            hρy hL4 hAge hexpA (Finset.mem_Icc.mp hl).1 (n₀ + l * m : ℤ)
      _ = (1 / 2 : ℝ) * (∑ l ∈ Finset.Icc 1 K, (Real.exp (-(32 * ρ)⁻¹)) ^ l) +
            8 * Real.sqrt (2 * Real.pi) * L *
              (∑ l ∈ Finset.Icc 1 K, (Real.exp (-Real.sqrt L / 8)) ^ l) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          · exact sum_Icc_geom_le (Real.exp_nonneg _)
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))) K
          · exact sum_Icc_geom_le (Real.exp_nonneg _)
              (Real.exp_lt_one_iff.mpr (by linarith [Real.sqrt_pos.mpr hL_pos])) K
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (far_tail_measureReal_le hX hβ hL4) hblocks_sum))

private theorem firstCrossing_ge_eq_lastExit_neg {Ω : Type*} (β u : ℝ) (hu : 0 < u)
    (X : ℤ → Ω → ℝ) :
    {ω | -(u : EReal) ≤ firstCrossing β X ω} =
      {ω | lastExit β (fun i ↦ X (-i)) ω ≤ (u : EReal)} := by
  ext ω; simp only [Set.mem_ofPred_eq, lastExit_le_iff, firstCrossing_ge_iff]
  constructor
  · intro h n hn; simpa [mul_neg, neg_mul] using h (-(n : ℤ)) (by push_cast; linarith)
  · intro h i hi
    have hi_neg : i < 0 := by exact_mod_cast (lt_of_lt_of_le hi (by linarith) : (i : ℝ) < 0)
    have hi_eq : -(i.natAbs : ℤ) = i := by omega
    have hi_r : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
    have hle := h i.natAbs (by linarith); rw [hi_eq] at hle
    rwa [← (show β * (i.natAbs : ℝ) = -β * (i : ℝ) by rw [← hi_r]; ring)]

/-- **Repaired Lemma 3.6 (first-crossing tail)**: under the convexity and strong-dependence
hypotheses of Theorem 2.3, `P(Υ_β(X) ≥ -(u_β(x) + ⌊β⁻¹⌋₊)) → 1` as `β → 0⁺`. -/
theorem lemma_3_6_tail_firstCrossing {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) (x : ℝ) :
    Tendsto (fun β : ℝ ↦
        P.real {ω | -((uStrongSeq r β x + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal) ≤ firstCrossing β X ω})
      (𝓝[>] 0) (𝓝 1) := by
  refine
    (lemma_3_6_tail_lastExit (isStationaryStdGaussianSeq_neg hX) hconv hr0 hlog_top x).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_beta_mul_uStrongSeq_atTop hr0 x).eventually_gt_atTop 0] with β (hβ : 0 < β) hβu
  rw [firstCrossing_ge_eq_lastExit_neg β _
    (by linarith [pos_of_mul_pos_right hβu hβ.le, Nat.cast_nonneg (α := ℝ) ⌊β⁻¹⌋₊]) X]

private theorem pos_window_symmDiff_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let B : Set Ω := {ω | lastExit β X ω ≤ (u : EReal)}
    let B' : Set Ω := posFloorWindowEvent β u X
    let F : Set Ω := {ω | lastExit β X ω ≤ ((u + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal)}
    P.real (B \ B') + P.real (B' \ B) ≤ (1 - P.real F) + 2 * gaussianQ (β * u) := by
  have : IsProbabilityMeasure P := hX.isProb
  set m : ℕ := ⌊β⁻¹⌋₊; let B : Set Ω := {ω | lastExit β X ω ≤ (u : EReal)}
  let B' : Set Ω := posFloorWindowEvent β u X
  let F : Set Ω := {ω | lastExit β X ω ≤ ((u + (m : ℝ) : ℝ) : EReal)}
  have h1 : P.real (B \ B') ≤ gaussianQ (β * u) := by
    refine (measureReal_mono (s₂ := {ω | β * u < X ⌊u⌋ ω}) ?_ (measure_ne_top P _)).trans_eq
      (measureReal_eval_gt_eq_gaussianQ hX _ _)
    intro ω ⟨hB, hnotB'⟩
    simp only [B, Set.mem_ofPred_eq, lastExit_le_iff] at hB
    simp only [B', mem_posFloorWindowEvent_iff] at hnotB'; push Not at hnotB'
    rcases hnotB' with ⟨j, hj_ge, _, hgt⟩
    have hj_pos : 0 < j := by exact_mod_cast (lt_of_lt_of_le hu hj_ge : (0 : ℝ) < (j : ℝ))
    have hj_eq : (j : ℝ) = u := by
      by_contra hne
      have hj_nat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_pos.le
      have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hj_nat
      have hle := hB j.toNat (by rw [hcast]; exact lt_of_le_of_ne hj_ge (Ne.symm hne))
      rw [hj_nat, hcast] at hle; exact not_le.mpr hgt hle
    rw [Set.mem_ofPred_eq, show ⌊u⌋ = j by rw [← hj_eq, Int.floor_intCast], ← hj_eq]; exact hgt
  have h2 : P.real (B' \ B) ≤ (1 - P.real F) + gaussianQ (β * u) := by
    have hsub : B' \ B ⊆ Fᶜ ∪ {ω | β * (u + (m : ℝ)) < X ⌊u + (m : ℝ)⌋ ω} := by
      intro ω ⟨hB', hnotB⟩
      simp only [B', mem_posFloorWindowEvent_iff] at hB'
      simp only [B, Set.mem_ofPred_eq, lastExit_le_iff] at hnotB; push Not at hnotB
      rcases hnotB with ⟨n, hn_gt, hgt⟩
      have hn_ge : u + (m : ℝ) ≤ (n : ℝ) := by
        by_contra hlt; push Not at hlt
        exact not_le.mpr hgt (hB' (n : ℤ) (by push_cast; linarith) (by push_cast; exact hlt))
      by_cases heq : (n : ℝ) = u + (m : ℝ)
      · right; rw [Set.mem_ofPred_eq, show ⌊u + (m : ℝ)⌋ = (n : ℤ) by
          rw [← heq]; exact_mod_cast Int.floor_intCast (n : ℤ), ← heq]; exact hgt
      · left; simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, lastExit_le_iff]; push Not
        exact ⟨n, lt_of_le_of_ne hn_ge (Ne.symm heq), hgt⟩
    have hQle := antitone_gaussianQ (by nlinarith [Nat.cast_nonneg (α := ℝ) m] :
      β * u ≤ β * (u + (m : ℝ)))
    calc
      P.real (B' \ B) ≤ P.real Fᶜ + P.real {ω | β * (u + (m : ℝ)) < X ⌊u + (m : ℝ)⌋ ω} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
      _ = (1 - P.real F) + gaussianQ (β * (u + (m : ℝ))) := by
        rw [probReal_compl_eq_one_sub (measurableSet_lastExit_le β (fun n ↦ hX.measurable n) _),
          measureReal_eval_gt_eq_gaussianQ hX]
      _ ≤ (1 - P.real F) + gaussianQ (β * u) := by linarith
  linarith

/-- **Repaired Lemma 3.6**: under the conditions of Theorem 2.3, the probability of the joint
crossing/last-exit event `{Υ_β(X) ≥ -u_β(x), τ_β(X) ≤ u_β(y)}` and that of the truncated
integer-part window event `negFloorWindowEvent β (u_β(x)) X ∩ posFloorWindowEvent β (u_β(y)) X`
have difference tending to `0` as `β → 0⁺`. -/
theorem lemma_3_6 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryStdGaussianSeq X P r)
    (hconv : IsConvexSeq r) (hr0 : Tendsto r atTop (𝓝 0))
    (hlog_top : Tendsto (fun n : ℕ ↦ r n * Real.log n) atTop atTop) (x y : ℝ) :
    Tendsto (fun β : ℝ ↦
        |P.real {ω | -(uStrongSeq r β x : EReal) ≤ firstCrossing β X ω ∧
              lastExit β X ω ≤ (uStrongSeq r β y : EReal)} -
          P.real (negFloorWindowEvent β (uStrongSeq r β x) X ∩
              posFloorWindowEvent β (uStrongSeq r β y) X)|) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hX.isProb
  have hQx := tendsto_gaussianQ_atTop.comp (tendsto_beta_mul_uStrongSeq_atTop hr0 x)
  have hQy := tendsto_gaussianQ_atTop.comp (tendsto_beta_mul_uStrongSeq_atTop hr0 y)
  have h1 : Tendsto (fun β : ℝ ↦
      1 - P.real {ω | -((uStrongSeq r β x + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal) ≤ firstCrossing β X ω})
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (lemma_3_6_tail_firstCrossing hX hconv hr0 hlog_top x)
  have h2 : Tendsto (fun β : ℝ ↦
      1 - P.real {ω | lastExit β X ω ≤ ((uStrongSeq r β y + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal)})
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (lemma_3_6_tail_lastExit hX hconv hr0 hlog_top y)
  have hsum_lim : Tendsto (fun β : ℝ ↦
      (1 - P.real {ω | -((uStrongSeq r β x + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal) ≤
          firstCrossing β X ω} + 2 * gaussianQ (β * uStrongSeq r β x)) +
      (1 - P.real {ω | lastExit β X ω ≤ ((uStrongSeq r β y + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal)} +
        2 * gaussianQ (β * uStrongSeq r β y))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hQx)).add
      (h2.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hQy))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsum_lim
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_beta_mul_uStrongSeq_atTop hr0 x).eventually_gt_atTop 0,
    (tendsto_beta_mul_uStrongSeq_atTop hr0 y).eventually_gt_atTop 0] with β (hβ : 0 < β) hβux hβuy
  set ux := uStrongSeq r β x; set uy := uStrongSeq r β y
  have hux_pos : 0 < ux := pos_of_mul_pos_right hβux hβ.le
  have huy_pos : 0 < uy := pos_of_mul_pos_right hβuy hβ.le
  let A : Set Ω := {ω | -(ux : EReal) ≤ firstCrossing β X ω}; let A' := negFloorWindowEvent β ux X
  let B : Set Ω := {ω | lastExit β X ω ≤ (uy : EReal)}; let B' := posFloorWindowEvent β uy X
  have hA_bound : P.real (A \ A') + P.real (A' \ A) ≤
      (1 - P.real {ω | -((ux + (⌊β⁻¹⌋₊ : ℝ) : ℝ) : EReal) ≤ firstCrossing β X ω}) +
        2 * gaussianQ (β * ux) := by
    have hneg := pos_window_symmDiff_le (isStationaryStdGaussianSeq_neg hX) hβ hux_pos
    have huxm : 0 < ux + (⌊β⁻¹⌋₊ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌊β⁻¹⌋₊]
    rwa [← firstCrossing_ge_eq_lastExit_neg β ux hux_pos X,
      ← negFloorWindowEvent_eq_posFloorWindowEvent_neg β ux X,
      ← firstCrossing_ge_eq_lastExit_neg β (ux + (⌊β⁻¹⌋₊ : ℝ)) huxm X] at hneg
  have hB_bound := pos_window_symmDiff_le hX hβ huy_pos
  have hdiff_le : ∀ S T : Set Ω,
      |P.real S - P.real T| ≤ P.real (S \ T) + P.real (T \ S) := fun S T ↦ by
    have hST_sub : S ⊆ T ∪ (S \ T) := fun ω hω ↦ by
      by_cases h : ω ∈ T <;> simp [h, hω]
    have hTS_sub : T ⊆ S ∪ (T \ S) := fun ω hω ↦ by
      by_cases h : ω ∈ S <;> simp [h, hω]
    have hST := (measureReal_mono hST_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have hTS := (measureReal_mono hTS_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := P) (s := S \ T),
      measureReal_nonneg (μ := P) (s := T \ S)]
  have h1_sub : (A ∩ B) \ (A' ∩ B') ⊆ (A \ A') ∪ (B \ B') := fun ω ⟨⟨hA, hB⟩, hn⟩ ↦ by
    by_cases h : ω ∈ A'
    · exact Or.inr ⟨hB, fun hB' ↦ hn ⟨h, hB'⟩⟩
    · exact Or.inl ⟨hA, h⟩
  have h2_sub : (A' ∩ B') \ (A ∩ B) ⊆ (A' \ A) ∪ (B' \ B) := fun ω ⟨⟨hA', hB'⟩, hn⟩ ↦ by
    by_cases h : ω ∈ A
    · exact Or.inr ⟨hB', fun hB ↦ hn ⟨h, hB⟩⟩
    · exact Or.inl ⟨hA', h⟩
  have h1' : P.real ((A ∩ B) \ (A' ∩ B')) ≤ P.real (A \ A') + P.real (B \ B') :=
    (measureReal_mono h1_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have h2' : P.real ((A' ∩ B') \ (A ∩ B)) ≤ P.real (A' \ A) + P.real (B' \ B) :=
    (measureReal_mono h2_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  change |P.real (A ∩ B) - P.real (A' ∩ B')| ≤ _; linarith [hdiff_le (A ∩ B) (A' ∩ B')]

end

end Papers.arxiv_2303_01088
