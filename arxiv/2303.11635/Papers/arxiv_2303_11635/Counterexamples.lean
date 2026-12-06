module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Huo, Yasutaka Shimizu, "A tail estimate
   for empirical processes of multivariate Gaussian under general dependence", arXiv:2303.11635,
   https://arxiv.org/abs/2303.11635. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11635.Hermite
public import Papers.arxiv_2303_11635.Indicators
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Formalization Notes Counterexamples and Non-Vacuity Benchmark

Explicit compiling counterexamples on genuine Gaussian and indicator objects demonstrating each
mathematical discrepancy logged in `README.md#formalization-notes`, together with an explicit
non-i.i.d. stationary 1-step moving-average Gaussian process witness satisfying all hypotheses of
Theorem 5.3 simultaneously.

## Main declarations

- **Errata counterexamples**:
  - `normHermite_div_variance_sq_integral_ne_one`: for $\sigma = 4$:
    $\int (H_1(t / \sigma))^2 \, d\gamma(t) = 1 / 4 \ne 1$ under $\gamma = \mathcal{N}(0, 4)$,
    showing the orthonormal scale is $t / \sqrt{\sigma}$, not $t / \sigma$.
  - `bivariate_signed_corr_sum_lt_hermite2_variance`: for the bivariate centered Gaussian vector
    $Z \sim \mathcal{N}(0, \text{bivarCorrMatrix } (-3/4))$ and $f = H_2 \in L^2(\mathcal{N}(0,1))$,
    $\mathbb{E}[\widehat{P_2}(f)^2] = 25/32 > 1/8 = (\Delta_2 / 4) \|f\|_2^2$, refuting the signed
    $\Delta_n$ bound of Lemma 4.1 when negative correlations occur.
  - `l2Dist_centeredIndicator_dyadicGridFinset_gt`: at resolution $\delta = 1/16$ ($m = 4$), the
    centered half-line indicator at quantile $p = 1/32$ has $L^2(\gamma)$ distance at least
    $\sqrt{31/1024} > 1/8 = 2\delta$ to every element of $\{0\} \cup F_\delta$, showing that the
    proof's specific grid at scale $2^{-(m+1)} < \delta \le 2^{-m}$ in Lemma 5.1 fails the
    $2\delta$ covering radius (whereas the literal existential statement of Lemma 5.1 holds at
    the finer dyadic scale $\delta' = 2\delta^2$).
- **Non-vacuity benchmark on a dependent Gaussian process**:
  - `ma1GaussianMeasure`, `ma1Process`, `isGaussianProcess_ma1Process`, `hasLaw_ma1Process`,
    `covariance_ma1Process_zero_one`, `absCorrSum_ma1Process_le`,
    `tendsto_empiricalProcessSize_ma1Process_div_nat_rpow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_11635

/-! ### 1. Section 4 Variance vs. Standard-Deviation Scale Counterexample -/

/-- **Erratum 1 counterexample (Section 4)**: under $\gamma = \mathcal{N}(0, \sigma)$ with variance
$\sigma = 4 > 0$, dividing by the variance $\sigma$ rather than the standard deviation
$\sqrt{\sigma} = 2$ yields $\int (H_1(t / 4))^2 \, d\gamma(t) = 1 / 4 \ne 1$. -/
theorem normHermite_div_variance_sq_integral_ne_one :
    (∫ t, (ProbabilityTheory.normHermite 1 (t / 4)) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 4)) =
      1 / 4 ∧
    (∫ t, (ProbabilityTheory.normHermite 1 (t / 4)) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 4)) ≠
      1 := by
  have hmeas : ProbabilityTheory.gaussianReal 0 4 = scaledGaussianMeasure 2 := by
    rw [scaledGaussianMeasure_def]
    congr 1
    ext
    norm_num
  have hrew : (fun t : ℝ ↦ (ProbabilityTheory.normHermite 1 (t / 4)) ^ 2) =
      fun t : ℝ ↦ (1 / 4 : ℝ) *
        (ProbabilityTheory.normHermite 1 (t / 2) * ProbabilityTheory.normHermite 1 (t / 2)) := by
    ext t
    simp only [ProbabilityTheory.normHermite_one]
    ring
  have hint :
      (∫ t, (ProbabilityTheory.normHermite 1 (t / 4)) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 4)) =
        1 / 4 := by
    rw [hmeas, hrew, integral_const_mul,
      integral_normHermite_div_mul_scaledGaussianMeasure (by norm_num : (0 : ℝ) < 2) 1 1]
    norm_num
  exact ⟨hint, by linarith⟩

/-! ### 2. Section 4 Lemma 4.1 Signed-$\Delta_2$ Counterexample -/

/-- **Erratum 2 counterexample (Section 4, Lemma 4.1)**: for the negatively correlated bivariate
centered Gaussian vector $Z \sim \mathcal{N}(0, \text{bivarCorrMatrix } (-3/4))$ ($\sigma = 1$,
$d_{11} = d_{22} = 1$, $d_{12} = d_{21} = -3/4$, $\Delta_2 = 1/2$) and $f = H_2$, we obtain
$\int ((H_2(x_0) + H_2(x_1))/2)^2 \, dP(x) = 25/32 > 1/8 = (\Delta_2 / 4) \|H_2\|_{L^2(\gamma)}^2$.
-/
theorem bivariate_signed_corr_sum_lt_hermite2_variance :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.multivariateGaussian 0 (bivarCorrMatrix (-(3 / 4 : ℝ)))
    let Δ₂ : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, bivarCorrMatrix (-(3 / 4 : ℝ)) i j
    Δ₂ = 1 / 2 ∧
      (Δ₂ / 4) *
          (∫ t, ProbabilityTheory.normHermite 2 t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) <
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ((ProbabilityTheory.normHermite 2 (x 0) + ProbabilityTheory.normHermite 2 (x 1)) / 2) ^ 2
            ∂P := by
  intro P Δ₂
  have hΔ : Δ₂ = 1 / 2 := by
    dsimp only [Δ₂]
    simp only [Fin.sum_univ_two, bivarCorrMatrix_apply]
    norm_num
  have hnorm2 :
      (∫ t, ProbabilityTheory.normHermite 2 t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) = 1 := by
    simpa [sq] using ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal 2 2
  have hρ : |-(3 / 4 : ℝ)| ≤ 1 := by norm_num
  have hS : (bivarCorrMatrix (-(3 / 4 : ℝ))).PosSemidef := posSemidef_bivarCorrMatrix hρ
  have hdiag : ∀ i : Fin 2,
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ProbabilityTheory.normHermite 2 (x i) * ProbabilityTheory.normHermite 2 (x i) ∂P) = 1 := by
    intro i
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := i)
    have hcont : Continuous (fun t : ℝ ↦
        ProbabilityTheory.normHermite 2 t * ProbabilityTheory.normHermite 2 t) :=
      (ProbabilityTheory.continuous_normHermite 2).mul (ProbabilityTheory.continuous_normHermite 2)
    have hmap_int : ∫ t : ℝ, ProbabilityTheory.normHermite 2 t * ProbabilityTheory.normHermite 2 t
          ∂(P.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ProbabilityTheory.normHermite 2 (x i) * ProbabilityTheory.normHermite 2 (x i) ∂P :=
      integral_map hmp.aemeasurable hcont.aestronglyMeasurable
    rw [← hmap_int, hmp.map_eq]
    simpa using ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal 2 2
  have hcross :
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 1) ∂P) =
        9 / 16 := by
    have h := integral_normHermite_bivarCorrMatrix hρ 2 2
    norm_num at h
    exact h
  have hint_prod : ∀ i j : Fin 2,
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.normHermite 2 (x i) * ProbabilityTheory.normHermite 2 (x j)) P := by
    have hmem : ∀ i : Fin 2,
        MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ProbabilityTheory.normHermite 2 (x i)) 2 P := by
      intro i
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) P
          (ProbabilityTheory.gaussianReal 0 1) := by
        simpa [P, bivarCorrMatrix_apply] using
          ProbabilityTheory.measurePreserving_eval_multivariateGaussian
            (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := i)
      exact (ProbabilityTheory.memLp_normHermite_gaussianReal 2
        ENNReal.coe_ne_top).comp_measurePreserving hmp
    intro i j
    exact (hmem i).integrable_mul (hmem j)
  have hexpand :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((ProbabilityTheory.normHermite 2 (x 0) + ProbabilityTheory.normHermite 2 (x 1)) / 2) ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) *
        ((ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 0) +
          2 * (ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 1))) +
          ProbabilityTheory.normHermite 2 (x 1) * ProbabilityTheory.normHermite 2 (x 1)) := by
    ext x; ring
  have h12 :
      (∫ x : EuclideanSpace ℝ (Fin 2),
        (ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 0) +
          2 * (ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 1)))
          ∂P) = 1 + 2 * (9 / 16) := by
    rw [integral_add (hint_prod 0 0) ((hint_prod 0 1).const_mul 2), integral_const_mul,
      hdiag 0, hcross]
  have hint12 :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 0) +
          2 * (ProbabilityTheory.normHermite 2 (x 0) * ProbabilityTheory.normHermite 2 (x 1))) P :=
    (hint_prod 0 0).add ((hint_prod 0 1).const_mul 2)
  have htrue :
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ((ProbabilityTheory.normHermite 2 (x 0) + ProbabilityTheory.normHermite 2 (x 1)) / 2) ^ 2
          ∂P) = 25 / 32 := by
    rw [hexpand, integral_const_mul, integral_add hint12 (hint_prod 1 1), h12, hdiag 1]
    norm_num
  refine ⟨hΔ, ?_⟩
  rw [hΔ, hnorm2, htrue]
  norm_num

/-! ### 3. Section 5 Lemma 5.1 $2\delta$ Covering Radius Counterexample -/

/-- **Lemma 5.1 proof-scale counterexample (Section 5, lines 192–193)**: for any atomless
probability measure `γ` on `ℝ` (such as `gaussianReal 0 1`), the grid constructed in the proof of
Lemma 5.1 at dyadic resolution $\delta = 1/16$ ($m = 4$) fails the $2\delta$ $L^2(\gamma)$ bound:
the centered half-line indicator at quantile $p = 1/32$ has $L^2(\gamma)$ distance strictly greater
than $2\delta = 1/8$ to every element of $\{0\} \cup F_\delta$. (The literal existential statement
of Lemma 5.1 instead holds at the finer dyadic scale $\delta' = 2\delta^2$; see
`exists_finset_indicator_chaining_bound`.) -/
theorem l2Dist_centeredIndicator_dyadicGridFinset_gt (γ : Measure ℝ) [IsProbabilityMeasure γ]
    [NullSingletonClass γ] :
    let x : ℝ := Measure.quantile γ (1 / 32)
    centeredIndicator γ x ∈ indicatorClass γ ∧
      ∀ g, g = 0 ∨ g ∈ dyadicGridFinset γ 4 →
        2 * (1 / 16 : ℝ) < l2Dist γ (centeredIndicator γ x) g := by
  intro x
  classical
  refine ⟨⟨x, rfl⟩, fun g hg ↦ ?_⟩
  have hcdf_x : ProbabilityTheory.cdf γ x = 1 / 32 :=
    Measure.cdf_quantile_of_noAtoms γ (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) < 1)
  have h2d : 2 * (1 / 16 : ℝ) = Real.sqrt (16 / 1024) := by
    rw [show (16 / 1024 : ℝ) = (2 * (1 / 16 : ℝ)) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases hg with rfl | hg'
  · rw [l2Dist_centeredIndicator_zero_eq_sqrt, hcdf_x, h2d]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [dyadicGridFinset_def] at hg'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg'
    obtain ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
    have hcdf_j : ProbabilityTheory.cdf γ (dyadicQuantile γ 4 j) = (j : ℝ) / (2 : ℝ) ^ 4 :=
      cdf_dyadicQuantile_eq hj0 hjm
    rw [l2Dist_centeredIndicator_eq_sqrt, hcdf_x, hcdf_j, h2d]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
    have hj_le15 : (j : ℝ) ≤ 15 := by exact_mod_cast (by omega : j ≤ 15)
    have hdiff : |(1 / 32 : ℝ) - (j : ℝ) / (2 : ℝ) ^ 4| = (2 * (j : ℝ) - 1) / 32 := by
      have hpos : 0 ≤ (j : ℝ) / (2 : ℝ) ^ 4 - 1 / 32 := by linarith
      rw [abs_sub_comm, abs_of_nonneg hpos]
      ring
    rw [hdiff]
    nlinarith [sq_nonneg ((j : ℝ) - 1), sq_nonneg ((j : ℝ) - 15)]

/-! ### 4. Non-Vacuity Benchmark: Stationary Dependent Moving-Average Gaussian Process -/

/-- Canonical infinite product probability measure $\bigotimes_{k \in \mathbb{N}} \mathcal{N}(0, 1)$
on $\mathbb{N} \to \mathbb{R}$. -/
def ma1GaussianMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1)

private instance instIsProbabilityMeasureMa1GaussianMeasure :
    IsProbabilityMeasure ma1GaussianMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Stationary centered 1-step moving-average Gaussian sequence
$X_k(\omega) = (\omega_k + \omega_{k+1}) / \sqrt{2}$ with unit variance and lag-1 correlation
$1/2$. -/
def ma1Process (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (1 / Real.sqrt 2) * ω k + (1 / Real.sqrt 2) * ω (k + 1)

private lemma hasLaw_eval_ma1GaussianMeasure (k : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω k) (ProbabilityTheory.gaussianReal 0 1)
      ma1GaussianMeasure :=
  ⟨(measurable_pi_apply k).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) k⟩

/-- Each coordinate $X_k$ of `ma1Process` has marginal distribution $\mathcal{N}(0, 1)$. -/
theorem hasLaw_ma1Process (k : ℕ) :
    ProbabilityTheory.HasLaw (ma1Process k) (ProbabilityTheory.gaussianReal 0 1)
      ma1GaussianMeasure := by
  have hpair_meas : Measurable (fun ω : ℕ → ℝ ↦ (ω k, ω (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hpair_map : ma1GaussianMeasure.map (fun ω : ℕ → ℝ ↦ (ω k, ω (k + 1))) =
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) :=
    Measure.infinitePi_map_eval_prod (Nat.ne_of_lt (Nat.lt_succ_self k))
  have hlin : Measurable (fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * p.1 + (1 / Real.sqrt 2) * p.2) :=
    by fun_prop
  have hab : (1 / Real.sqrt 2 : ℝ) ^ 2 + (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨(hlin.comp hpair_meas).aemeasurable, ?_⟩
  change ma1GaussianMeasure.map
      ((fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * p.1 + (1 / Real.sqrt 2) * p.2) ∘
        fun ω : ℕ → ℝ ↦ (ω k, ω (k + 1))) = ProbabilityTheory.gaussianReal 0 1
  rw [← Measure.map_map hlin hpair_meas, hpair_map,
    TauCeti.Probability.gaussianReal_map_linear_combination _ _ hab]

/-- `ma1Process` is a genuine Gaussian process on `ma1GaussianMeasure`. -/
theorem isGaussianProcess_ma1Process :
    ProbabilityTheory.IsGaussianProcess ma1Process ma1GaussianMeasure := by
  have hindep := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) (fun _ ↦ measurable_id)
  have hcoord : ProbabilityTheory.IsGaussianProcess (fun k (ω : ℕ → ℝ) ↦ ω k)
      ma1GaussianMeasure :=
    ⟨fun I ↦
      (hindep.precomp (Subtype.val_injective (p := (· ∈ I)))).hasGaussianLaw
        (fun i ↦ (hasLaw_eval_ma1GaussianMeasure i.1).hasGaussianLaw)⟩
  refine hcoord.of_isGaussianProcess fun s ↦ ?_
  let I : Finset ℕ := {s, s + 1}
  have hs_mem : s ∈ I := Finset.mem_insert_self s _
  have hs1_mem : s + 1 ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let L : (I → ℝ) →L[ℝ] ℝ :=
    (1 / Real.sqrt 2) • ContinuousLinearMap.proj ⟨s, hs_mem⟩ +
      (1 / Real.sqrt 2) • ContinuousLinearMap.proj ⟨s + 1, hs1_mem⟩
  refine ⟨I, L, fun ω ↦ ?_⟩
  simp [L, ma1Process]

private lemma covariance_eval_ma1GaussianMeasure (a b : ℕ) :
    cov[fun ω : ℕ → ℝ ↦ ω a, fun ω : ℕ → ℝ ↦ ω b; ma1GaussianMeasure] =
      if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, covariance_self (measurable_pi_apply a).aemeasurable,
      (hasLaw_eval_ma1GaussianMeasure a).variance_eq]
    simp
  · simp only [hab, ↓reduceIte]
    have hind : ProbabilityTheory.IndepFun (fun ω : ℕ → ℝ ↦ ω a) (fun ω : ℕ → ℝ ↦ ω b)
        ma1GaussianMeasure :=
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1)
        (fun _ ↦ measurable_id)).indepFun hab
    exact hind.covariance_eq_zero
      (hasLaw_eval_ma1GaussianMeasure a).hasGaussianLaw.memLp_two
      (hasLaw_eval_ma1GaussianMeasure b).hasGaussianLaw.memLp_two

/-- Pairwise covariance of `ma1Process` at indices `i` and `j`. -/
theorem covariance_ma1Process (i j : ℕ) :
    cov[ma1Process i, ma1Process j; ma1GaussianMeasure] =
      (1 / 2 : ℝ) * ((if i = j then 1 else 0) + (if i = j + 1 then 1 else 0) +
        (if i + 1 = j then 1 else 0) + (if i + 1 = j + 1 then 1 else 0)) := by
  have hm : ∀ k : ℕ, MemLp (fun ω : ℕ → ℝ ↦ ω k) 2 ma1GaussianMeasure :=
    fun k ↦ (hasLaw_eval_ma1GaussianMeasure k).hasGaussianLaw.memLp_two
  have hm_mul : ∀ k : ℕ, MemLp (fun ω : ℕ → ℝ ↦ (1 / Real.sqrt 2) * ω k) 2 ma1GaussianMeasure :=
    fun k ↦ (hm k).const_mul _
  let f : Fin 2 → (ℕ → ℝ) → ℝ := fun a ω ↦ (1 / Real.sqrt 2) * ω (if a = 0 then i else i + 1)
  let g : Fin 2 → (ℕ → ℝ) → ℝ := fun b ω ↦ (1 / Real.sqrt 2) * ω (if b = 0 then j else j + 1)
  have hf_eq : ma1Process i = fun ω ↦ ∑ a : Fin 2, f a ω := by
    ext ω; simp [ma1Process, f, Fin.sum_univ_two]
  have hg_eq : ma1Process j = fun ω ↦ ∑ b : Fin 2, g b ω := by
    ext ω; simp [ma1Process, g, Fin.sum_univ_two]
  have hfm : ∀ a : Fin 2, MemLp (f a) 2 ma1GaussianMeasure := by
    intro a; fin_cases a <;> exact hm_mul _
  have hgm : ∀ b : Fin 2, MemLp (g b) 2 ma1GaussianMeasure := by
    intro b; fin_cases b <;> exact hm_mul _
  rw [hf_eq, hg_eq, covariance_fun_sum_fun_sum hfm hgm, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [f, g, ↓reduceIte, one_ne_zero, covariance_const_mul_left, covariance_const_mul_right,
    covariance_eval_ma1GaussianMeasure]
  have hhalf : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  calc (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) * (if i = j then 1 else 0)) +
        (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) * (if i = j + 1 then 1 else 0)) +
        ((1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) * (if i + 1 = j then 1 else 0)) +
          (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) * (if i + 1 = j + 1 then 1 else 0)))
      = ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) *
          ((if i = j then 1 else 0) + (if i = j + 1 then 1 else 0) +
            (if i + 1 = j then 1 else 0) + (if i + 1 = j + 1 then 1 else 0)) := by ring
    _ = _ := by rw [hhalf]

/-- Non-i.i.d. witness: consecutive coordinates of `ma1Process` have covariance `1 / 2 ≠ 0`. -/
theorem covariance_ma1Process_zero_one :
    cov[ma1Process 0, ma1Process 1; ma1GaussianMeasure] = 1 / 2 := by
  rw [covariance_ma1Process 0 1]
  norm_num

/-- Linear correlation-sum growth `absCorrSum ≤ 3 * n` for `ma1Process` at `σ = 1`. -/
theorem absCorrSum_ma1Process_le (n : ℕ) :
    absCorrSum ma1GaussianMeasure ma1Process 1 n ≤ 3 * (n : ℝ) := by
  rw [absCorrSum_def]
  have hrow : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, |corrEntry ma1GaussianMeasure ma1Process 1 i j|) ≤ 3 := by
    intro i _
    have hpt : ∀ j ∈ Finset.range n,
        |corrEntry ma1GaussianMeasure ma1Process 1 i j| ≤
          (if j = i then (1 : ℝ) else 0) + (if j = i + 1 then 1 else 0) +
            (if j + 1 = i then 1 else 0) := fun j _ ↦ by
      rw [corrEntry_def, div_one, covariance_ma1Process i j]
      have hnonneg :
          0 ≤ (1 / 2 : ℝ) * ((if i = j then 1 else 0) + (if i = j + 1 then 1 else 0) +
            (if i + 1 = j then 1 else 0) + (if i + 1 = j + 1 then 1 else 0)) := by
        positivity
      rw [abs_of_nonneg hnonneg]
      have ha : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
        split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
      have hb : (if i = j + 1 then (1 : ℝ) else 0) = if j + 1 = i then 1 else 0 := by
        split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
      have hc : (if i + 1 = j then (1 : ℝ) else 0) = if j = i + 1 then 1 else 0 := by
        split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
      have hd : (if i + 1 = j + 1 then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
        split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
      have he1 : 0 ≤ (if j = i + 1 then (1 : ℝ) else 0) := by positivity
      have he2 : 0 ≤ (if j + 1 = i then (1 : ℝ) else 0) := by positivity
      rw [ha, hb, hc, hd]
      linarith
    calc (∑ j ∈ Finset.range n, |corrEntry ma1GaussianMeasure ma1Process 1 i j|)
        ≤ ∑ j ∈ Finset.range n,
            ((if j = i then (1 : ℝ) else 0) + (if j = i + 1 then 1 else 0) +
              (if j + 1 = i then 1 else 0)) := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range n, if j = i then (1 : ℝ) else 0) +
            (∑ j ∈ Finset.range n, if j = i + 1 then (1 : ℝ) else 0) +
            (∑ j ∈ Finset.range n, if j + 1 = i then (1 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 1 + 1 + 1 := by
          have h1 : (∑ j ∈ Finset.range n, if j = i then (1 : ℝ) else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']; split_ifs; norm_num
          have h2 : (∑ j ∈ Finset.range n, if j = i + 1 then (1 : ℝ) else 0) ≤ 1 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have h3 : (∑ j ∈ Finset.range n, if j + 1 = i then (1 : ℝ) else 0) ≤ 1 := by
            by_cases hi0 : i = 0
            · subst hi0; simp
            · have heq : (∑ j ∈ Finset.range n, if j + 1 = i then (1 : ℝ) else 0) =
                  ∑ j ∈ Finset.range n, if j = i - 1 then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun j _ ↦ by
                  split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
              rw [heq, Finset.sum_ite_eq']; split_ifs <;> norm_num
          linarith
      _ = 3 := by norm_num
  calc (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          |corrEntry ma1GaussianMeasure ma1Process 1 i j|)
      ≤ ∑ _i ∈ Finset.range n, (3 : ℝ) := Finset.sum_le_sum hrow
    _ = 3 * (n : ℝ) := by simp [mul_comm]

/-- **Joint-hypothesis non-vacuity benchmark (Theorem 5.3)**: on the non-i.i.d. stationary 1-step
moving-average Gaussian process `ma1Process`, for every `0 < ε < 1 / 2`, the empirical process
size over all centered half-line indicators decays at rate `o(n^{-1/2 + ε})`. -/
theorem tendsto_empiricalProcessSize_ma1Process_div_nat_rpow {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦
      empiricalProcessSize ma1GaussianMeasure ma1Process n
          (indicatorClass (ProbabilityTheory.gaussianReal 0 1)) /
        (n : ℝ) ^ (-(1 / 2 : ℝ) + ε)) atTop (𝓝 0) :=
  tendsto_empiricalProcessSize_indicatorClass_div_nat_rpow
    isGaussianProcess_ma1Process zero_lt_one (fun k ↦ by simpa using hasLaw_ma1Process k)
    (by norm_num : (0 : ℝ) < 3) (fun n _ ↦ absCorrSum_ma1Process_le n) hε0 hε1

/-- Direct operator-level refutation of Lemma 4.1 with the signed correlation sum
`Δ₂ = signedCorrSum P X 1 2 = 1 / 2 > 0` on a genuine bivariate centered Gaussian process
`X : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ` with unit-variance marginals and `f = H₂`, `g = 0`. -/
theorem lemma4_1_signed_corr_counterexample :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.multivariateGaussian 0 (bivarCorrMatrix (-(3 / 4 : ℝ)))
    let X : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ x (if k = 0 then (0 : Fin 2) else 1)
    let f : ℝ → ℝ := ProbabilityTheory.normHermite 2
    let g : ℝ → ℝ := 0
    ProbabilityTheory.IsGaussianProcess X P ∧
      (∀ k, ProbabilityTheory.HasLaw (X k) (ProbabilityTheory.gaussianReal 0 1) P) ∧
      MemLp f 2 (ProbabilityTheory.gaussianReal 0 1) ∧
      MemLp g 2 (ProbabilityTheory.gaussianReal 0 1) ∧
      (∫ t, f t ∂ProbabilityTheory.gaussianReal 0 1) = 0 ∧
      (∫ t, g t ∂ProbabilityTheory.gaussianReal 0 1) = 0 ∧
      signedCorrSum P X 1 2 = 1 / 2 ∧
      (Real.sqrt (signedCorrSum P X 1 2) / 2) *
          MeasureTheory.lpNorm (f - g) 2 (ProbabilityTheory.gaussianReal 0 1) <
        MeasureTheory.lpNorm
          (fun x ↦ empiricalExpectation (fun k : Fin 2 ↦ X k x) f -
            empiricalExpectation (fun k : Fin 2 ↦ X k x) g) 2 P := by
  intro P X f g
  have hρ : |-(3 / 4 : ℝ)| ≤ 1 := by norm_num
  have hS : (bivarCorrMatrix (-(3 / 4 : ℝ))).PosSemidef := posSemidef_bivarCorrMatrix hρ
  have hLaw : ∀ k, ProbabilityTheory.HasLaw (X k) (ProbabilityTheory.gaussianReal 0 1) P := by
    intro k
    have hi : bivarCorrMatrix (-(3 / 4 : ℝ)) (if k = 0 then (0 : Fin 2) else 1)
        (if k = 0 then (0 : Fin 2) else 1) = 1 := by
      simp [bivarCorrMatrix_apply]
    simpa [P, X, hi] using
      (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS
        (i := if k = 0 then (0 : Fin 2) else 1)).hasLaw
  have hX : ProbabilityTheory.IsGaussianProcess X P := by
    have hid : ProbabilityTheory.HasGaussianLaw
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P :=
      (⟨measurable_id.aemeasurable, Measure.map_id⟩ :
        ProbabilityTheory.HasLaw id P P).hasGaussianLaw
    refine ⟨fun I ↦ ?_⟩
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        EuclideanSpace.proj (if i.1 = 0 then (0 : Fin 2) else 1)
    have hmap := hid.map_fun L
    have heq : (fun ω : EuclideanSpace ℝ (Fin 2) ↦ L (id ω)) = fun ω (i : I) ↦ X i.1 ω := by
      ext ω i
      simp [L, X]
    rwa [heq] at hmap
  have hf_mem : MemLp f 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_normHermite_gaussianReal 2 ENNReal.coe_ne_top
  have hg_mem : MemLp g 2 (ProbabilityTheory.gaussianReal 0 1) := memLp_const 0
  have hf0 : (∫ t, f t ∂ProbabilityTheory.gaussianReal 0 1) = 0 := by
    have h := ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal 2 0
    simpa [f, ProbabilityTheory.normHermite_zero] using h
  have hg0 : (∫ t, g t ∂ProbabilityTheory.gaussianReal 0 1) = 0 := integral_zero ℝ ℝ
  have hcov01 : cov[X 0, X 1; P] = -(3 / 4 : ℝ) := by
    have h := ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (0 : Fin 2) (1 : Fin 2)
    simpa [P, X, bivarCorrMatrix_apply] using h
  have hcov10 : cov[X 1, X 0; P] = -(3 / 4 : ℝ) := by
    rw [covariance_comm, hcov01]
  have hΔ : signedCorrSum P X 1 2 = 1 / 2 := by
    rw [signedCorrSum_def, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h00 : corrEntry P X 1 0 0 = 1 :=
      corrEntry_self_of_hasLaw zero_lt_one (by simpa using hLaw 0)
    have h11 : corrEntry P X 1 1 1 = 1 :=
      corrEntry_self_of_hasLaw zero_lt_one (by simpa using hLaw 1)
    rw [h00, h11, corrEntry_def, div_one, hcov01, corrEntry_def, div_one, hcov10]
    norm_num
  have hnorm_f :
      MeasureTheory.lpNorm (f - g) 2 (ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hsub : f - g = f := sub_zero f
    rw [hsub]
    have hsq : MeasureTheory.lpNorm f 2 (ProbabilityTheory.gaussianReal 0 1) ^ 2 = 1 := by
      rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf_mem, hf_mem.norm_toLp_sq]
      have h1 : (∫ t, ‖f t‖ ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) =
          ∫ t, ProbabilityTheory.normHermite 2 t ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by simp [f, Real.norm_eq_abs, sq_abs])
      rw [h1]
      simpa [sq] using ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal 2 2
    nlinarith [MeasureTheory.lpNorm_nonneg (f := f) (p := 2)
      (μ := ProbabilityTheory.gaussianReal 0 1)]
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    empiricalExpectation (fun k : Fin 2 ↦ X k x) f -
      empiricalExpectation (fun k : Fin 2 ↦ X k x) g
  have hW_mem : MemLp W 2 P := by
    have hfX : MemLp (fun x ↦ empiricalExpectation (fun k : Fin 2 ↦ X k x) f) 2 P :=
      (memLp_finsetSum (Finset.univ : Finset (Fin 2))
        fun (k : Fin 2) _ ↦ (hLaw k.1).memLp_fun_comp hf_mem).const_mul _
    have hgX : MemLp (fun x ↦ empiricalExpectation (fun k : Fin 2 ↦ X k x) g) 2 P :=
      (memLp_finsetSum (Finset.univ : Finset (Fin 2))
        fun (k : Fin 2) _ ↦ (hLaw k.1).memLp_fun_comp hg_mem).const_mul _
    exact hfX.sub hgX
  have h0_sq : (∫ x : EuclideanSpace ℝ (Fin 2),
      ProbabilityTheory.normHermite 2 (x 0) ^ 2 ∂P) = 1 := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) P
        (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [P, bivarCorrMatrix_apply] using
        ProbabilityTheory.measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := 0)
    have hcont : Continuous (fun t : ℝ ↦ ProbabilityTheory.normHermite 2 t ^ 2) :=
      (ProbabilityTheory.continuous_normHermite 2).pow 2
    rw [← integral_map hmp.aemeasurable hcont.aestronglyMeasurable, hmp.map_eq]
    simpa [sq] using
      ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal 2 2
  have h1_sq : (∫ x : EuclideanSpace ℝ (Fin 2),
      ProbabilityTheory.normHermite 2 (x 1) ^ 2 ∂P) = 1 := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) P
        (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [P, bivarCorrMatrix_apply] using
        ProbabilityTheory.measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := 1)
    have hcont : Continuous (fun t : ℝ ↦ ProbabilityTheory.normHermite 2 t ^ 2) :=
      (ProbabilityTheory.continuous_normHermite 2).pow 2
    rw [← integral_map hmp.aemeasurable hcont.aestronglyMeasurable, hmp.map_eq]
    simpa [sq] using
      ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal 2 2
  have h01_val : (∫ x : EuclideanSpace ℝ (Fin 2),
      ProbabilityTheory.normHermite 2 (x 0) *
        ProbabilityTheory.normHermite 2 (x 1) ∂P) = 9 / 16 := by
    have h := integral_normHermite_bivarCorrMatrix hρ 2 2
    norm_num at h
    exact h
  have hm0 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.normHermite 2 (x 0)) 2 P := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) P
        (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [P, bivarCorrMatrix_apply] using
        ProbabilityTheory.measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := 0)
    exact (ProbabilityTheory.memLp_normHermite_gaussianReal 2
      ENNReal.coe_ne_top).comp_measurePreserving hmp
  have hm1 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ProbabilityTheory.normHermite 2 (x 1)) 2 P := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) P
        (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [P, bivarCorrMatrix_apply] using
        ProbabilityTheory.measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := 1)
    exact (ProbabilityTheory.memLp_normHermite_gaussianReal 2
      ENNReal.coe_ne_top).comp_measurePreserving hmp
  have hW_sq : MeasureTheory.lpNorm W 2 P ^ 2 = 25 / 32 := by
    rw [← toReal_eLpNorm, ← Lp.norm_toLp W hW_mem, hW_mem.norm_toLp_sq]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖W x‖ ^ 2) =
        fun x ↦ (1 / 4 : ℝ) *
          ((ProbabilityTheory.normHermite 2 (x 0) ^ 2 +
            2 * (ProbabilityTheory.normHermite 2 (x 0) *
              ProbabilityTheory.normHermite 2 (x 1))) +
            ProbabilityTheory.normHermite 2 (x 1) ^ 2) := by
      ext x
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [W, f, g]
      rw [empiricalExpectation_fin_eq_sum_range, empiricalExpectation_fin_eq_sum_range,
        Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [X, ↓reduceIte, one_ne_zero, Pi.zero_apply, mul_zero, add_zero, sub_zero,
        Nat.cast_ofNat]
      ring
    rw [hfun, integral_const_mul]
    have hint01 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.normHermite 2 (x 0) *
          ProbabilityTheory.normHermite 2 (x 1)) P :=
      hm0.integrable_mul hm1
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.normHermite 2 (x 0) ^ 2 +
          2 * (ProbabilityTheory.normHermite 2 (x 0) *
            ProbabilityTheory.normHermite 2 (x 1))) P :=
      (hm0.integrable_sq).add (hint01.const_mul 2)
    rw [integral_add hint1 hm1.integrable_sq,
      integral_add hm0.integrable_sq (hint01.const_mul 2),
      integral_const_mul, h0_sq, h1_sq, h01_val]
    norm_num
  refine ⟨hX, hLaw, hf_mem, hg_mem, hf0, hg0, hΔ, ?_⟩
  rw [hΔ, hnorm_f, mul_one]
  have hW_nn : 0 ≤ MeasureTheory.lpNorm W 2 P := MeasureTheory.lpNorm_nonneg
  have hsq_cmp : (Real.sqrt (1 / 2 : ℝ) / 2) ^ 2 < MeasureTheory.lpNorm W 2 P ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), hW_sq]
    norm_num
  nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]

/-- **Joint-hypothesis non-vacuity witness for Theorem 4.2 & Corollary 4.3**:
instantiates `measureReal_empiricalProcessSup_ge_le` and `empiricalProcessSize_le` directly on
the non-i.i.d. stationary Gaussian process `ma1Process` (`σ = 1`, `n = 2`) and the non-trivial
two-element function class `{0, centeredIndicator (gaussianReal 0 1) 0}`. -/
theorem measureReal_empiricalProcessSup_ge_le_ma1Process_witness :
    let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let g₀ : ℝ → ℝ := centeredIndicator γ 0
    let S : Finset (ℝ → ℝ) := by classical exact {0, g₀}
    let F : Set (ℝ → ℝ) := (S : Set (ℝ → ℝ))
    let π : ℕ → Finset (ℝ → ℝ) := fun k ↦ if k = 0 then {0} else S
    let q : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    ma1GaussianMeasure.real {ω | 1 ≤ empiricalProcessSup ma1GaussianMeasure ma1Process 2 F ω} ≤
      chainingC1 γ F (fun k ↦ (π k).card) q ^ 2 * chainingC2 γ F π q *
        (absCorrSum ma1GaussianMeasure ma1Process 1 2 / (1 ^ 2 * (2 : ℝ) ^ 2)) ∧
    empiricalProcessSize ma1GaussianMeasure ma1Process 2 F ≤
      2 * chainingC1 γ F (fun k ↦ (π k).card) q *
        Real.sqrt (chainingC2 γ F π q) *
        (Real.sqrt (absCorrSum ma1GaussianMeasure ma1Process 1 2) / (2 : ℝ)) := by
  classical
  intro γ g₀ S F π q
  have hLaw : ∀ k, ProbabilityTheory.HasLaw (ma1Process k)
      (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) ma1GaussianMeasure :=
    fun k ↦ by simpa using hasLaw_ma1Process k
  have hF_meas : ∀ f ∈ F, Measurable f := by
    intro f hf
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf'
    · exact measurable_const
    · rw [Finset.mem_singleton.mp hf']
      exact measurable_centeredIndicator γ 0
  have hF_memLp : ∀ f ∈ F,
      MemLp f 2 (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) := by
    intro f hf
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf'
    · exact memLp_const 0
    · rw [Finset.mem_singleton.mp hf']
      exact memLp_centeredIndicator γ 0 2
  have hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ) :=
    (Set.toFinite _).isCompact
  have hcdf_pos : 0 < ProbabilityTheory.cdf γ 0 := by
    rw [ProbabilityTheory.cdf_eq_real]
    have hpos : 0 < γ (Set.Iic 0) := by
      rw [show γ = ProbabilityTheory.gaussianReal 0 1 from rfl,
        ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Iic]
      refine (setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)).mpr ?_
      have hsub : Set.Ioc (-1 : ℝ) 0 ⊆
          Function.support (ProbabilityTheory.gaussianPDF 0 1) ∩ Set.Iic 0 := fun z hz ↦
        ⟨Function.mem_support.mpr (ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero z).ne', hz.2⟩
      exact lt_of_lt_of_le (by simp [Real.volume_Ioc]) (measure_mono hsub)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hcdf_lt1 : ProbabilityTheory.cdf γ 0 < 1 := by
    have hcompl : 0 < γ.real (Set.Iic 0)ᶜ := by
      have hpos : 0 < γ (Set.Iic 0)ᶜ := by
        rw [show γ = ProbabilityTheory.gaussianReal 0 1 from rfl,
          ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ measurableSet_Iic.compl]
        refine (setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)).mpr ?_
        have hsub : Set.Ioc (0 : ℝ) 1 ⊆
            Function.support (ProbabilityTheory.gaussianPDF 0 1) ∩ (Set.Iic 0)ᶜ := fun z hz ↦
          ⟨Function.mem_support.mpr (ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero z).ne',
            Set.notMem_Iic.mpr hz.1⟩
        exact lt_of_lt_of_le (by simp [Real.volume_Ioc]) (measure_mono hsub)
      exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have hsum : γ.real (Set.Iic 0) + γ.real (Set.Iic 0)ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right measurableSet_Iic.compl,
        Set.union_compl_self, probReal_univ]
    rw [← ProbabilityTheory.cdf_eq_real] at hsum
    linarith
  have hF_sep : ∀ f ∈ F, ∀ g ∈ F,
      f =ᵐ[ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)] g → f = g := by
    have hγ_eq : ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one) = γ := rfl
    have hdist_pos : l2Dist γ g₀ 0 ≠ 0 := by
      rw [l2Dist_centeredIndicator_zero_eq_sqrt]
      exact (Real.sqrt_pos.mpr (mul_pos hcdf_pos (sub_pos.mpr hcdf_lt1))).ne'
    intro f hf g hg hae
    rw [hγ_eq] at hae
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hg) with rfl | hg'
    · rfl
    · rw [Finset.mem_singleton.mp hg'] at hae
      exact False.elim (hdist_pos (l2Dist_eq_zero_of_ae_eq hae.symm))
    · rw [Finset.mem_singleton.mp hf'] at hae
      exact False.elim (hdist_pos (l2Dist_eq_zero_of_ae_eq hae))
    · rw [Finset.mem_singleton.mp hf', Finset.mem_singleton.mp hg']
  have hF_sep_dist : ∀ u ∈ (S : Set (ℝ → ℝ)), ∀ v ∈ (S : Set (ℝ → ℝ)),
      l2Dist (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) u v = 0 → u = v :=
    fun u hu v hv hd ↦ hF_sep u hu v hv
      (ae_eq_of_l2Dist_eq_zero (hF_memLp u hu) (hF_memLp v hv) hd)
  have hπ0 : π 0 = {0} := by simp [π]
  have hπ_mono : ∀ k, π k ⊆ π (k + 1) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [π, S]
    · simp [π, hk0]
  have hπ_sub : ∀ k, (π k : Set (ℝ → ℝ)) ⊆ F := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [π, F, S]
    · simp [π, hk0, F]
  have hπ_lim : ∀ f ∈ F, Tendsto
      (fun k ↦ l2Dist (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) f
        (closestInNet (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) (π k) f))
      atTop (𝓝 0) := by
    intro f hf
    have hev : ∀ᶠ k in atTop,
        l2Dist (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) f
          (closestInNet (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) (π k) f) =
          0 := by
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk0 : k ≠ 0 := by omega
      have hπk : π k = S := by simp [π, hk0]
      rw [hπk, closestInNet_eq_self_of_sep (Subset.rfl : (S : Set (ℝ → ℝ)) ⊆ F) hF_sep_dist
        (Finset.mem_coe.mp hf), l2Dist_self]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hq_pos : ∀ k, 0 < q k := fun k ↦ pow_pos zero_lt_two k
  have hq_mono : Monotone q := fun a b hab ↦
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab
  have hC1_sum : Summable (fun k ↦
      entropyNumber F (l2Dist (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)))
        (π k).card * q k) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    have hπk : π k = S := by simp [π, hk0]
    rw [hπk, show F = (S : Set (ℝ → ℝ)) from rfl, entropyNumber_coe_finset_self_eq_zero, zero_mul]
  have hC2_sum : Summable (fun k ↦
      (netLinkCount (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) F π k : ℝ) /
        (q k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 4)
    have hlink : netLinkCount (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) F π k ≤
        4 := by
      by_cases hk0 : k = 0
      · subst hk0
        have hmul := netLinkCount_le_mul_card
          (γ := ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) F
          (π := π) (k := 0) (by simp [π, S]) (by simp [π])
        rw [zero_add] at hmul
        have hc1 : (π 1).card ≤ 2 := by
          simp only [π, one_ne_zero, ↓reduceIte, S]
          exact (Finset.card_insert_le _ _).trans (by simp)
        have hc0 : (π 0).card = 1 := by simp [π]
        nlinarith
      · have hmul := netLinkCount_le_mul_card
          (γ := ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) F
          (π := π) (k := k) (by simp [π, S]) (by simp [π, hk0, S])
        have hc1 : (π (k + 1)).card ≤ 2 := by
          simp only [π, Nat.succ_ne_zero, ↓reduceIte, S]
          exact (Finset.card_insert_le _ _).trans (by simp)
        have hc0 : (π k).card ≤ 2 := by
          simp only [π, hk0, ↓reduceIte, S]
          exact (Finset.card_insert_le _ _).trans (by simp)
        nlinarith
    have hq_sq : (q k) ^ 2 = (4 : ℝ) ^ k := by
      dsimp only [q]
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have hlink_real :
        (netLinkCount (ProbabilityTheory.gaussianReal 0 (NNReal.mk 1 zero_le_one)) F π k : ℝ) ≤
          4 := by
      exact_mod_cast hlink
    rw [hq_sq, div_eq_mul_inv, ← inv_pow, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
    exact mul_le_mul_of_nonneg_right hlink_real (by positivity)
  exact ⟨measureReal_empiricalProcessSup_ge_le isGaussianProcess_ma1Process zero_lt_one hLaw
      zero_lt_two hF_meas hF_memLp hF_compact hF_sep hπ0 hπ_mono hπ_sub hπ_lim hq_pos hq_mono
      hC1_sum hC2_sum zero_lt_one,
    empiricalProcessSize_le isGaussianProcess_ma1Process zero_lt_one hLaw zero_lt_two
      hF_meas hF_memLp hF_compact hF_sep hπ0 hπ_mono hπ_sub hπ_lim hq_pos hq_mono
      hC1_sum hC2_sum⟩

end Papers.arxiv_2303_11635
