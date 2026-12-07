module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07466.GPMoments

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Well-Specified Brownian Consistency of Scale Parameter Estimators

This module formalizes Proposition 13 (`\label{prop:bm-almost-sure}`, `main.tex:751-759`) of
`arXiv:2307.07466v3` under standard Lean axioms: for any zero-mean Gaussian process $f$ with
covariance `scaledKernel σ₀Sq bmKernel` ($\sigma_0^2 > 0$) observed along equispaced partitions of
$[0, T]$ ($T > 0$), both the maximum-likelihood estimator $\hat{\sigma}_{\mathrm{ML}}^2$ and the
leave-one-out cross-validation estimator $\hat{\sigma}_{\mathrm{CV}}^2$ converge almost surely to
the true scale parameter $\sigma_0^2$ as $N \to \infty$.

The proof uses standardized equispaced Gaussian increments (which are mutually independent
$\mathcal{N}(0, 1)$ by zero off-diagonal covariance), a fourth-moment Borel–Cantelli strong law of
large numbers for triangular arrays of independent $\chi^2_1$ variables, and parity splitting of
the interior second-difference terms into two families of disjoint increment pairs.

## Main declarations

* `Papers.arxiv_2307_07466.ae_tendsto_sigmaSqML_equispaced_of_bm`:
  $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{ML}}^2 = \sigma_0^2$ almost surely.
* `Papers.arxiv_2307_07466.ae_tendsto_sigmaSqCV_equispaced_of_bm`:
  $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = \sigma_0^2$ almost surely.

## Source correspondence

* `main.tex`:
  * `\label{prop:bm-almost-sure}` (`main.tex:751-759`):
    `ae_tendsto_sigmaSqML_equispaced_of_bm`, `ae_tendsto_sigmaSqCV_equispaced_of_bm`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Papers.arxiv_2307_07466

/-! ### 5. Almost-sure consistency in the well-specified Brownian setting -/

section WellSpecifiedConsistency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Real-valued Markov inequality for nonnegative integrable random variables. -/
private lemma meas_ge_le_integral_div {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_nn : ∀ ω, 0 ≤ g ω) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ g ω} ≤ ENNReal.ofReal ((∫ ω, g ω ∂P) / c) := by
  have hset : {ω | c ≤ g ω} ⊆ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (g ω)} :=
    fun ω hω ↦ ENNReal.ofReal_le_ofReal hω
  refine (measure_mono hset).trans ?_
  have hm := meas_ge_le_lintegral_div (f := fun ω ↦ ENNReal.ofReal (g ω))
    (ENNReal.measurable_ofReal.comp_aemeasurable hg_int.aestronglyMeasurable.aemeasurable)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  rwa [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn),
    ← ENNReal.ofReal_div_of_pos hc] at hm

/-- Even raw moments and polynomial integrability of a standard normal random variable
`HasLaw W (gaussianReal 0 1) P`. -/
private lemma stdNormal_pow_moments {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) P) :
    (∀ k : ℕ, Integrable (fun ω ↦ W ω ^ k) P) ∧
      ∫ ω, W ω ^ 2 ∂P = 1 ∧ ∫ ω, W ω ^ 4 ∂P = 3 ∧
      ∫ ω, W ω ^ 6 ∂P = 15 ∧ ∫ ω, W ω ^ 8 ∂P = 105 := by
  have hint (k : ℕ) : Integrable (fun ω ↦ W ω ^ k) P := by
    have hg : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
      have hm := memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have h := hm.integrable_norm_rpow (by exact_mod_cast hk0) ENNReal.coe_ne_top
        refine h.mono (measurable_id.pow_const k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
        have h1 : ‖(x : ℝ) ^ k‖ = |x| ^ k := by rw [Real.norm_eq_abs, abs_pow]
        have h2 : ‖‖id x‖ ^ (((k : ℝ≥0) : ℝ≥0∞).toReal)‖ = |x| ^ k := by
          rw [id_eq, ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) k)]
        rw [h1, h2]
    have hg_map : Integrable (fun x : ℝ ↦ x ^ k) (P.map W) := hW.map_eq.symm ▸ hg
    exact (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
      hW.aemeasurable).mp hg_map
  have heven (m : ℕ) : ∫ ω, W ω ^ (2 * m) ∂P = (2 * m - 1 : ℕ)‼ := by
    have h1 : ∫ ω, W ω ^ (2 * m) ∂P = ∫ x, (x - 0) ^ (2 * m) ∂(P.map W) := by
      have hm_fn : AEStronglyMeasurable (fun x : ℝ ↦ (x - 0) ^ (2 * m)) (P.map W) :=
        ((measurable_id.sub measurable_const).pow_const (2 * m)).aestronglyMeasurable
      simpa using (integral_map hW.aemeasurable hm_fn).symm
    rw [h1, hW.map_eq, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m]
    simp
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.doubleFactorial] using heven 1
  · simpa [Nat.doubleFactorial] using heven 2
  · simpa [Nat.doubleFactorial] using heven 3
  · simpa [Nat.doubleFactorial] using heven 4

/-- Centered $\chi^2_1 - 1$ moment bounds for a finite mutually independent standard normal family:
$\mathbb{E}[(\sum_{i \in s} (W_i^2 - 1))^4] \le 72 |s|^2$. -/
private lemma fourth_moment_sum_sq_sub_one_le {ι : Type*} {W : ι → Ω → ℝ}
    (hIndep : iIndepFun W P) (hLaw : ∀ i : ι, HasLaw (W i) (gaussianReal 0 1) P)
    (s : Finset ι) :
    Integrable (fun ω ↦ (∑ i ∈ s, (W i ω ^ 2 - 1)) ^ 4) P ∧
      ∫ ω, (∑ i ∈ s, (W i ω ^ 2 - 1)) ^ 4 ∂P ≤ 72 * (s.card : ℝ) ^ 2 := by
  classical
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let sqSub1 : ℝ → ℝ := fun x ↦ x ^ 2 - 1
  have hsqSub1_meas : Measurable sqSub1 := (measurable_id.pow_const 2).sub measurable_const
  let Y : ι → Ω → ℝ := fun i ↦ sqSub1 ∘ W i
  have hY_indep : iIndepFun Y P := hIndep.comp (fun _ ↦ sqSub1) (fun _ ↦ hsqSub1_meas)
  have hY_aem (i : ι) : AEMeasurable (Y i) P :=
    hsqSub1_meas.comp_aemeasurable (hLaw i).aemeasurable
  have hY_single (i : ι) :
      (∀ k : ℕ, k ≤ 4 → Integrable (fun ω ↦ Y i ω ^ k) P) ∧
        ∫ ω, Y i ω ∂P = 0 ∧ ∫ ω, Y i ω ^ 2 ∂P = 2 ∧ ∫ ω, Y i ω ^ 4 ∂P = 60 := by
    rcases stdNormal_pow_moments (hLaw i) with ⟨hw_int, hw2, hw4, hw6, hw8⟩
    have hy1 : Integrable (Y i) P := (hw_int 2).sub (integrable_const 1)
    have hy2_eq : (fun ω ↦ Y i ω ^ 2) = fun ω ↦ W i ω ^ 4 - 2 * W i ω ^ 2 + 1 := by
      ext ω; dsimp [Y, sqSub1]; ring
    have hy3_eq : (fun ω ↦ Y i ω ^ 3) =
        fun ω ↦ W i ω ^ 6 - 3 * W i ω ^ 4 + 3 * W i ω ^ 2 - 1 := by
      ext ω; dsimp [Y, sqSub1]; ring
    have hy4_eq : (fun ω ↦ Y i ω ^ 4) =
        fun ω ↦ W i ω ^ 8 - 4 * W i ω ^ 6 + 6 * W i ω ^ 4 - 4 * W i ω ^ 2 + 1 := by
      ext ω; dsimp [Y, sqSub1]; ring
    have hy2 : Integrable (fun ω ↦ Y i ω ^ 2) P := by
      rw [hy2_eq]; exact ((hw_int 4).sub ((hw_int 2).const_mul 2)).add (integrable_const 1)
    have hy3 : Integrable (fun ω ↦ Y i ω ^ 3) P := by
      rw [hy3_eq]
      exact (((hw_int 6).sub ((hw_int 4).const_mul 3)).add ((hw_int 2).const_mul 3)).sub
        (integrable_const 1)
    have hy4 : Integrable (fun ω ↦ Y i ω ^ 4) P := by
      rw [hy4_eq]
      exact ((((hw_int 8).sub ((hw_int 6).const_mul 4)).add ((hw_int 4).const_mul 6)).sub
        ((hw_int 2).const_mul 4)).add (integrable_const 1)
    refine ⟨fun k hk ↦ ?_, ?_, ?_, ?_⟩
    · interval_cases k
      · simp
      · simpa using hy1
      · exact hy2
      · exact hy3
      · exact hy4
    · dsimp [Y, sqSub1]
      rw [integral_sub (hw_int 2) (integrable_const 1), hw2, integral_const]; simp
    · have hi42 : Integrable (fun ω ↦ W i ω ^ 4 - 2 * W i ω ^ 2) P :=
        (hw_int 4).sub ((hw_int 2).const_mul 2)
      rw [hy2_eq, integral_add hi42 (integrable_const 1),
        integral_sub (hw_int 4) ((hw_int 2).const_mul 2), integral_const_mul, hw4, hw2,
        integral_const]
      simp; ring
    · have hi86 : Integrable (fun ω ↦ W i ω ^ 8 - 4 * W i ω ^ 6) P :=
        (hw_int 8).sub ((hw_int 6).const_mul 4)
      have hi864 : Integrable (fun ω ↦ W i ω ^ 8 - 4 * W i ω ^ 6 + 6 * W i ω ^ 4) P :=
        hi86.add ((hw_int 4).const_mul 6)
      have hi8642 : Integrable
          (fun ω ↦ W i ω ^ 8 - 4 * W i ω ^ 6 + 6 * W i ω ^ 4 - 4 * W i ω ^ 2) P :=
        hi864.sub ((hw_int 2).const_mul 4)
      rw [hy4_eq, integral_add hi8642 (integrable_const 1),
        integral_sub hi864 ((hw_int 2).const_mul 4),
        integral_add hi86 ((hw_int 4).const_mul 6),
        integral_sub (hw_int 8) ((hw_int 6).const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul, hw8, hw6, hw4, hw2,
        integral_const]
      simp; ring
  have hind : ∀ t : Finset ι,
      Integrable (fun ω ↦ ∑ i ∈ t, Y i ω) P ∧
      Integrable (fun ω ↦ (∑ i ∈ t, Y i ω) ^ 2) P ∧
      Integrable (fun ω ↦ (∑ i ∈ t, Y i ω) ^ 3) P ∧
      Integrable (fun ω ↦ (∑ i ∈ t, Y i ω) ^ 4) P ∧
      ∫ ω, (∑ i ∈ t, Y i ω) ∂P = 0 ∧
      ∫ ω, (∑ i ∈ t, Y i ω) ^ 2 ∂P = 2 * (t.card : ℝ) ∧
      ∫ ω, (∑ i ∈ t, Y i ω) ^ 4 ∂P ≤ 72 * (t.card : ℝ) ^ 2 := by
    intro t
    refine Finset.induction_on t ?_ fun a t ha ih ↦ ?_
    · simp
    · rcases ih with ⟨hS1, hS2, hS3, hS4, hE1, hE2, hE4⟩
      rcases hY_single a with ⟨hA_int, hEA1, hEA2, hEA4⟩
      let S : Ω → ℝ := ∑ i ∈ t, Y i
      have hS_app (ω : Ω) : S ω = ∑ i ∈ t, Y i ω := Finset.sum_apply ω t Y
      have hSA_indep : IndepFun S (Y a) P :=
        hY_indep.indepFun_finsetSum_of_notMem₀ hY_aem ha
      have hcross (q p : ℕ) (hq : q ≤ 3) (hp : p ≤ 3)
          (hSq : Integrable (fun ω ↦ S ω ^ q) P) (hAp : Integrable (fun ω ↦ Y a ω ^ p) P) :
          Integrable (fun ω ↦ S ω ^ q * Y a ω ^ p) P ∧
            ∫ ω, S ω ^ q * Y a ω ^ p ∂P =
              (∫ ω, S ω ^ q ∂P) * (∫ ω, Y a ω ^ p ∂P) := by
        have hind_pq : IndepFun ((fun x : ℝ ↦ x ^ q) ∘ S) ((fun x : ℝ ↦ x ^ p) ∘ Y a) P :=
          hSA_indep.comp (measurable_id.pow_const q) (measurable_id.pow_const p)
        exact ⟨hind_pq.integrable_mul hSq hAp,
          hind_pq.integral_fun_mul_eq_mul_integral hSq.aestronglyMeasurable
            hAp.aestronglyMeasurable⟩
      have hS1' : Integrable (fun ω ↦ S ω ^ 1) P := by simpa [hS_app] using hS1
      have hS2' : Integrable (fun ω ↦ S ω ^ 2) P := by simpa [hS_app] using hS2
      have hS3' : Integrable (fun ω ↦ S ω ^ 3) P := by simpa [hS_app] using hS3
      have hS4' : Integrable (fun ω ↦ S ω ^ 4) P := by simpa [hS_app] using hS4
      have hc11 := hcross 1 1 (by omega) (by omega) hS1' (hA_int 1 (by omega))
      have hc21 := hcross 2 1 (by omega) (by omega) hS2' (hA_int 1 (by omega))
      have hc12 := hcross 1 2 (by omega) (by omega) hS1' (hA_int 2 (by omega))
      have hc31 := hcross 3 1 (by omega) (by omega) hS3' (hA_int 1 (by omega))
      have hc22 := hcross 2 2 (by omega) (by omega) hS2' (hA_int 2 (by omega))
      have hc13 := hcross 1 3 (by omega) (by omega) hS1' (hA_int 3 (by omega))
      simp_rw [Finset.sum_insert ha, ← hS_app]
      have hexp2 : (fun ω ↦ (Y a ω + S ω) ^ 2) =
          fun ω ↦ Y a ω ^ 2 + 2 * (S ω ^ 1 * Y a ω ^ 1) + S ω ^ 2 := by ext ω; ring
      have hexp3 : (fun ω ↦ (Y a ω + S ω) ^ 3) =
          fun ω ↦ Y a ω ^ 3 + 3 * (S ω ^ 1 * Y a ω ^ 2) +
            3 * (S ω ^ 2 * Y a ω ^ 1) + S ω ^ 3 := by ext ω; ring
      have hexp4 : (fun ω ↦ (Y a ω + S ω) ^ 4) =
          fun ω ↦ Y a ω ^ 4 + 4 * (S ω ^ 1 * Y a ω ^ 3) +
            6 * (S ω ^ 2 * Y a ω ^ 2) + 4 * (S ω ^ 3 * Y a ω ^ 1) + S ω ^ 4 := by ext ω; ring
      have hYa_int : Integrable (Y a) P := by simpa using hA_int 1 (by omega)
      have hS_int : Integrable S P := by
        rw [show S = fun ω ↦ ∑ i ∈ t, Y i ω from funext hS_app]; exact hS1
      have hp2_1 : Integrable (fun ω ↦ Y a ω ^ 2 + 2 * (S ω ^ 1 * Y a ω ^ 1)) P :=
        (hA_int 2 (by omega)).add (hc11.1.const_mul 2)
      have hp4_1 : Integrable (fun ω ↦ Y a ω ^ 4 + 4 * (S ω ^ 1 * Y a ω ^ 3)) P :=
        (hA_int 4 (by omega)).add (hc13.1.const_mul 4)
      have hp4_2 : Integrable
          (fun ω ↦ Y a ω ^ 4 + 4 * (S ω ^ 1 * Y a ω ^ 3) + 6 * (S ω ^ 2 * Y a ω ^ 2)) P :=
        hp4_1.add (hc22.1.const_mul 6)
      have hp4_3 : Integrable
          (fun ω ↦ Y a ω ^ 4 + 4 * (S ω ^ 1 * Y a ω ^ 3) + 6 * (S ω ^ 2 * Y a ω ^ 2) +
            4 * (S ω ^ 3 * Y a ω ^ 1)) P :=
        hp4_2.add (hc31.1.const_mul 4)
      have hint1 : Integrable (fun ω ↦ Y a ω + S ω) P := hYa_int.add hS_int
      have hint2 : Integrable (fun ω ↦ (Y a ω + S ω) ^ 2) P := by
        rw [hexp2]; exact hp2_1.add hS2'
      have hint3 : Integrable (fun ω ↦ (Y a ω + S ω) ^ 3) P := by
        rw [hexp3]
        exact (((hA_int 3 (by omega)).add (hc12.1.const_mul 3)).add (hc21.1.const_mul 3)).add hS3'
      have hint4 : Integrable (fun ω ↦ (Y a ω + S ω) ^ 4) P := by
        rw [hexp4]; exact hp4_3.add hS4'
      refine ⟨hint1, hint2, hint3, hint4, ?_, ?_, ?_⟩
      · rw [integral_add hYa_int hS_int,
          hEA1, show ∫ ω, S ω ∂P = 0 by simpa [hS_app] using hE1, add_zero]
      · rw [hexp2, integral_add hp2_1 hS2',
          integral_add (hA_int 2 (by omega)) (hc11.1.const_mul 2), integral_const_mul,
          hc11.2, hEA2, show ∫ ω, Y a ω ^ 1 ∂P = 0 by simpa using hEA1,
          show ∫ ω, S ω ^ 2 ∂P = 2 * (t.card : ℝ) by simpa [hS_app] using hE2,
          Finset.card_insert_of_notMem ha]
        push_cast; ring
      · rw [hexp4, integral_add hp4_3 hS4',
          integral_add hp4_2 (hc31.1.const_mul 4),
          integral_add hp4_1 (hc22.1.const_mul 6),
          integral_add (hA_int 4 (by omega)) (hc13.1.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul,
          hc13.2, hc22.2, hc31.2, hEA4, hEA2,
          show ∫ ω, Y a ω ^ 1 ∂P = 0 by simpa using hEA1,
          show ∫ ω, S ω ^ 1 ∂P = 0 by simpa [hS_app] using hE1,
          show ∫ ω, S ω ^ 2 ∂P = 2 * (t.card : ℝ) by simpa [hS_app] using hE2,
          Finset.card_insert_of_notMem ha]
        have hS4_le : ∫ ω, S ω ^ 4 ∂P ≤ 72 * (t.card : ℝ) ^ 2 := by simpa [hS_app] using hE4
        have hk_nn : 0 ≤ (t.card : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith
  rcases hind s with ⟨_, _, _, h4, _, _, hle4⟩
  exact ⟨h4, hle4⟩

/-- Strong law of large numbers for triangular arrays of mutually independent standard normal
squares via fourth-moment Markov bounds and the first Borel–Cantelli lemma. -/
private lemma ae_tendsto_sum_sq_div_of_stdNormal_array
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (W : (N : ℕ) → ι N → Ω → ℝ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hcard : ∀ N ≥ N₀, Fintype.card (ι N) ≤ N)
    (hIndep : ∀ N ≥ N₀, iIndepFun (W N) P)
    (hLaw : ∀ N ≥ N₀, ∀ i : ι N, HasLaw (W N i) (gaussianReal 0 1) P)
    {c : ℝ} (hlim : Tendsto (fun N : ℕ ↦ (Fintype.card (ι N) : ℝ) / (N : ℝ)) atTop (𝓝 c)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ i : ι N, W N i ω ^ 2) / (N : ℝ)) atTop (𝓝 c) := by
  have _ : IsProbabilityMeasure P := (hIndep N₀ le_rfl).isProbabilityMeasure
  have hdev_zero : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ (∑ i : ι N, W N i ω ^ 2) / (N : ℝ) -
        (Fintype.card (ι N) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hrat (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
        |(∑ i : ι N, W N i ω ^ 2) / (N : ℝ) - (Fintype.card (ι N) : ℝ) / (N : ℝ)| <
          1 / ((k : ℝ) + 1) := by
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let bad (N : ℕ) : Set Ω :=
        {ω | ε ≤ |(∑ i : ι N, W N i ω ^ 2) / (N : ℝ) - (Fintype.card (ι N) : ℝ) / (N : ℝ)|}
      have hmeas_le (N : ℕ) (hN : N₀ ≤ N) :
          P (bad N) ≤ ENNReal.ofReal ((72 / ε ^ 4) * (1 / (N : ℝ) ^ 2)) := by
        have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (hN₀.trans hN)
        rcases fourth_moment_sum_sq_sub_one_le (hIndep N hN) (hLaw N hN) Finset.univ with
          ⟨hint4, hle4⟩
        have hsub : bad N ⊆ {ω | (ε * (N : ℝ)) ^ 4 ≤
            (∑ i : ι N, (W N i ω ^ 2 - 1)) ^ 4} := by
          intro ω hω
          change ε ≤ |(∑ i : ι N, W N i ω ^ 2) / (N : ℝ) -
            (Fintype.card (ι N) : ℝ) / (N : ℝ)| at hω
          have hsum_eq : (∑ i : ι N, W N i ω ^ 2) / (N : ℝ) -
              (Fintype.card (ι N) : ℝ) / (N : ℝ) =
              (∑ i : ι N, (W N i ω ^ 2 - 1)) / (N : ℝ) := by
            rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_one]
          rw [hsum_eq, abs_div, abs_of_pos hNR, le_div_iff₀ hNR] at hω
          have hp4 := pow_le_pow_left₀ (by positivity) hω 4
          have habs4 (z : ℝ) : |z| ^ 4 = z ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
          rwa [habs4] at hp4
        refine (measure_mono hsub).trans ?_
        refine (meas_ge_le_integral_div hint4 (fun ω ↦ by positivity) (by positivity)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        have hcard_le : (Fintype.card (ι N) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hcard N hN)
        have hcard_sq : (Fintype.card (ι N) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
        rw [Finset.card_univ] at hle4
        calc (∫ ω, (∑ i : ι N, (W N i ω ^ 2 - 1)) ^ 4 ∂P) / (ε * (N : ℝ)) ^ 4
            ≤ (72 * (N : ℝ) ^ 2) / (ε * (N : ℝ)) ^ 4 :=
              div_le_div_of_nonneg_right (hle4.trans (by linarith)) (by positivity)
          _ = (72 / ε ^ 4) * (1 / (N : ℝ) ^ 2) := by
              field_simp [hε.ne', hNR.ne']
      have htsum : (∑' N : ℕ, P (bad N)) ≠ ∞ := by
        let g1 (N : ℕ) : ℝ≥0∞ := if N < N₀ then 1 else 0
        let g2 (N : ℕ) : ℝ := (72 / ε ^ 4) * (1 / (N : ℝ) ^ 2)
        have hdom (N : ℕ) : P (bad N) ≤ g1 N + ENNReal.ofReal (g2 N) := by
          by_cases hlt : N < N₀
          · simp only [g1, hlt, ↓reduceIte]
            exact (prob_le_one (μ := P)).trans (le_self_add)
          · simp only [g1, hlt, ↓reduceIte, zero_add]
            exact hmeas_le N (not_lt.mp hlt)
        have hg1_fin : (∑' N : ℕ, g1 N) < ∞ := by
          rw [tsum_eq_sum (s := Finset.range N₀) fun N hN ↦ by
            rw [Finset.mem_range] at hN; simp [g1, hN]]
          exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by dsimp [g1]; split_ifs <;> simp
        have hg2_sum : Summable g2 :=
          (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (72 / ε ^ 4)
        have hg2_fin : (∑' N : ℕ, ENNReal.ofReal (g2 N)) < ∞ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by dsimp [g2]; positivity) hg2_sum]
          exact ENNReal.ofReal_lt_top
        refine ne_of_lt ((tsum_le_tsum hdom).trans_lt ?_)
        rw [tsum_add]
        exact ENNReal.add_lt_top.mpr ⟨hg1_fin, hg2_fin⟩
      filter_upwards [ae_eventually_notMem htsum] with ω hω
      filter_upwards [hω] with N hN
      exact not_le.mp hN
    filter_upwards [ae_all_iff.mpr hrat] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hk1]
      have h1 : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk
      linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω k)
    exact ⟨M, fun N hN ↦ by rw [Real.dist_eq, sub_zero]; exact (hM N hN).trans hk_lt⟩
  filter_upwards [hdev_zero] with ω hω
  simpa using hω.add hlim

/-- Standardized increments of a zero-mean scaled Brownian motion along `equispacedPts T N` are
jointly Gaussian, mutually independent, and distributed as `gaussianReal 0 1`. -/
private lemma bm_standardized_increments_indep {T σ₀Sq : ℝ} (hT : 0 < T) (hσ : 0 < σ₀Sq)
    {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ} (hf : IsMeanCovGaussianProcess f 0 K P)
    (hK : ∀ x ≥ 0, ∀ x' ≥ 0, K x x' = scaledKernel σ₀Sq bmKernel x x')
    {N : ℕ} (hN : 1 ≤ N) :
    let h := T / (N : ℝ)
    let Z : Fin N → Ω → ℝ := fun n ω ↦
      (f (equispacedPts T N n.succ) ω - f (equispacedPts T N n.castSucc) ω) / √(σ₀Sq * h)
    HasGaussianLaw (fun ω n ↦ Z n ω) P ∧ iIndepFun Z P ∧
      (∀ n : Fin N, HasLaw (Z n) (gaussianReal 0 1) P) ∧
      (∀ i j : Fin N, cov[Z i, Z j; P] = if i = j then 1 else 0) := by
  have _ : IsProbabilityMeasure P := hf.isGaussianProcess.isProbabilityMeasure
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let h := T / (N : ℝ)
  have hh : 0 < h := div_pos hT hNR
  have hσh : 0 < σ₀Sq * h := mul_pos hσ hh
  have hsq_pos : 0 < √(σ₀Sq * h) := Real.sqrt_pos.mpr hσh
  let Z : Fin N → Ω → ℝ := fun n ω ↦
    (f (equispacedPts T N n.succ) ω - f (equispacedPts T N n.castSucc) ω) / √(σ₀Sq * h)
  have hZ_gauss : HasGaussianLaw (fun ω n ↦ Z n ω) P := by
    let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
      (√(σ₀Sq * h))⁻¹ • ContinuousLinearMap.id ℝ (Fin N → ℝ)
    have heq : (fun ω n ↦ Z n ω) =
        L ∘ (fun ω (n : Fin N) ↦
          f (equispacedPts T N n.succ) ω - f (equispacedPts T N n.castSucc) ω) := by
      ext ω n; simp [Z, L, div_eq_inv_mul]
    rw [heq]
    exact (hf.isGaussianProcess.hasGaussianLaw_increments (t := equispacedPts T N)).map L
  have hcov (i j : Fin N) : cov[Z i, Z j; P] = if i = j then 1 else 0 := by
    have hm (t : ℝ) : MemLp (f t) 2 P := (hf.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have hPN := isIntervalPartition_equispacedPts hT hN
    have hnn (k : Fin (N + 1)) : 0 ≤ equispacedPts T N k :=
      (mem_Icc_of_isIntervalPartition hPN k).1
    dsimp [Z]
    rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
      hf.covariance_eq, hf.covariance_eq, hf.covariance_eq, hf.covariance_eq,
      hK _ (hnn _) _ (hnn _), hK _ (hnn _) _ (hnn _),
      hK _ (hnn _) _ (hnn _), hK _ (hnn _) _ (hnn _)]
    simp only [scaledKernel_apply, bmKernel_apply]
    by_cases hij : i = j
    · subst hij
      have hle : equispacedPts T N i.castSucc ≤ equispacedPts T N i.succ :=
        (hPN.1 Fin.castSucc_lt_succ).le
      have hstep : equispacedPts T N i.succ - equispacedPts T N i.castSucc = h := by
        simpa [stepSize_apply, h] using stepSize_equispacedPts T hN i
      rw [ite_eq_left rfl, min_self, min_self, min_eq_right hle, min_eq_left hle,
        show σ₀Sq * equispacedPts T N i.succ - σ₀Sq * equispacedPts T N i.castSucc -
          σ₀Sq * equispacedPts T N i.castSucc + σ₀Sq * equispacedPts T N i.castSucc =
          σ₀Sq * (equispacedPts T N i.succ - equispacedPts T N i.castSucc) by ring,
        hstep, div_div, ← sq, Real.sq_sqrt hσh.le, div_self hσh.ne']
    · rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : equispacedPts T N i.castSucc ≤ equispacedPts T N i.succ :=
          (hPN.1 Fin.castSucc_lt_succ).le
        have h2 : equispacedPts T N i.succ ≤ equispacedPts T N j.castSucc :=
          hPN.1.monotone (Fin.mk_le_mk.mpr (by exact Nat.succ_le_of_lt hlt))
        have h3 : equispacedPts T N j.castSucc ≤ equispacedPts T N j.succ :=
          (hPN.1 Fin.castSucc_lt_succ).le
        rw [min_eq_left (h2.trans h3), min_eq_left h2,
          min_eq_left ((h1.trans h2).trans h3), min_eq_left (h1.trans h2)]
        ring
      · have h1 : equispacedPts T N j.castSucc ≤ equispacedPts T N j.succ :=
          (hPN.1 Fin.castSucc_lt_succ).le
        have h2 : equispacedPts T N j.succ ≤ equispacedPts T N i.castSucc :=
          hPN.1.monotone (Fin.mk_le_mk.mpr (by exact Nat.succ_le_of_lt hgt))
        have h3 : equispacedPts T N i.castSucc ≤ equispacedPts T N i.succ :=
          (hPN.1 Fin.castSucc_lt_succ).le
        rw [min_eq_right (h2.trans h3), min_eq_right ((h1.trans h2).trans h3),
          min_eq_right h2, min_eq_right (h1.trans h2)]
        ring
  have hIndep : iIndepFun Z P :=
    hZ_gauss.iIndepFun_of_covariance_eq_zero fun i j hij ↦ by rw [hcov i j, ite_eq_right hij]
  have hLaw (n : Fin N) : HasLaw (Z n) (gaussianReal 0 1) P := by
    have hg : HasGaussianLaw (Z n) P := hZ_gauss.eval n
    refine ⟨hg.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal]
    have hmean : ∫ ω, Z n ω ∂P = 0 := by
      dsimp [Z]
      rw [integral_div, integral_sub
        ((hf.isGaussianProcess.hasGaussianLaw_eval _).integrable)
        ((hf.isGaussianProcess.hasGaussianLaw_eval _).integrable),
        hf.integral_eq, hf.integral_eq]
      simp
    have hvar : Var[Z n; P] = 1 := by
      rw [← covariance_self hg.aemeasurable, hcov n n, ite_eq_left rfl]
    rw [hmean, hvar, Real.toNNReal_one]
  exact ⟨hZ_gauss, hIndep, hLaw, hcov⟩

/-- Normalized difference $(Z_{b(k)} - Z_{a(k)}) / \sqrt{2}$ along disjoint index pairs forms a
mutually independent family of standard normal random variables. -/
private lemma disjoint_pair_diff_stdNormal {N M : ℕ} {Z : Fin N → Ω → ℝ}
    (hZ_gauss : HasGaussianLaw (fun ω n ↦ Z n ω) P)
    (hZ_mean : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (hZ_cov : ∀ i j : Fin N, cov[Z i, Z j; P] = if i = j then 1 else 0)
    (a b : Fin M → Fin N) (hab_ne : ∀ k, a k ≠ b k)
    (hdisj : ∀ j k : Fin M, j ≠ k → a j ≠ a k ∧ a j ≠ b k ∧ b j ≠ a k ∧ b j ≠ b k) :
    let W : Fin M → Ω → ℝ := fun k ω ↦ (Z (b k) ω - Z (a k) ω) / √2
    iIndepFun W P ∧ ∀ k : Fin M, HasLaw (W k) (gaussianReal 0 1) P := by
  have _ : IsProbabilityMeasure P := hZ_gauss.isProbabilityMeasure
  let L : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin M ↦
      (√2)⁻¹ • ((ContinuousLinearMap.proj (b k) : (Fin N → ℝ) →L[ℝ] ℝ) -
        (ContinuousLinearMap.proj (a k) : (Fin N → ℝ) →L[ℝ] ℝ))
  let W : Fin M → Ω → ℝ := fun k ω ↦ (Z (b k) ω - Z (a k) ω) / √2
  have hW_gauss : HasGaussianLaw (fun ω k ↦ W k ω) P := by
    have heq : (fun ω k ↦ W k ω) = L ∘ (fun ω n ↦ Z n ω) := by
      ext ω k; simp [W, L, div_eq_inv_mul]
    rw [heq]; exact hZ_gauss.map L
  have hW_cov (j k : Fin M) : cov[W j, W k; P] = if j = k then 1 else 0 := by
    have hm (n : Fin N) : MemLp (Z n) 2 P := (hZ_gauss.eval n).memLp_two
    dsimp [W]
    rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
      hZ_cov, hZ_cov, hZ_cov, hZ_cov]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hab_ne j, (hab_ne j).symm]
      rw [div_div, ← sq, Real.sq_sqrt zero_le_two]
      norm_num
    · rcases hdisj j k hjk with ⟨h1, h2, h3, h4⟩
      simp [hjk, h1, h2, h3, h4]
  refine ⟨hW_gauss.iIndepFun_of_covariance_eq_zero fun j k hjk ↦ by
      rw [hW_cov j k, ite_eq_right hjk],
    fun k ↦ ?_⟩
  have hg : HasGaussianLaw (W k) P := hW_gauss.eval k
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal]
  have hmean : ∫ ω, W k ω ∂P = 0 := by
    dsimp [W]
    rw [integral_div, integral_sub (hZ_gauss.eval _).integrable (hZ_gauss.eval _).integrable,
      hZ_mean, hZ_mean]
    simp
  have hvar : Var[W k; P] = 1 := by
    rw [← covariance_self hg.aemeasurable, hW_cov k k, ite_eq_left rfl]
  rw [hmean, hvar, Real.toNNReal_one]

/-- On $[0, \infty) \times [0, \infty)$, `scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2))` agrees
identically with `scaledKernel σ₀Sq bmKernel`. -/
lemma scaledKernel_gpPrior_half_eq_bmKernel {σ₀Sq x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2)) x x' = scaledKernel σ₀Sq bmKernel x x' := by
  simp only [scaledKernel_apply, gpPriorKernel_zero hx hx', bmKernel_apply, fbmKernel_def,
    abs_of_nonneg hx, abs_of_nonneg hx', show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  congr 1
  rcases le_total x x' with hle | hge
  · rw [min_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring

/-- Almost-sure consistency of the maximum-likelihood scale estimator on equispaced partitions for
any zero-mean Gaussian process whose covariance kernel agrees with $\sigma_0^2 k_{\mathrm{BM}}$ on
$[0, \infty) \times [0, \infty)$. -/
theorem ae_tendsto_sigmaSqML_equispaced_of_bm_kernel {T σ₀Sq : ℝ} (hT : 0 < T) (hσ : 0 < σ₀Sq)
    {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ} (hf : IsMeanCovGaussianProcess f 0 K P)
    (hK : ∀ x ≥ 0, ∀ x' ≥ 0, K x x' = scaledKernel σ₀Sq bmKernel x x') :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ sigmaSqML (obsPts (equispacedPts T N)) (f · ω)) atTop (𝓝 σ₀Sq) := by
  have hf0 := eval_zero_ae_eq_zero_of_isMeanCovGP hf
    (by rw [hK 0 le_rfl 0 le_rfl]; simp [scaledKernel_apply, bmKernel_apply])
  let W (N : ℕ) (n : Fin N) (ω : Ω) : ℝ :=
    if hN : 1 ≤ N then
      (f (equispacedPts T N n.succ) ω - f (equispacedPts T N n.castSucc) ω) /
        √(σ₀Sq * (T / (N : ℝ)))
    else 0
  have hbm (N : ℕ) (hN : 1 ≤ N) := bm_standardized_increments_indep hT hσ hf hK hN
  have hW_eq (N : ℕ) (hN : 1 ≤ N) :
      W N = fun n ω ↦ (f (equispacedPts T N n.succ) ω - f (equispacedPts T N n.castSucc) ω) /
        √(σ₀Sq * (T / (N : ℝ))) := by
    ext n ω; simp [W, hN]
  have hlim_card : Tendsto (fun N : ℕ ↦ (Fintype.card (Fin N) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Fintype.card_fin, div_self (Nat.cast_pos.mpr hN).ne']
  have hslln := ae_tendsto_sum_sq_div_of_stdNormal_array (ι := Fin) W le_rfl
    (fun N _ ↦ by simp)
    (fun N hN ↦ by rw [hW_eq N hN]; exact (hbm N hN).2.1)
    (fun N hN n ↦ by rw [hW_eq N hN]; exact (hbm N hN).2.2.1 n)
    hlim_card
  filter_upwards [hf0, hslln] with ω hω0 hω_lim
  have hmul : Tendsto (fun N : ℕ ↦ σ₀Sq * ((∑ n : Fin N, W N n ω ^ 2) / (N : ℝ)))
      atTop (𝓝 σ₀Sq) := by
    simpa using hω_lim.const_mul σ₀Sq
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hPN := isIntervalPartition_equispacedPts hT hN
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσh : 0 < σ₀Sq * (T / (N : ℝ)) := mul_pos hσ (div_pos hT hNR)
  rw [sigmaSqML_eq_explicit (obsPts_pos hPN) (strictMono_obsPts hPN) hω0]
  have hsum : (∑ n : Fin N,
      (f (extPt (obsPts (equispacedPts T N)) n.succ) ω -
        f (extPt (obsPts (equispacedPts T N)) n.castSucc) ω) ^ 2 /
        extStep (obsPts (equispacedPts T N)) n) =
      σ₀Sq * ∑ n : Fin N, W N n ω ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [extPt_obsPts hPN.2.1, extStep_obsPts hPN.2.1, stepSize_equispacedPts T hN]
    simp only [W, hN, ↓reduceDIte, div_pow, Real.sq_sqrt hσh.le]
    field_simp [hσ.ne', hT.ne', hNR.ne']
  rw [hsum, mul_div_assoc]

/-- Almost-sure consistency of the maximum-likelihood scale estimator on equispaced partitions in
the well-specified Brownian setting $f \sim \mathcal{GP}(0, \sigma_0^2 k_{0, 1/2})$
($\sigma_0^2 > 0$):
$\lim_{N \to \infty} \hat{\sigma}_{\mathrm{ML}}^2 = \sigma_0^2$ almost surely. -/
theorem ae_tendsto_sigmaSqML_equispaced_of_bm {T σ₀Sq : ℝ} (hT : 0 < T) (hσ : 0 < σ₀Sq)
    {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2))) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ sigmaSqML (obsPts (equispacedPts T N)) (f · ω)) atTop (𝓝 σ₀Sq) :=
  ae_tendsto_sigmaSqML_equispaced_of_bm_kernel hT hσ hf
    fun _ hx _ hx' ↦ scaledKernel_gpPrior_half_eq_bmKernel hx hx'

/-- Almost-sure consistency of the leave-one-out cross-validation scale estimator on equispaced
partitions for any zero-mean Gaussian process whose covariance kernel agrees with
$\sigma_0^2 k_{\mathrm{BM}}$ on $[0, \infty) \times [0, \infty)$. -/
theorem ae_tendsto_sigmaSqCV_equispaced_of_bm_kernel {T σ₀Sq : ℝ} (hT : 0 < T) (hσ : 0 < σ₀Sq)
    {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ} (hf : IsMeanCovGaussianProcess f 0 K P)
    (hK : ∀ x ≥ 0, ∀ x' ≥ 0, K x x' = scaledKernel σ₀Sq bmKernel x x') :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ sigmaSqCV (obsPts (equispacedPts T N)) (f · ω)) atTop (𝓝 σ₀Sq) := by
  have hf0 := eval_zero_ae_eq_zero_of_isMeanCovGP hf
    (by rw [hK 0 le_rfl 0 le_rfl]; simp [scaledKernel_apply, bmKernel_apply])
  let Z (N : ℕ) (n : Fin N) (ω : Ω) : ℝ :=
    (f (equispacedPts T N n.succ) ω - f (equispacedPts T N n.castSucc) ω) /
      √(σ₀Sq * (T / (N : ℝ)))
  have hbm (N : ℕ) (hN : 1 ≤ N) := bm_standardized_increments_indep hT hσ hf hK hN
  have hZ_mean (N : ℕ) (hN : 1 ≤ N) (n : Fin N) : ∫ ω, Z N n ω ∂P = 0 := by
    have hlaw := (hbm N hN).2.2.1 n
    have h1 : ∫ ω, Z N n ω ∂P = ∫ x, x ∂(P.map (Z N n)) :=
      (integral_map hlaw.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [h1, hlaw.map_eq, integral_id_gaussianReal]
  -- 1. Left boundary normalized variable (`ι N = Fin 1`, `card / N → 0`)
  let W_left (N : ℕ) (_ : Fin 1) (ω : Ω) : ℝ :=
    if hN : 4 ≤ N then (Z N ⟨0, by omega⟩ ω - Z N ⟨1, by omega⟩ ω) / √2 else 0
  have hleft_law (N : ℕ) (hN : 4 ≤ N) :
      iIndepFun (W_left N) P ∧ ∀ u : Fin 1, HasLaw (W_left N u) (gaussianReal 0 1) P := by
    have hd := disjoint_pair_diff_stdNormal (M := 1) (hbm N (by omega)).1
      (hZ_mean N (by omega)) (hbm N (by omega)).2.2.2
      (fun _ ↦ ⟨1, by omega⟩) (fun _ ↦ ⟨0, by omega⟩)
      (fun _ h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)
      (fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk)
    have heq : W_left N = fun _ ω ↦
        (Z N ⟨0, by omega⟩ ω - Z N ⟨1, by omega⟩ ω) / √2 := by ext u ω; simp [W_left, hN]
    rwa [heq]
  have hlim_one : Tendsto (fun N : ℕ ↦ (Fintype.card (Fin 1) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hae_left := ae_tendsto_sum_sq_div_of_stdNormal_array W_left (N₀ := 4) (by omega)
    (fun N hN ↦ by simp; omega)
    (fun N hN ↦ (hleft_law N hN).1) (fun N hN ↦ (hleft_law N hN).2) hlim_one
  -- 2. Right boundary normalized variable (`ι N = Fin 1`, `card / N → 0`)
  let W_right (N : ℕ) (_ : Fin 1) (ω : Ω) : ℝ :=
    if hN : 4 ≤ N then Z N ⟨N - 1, by omega⟩ ω else 0
  have hright_law (N : ℕ) (hN : 4 ≤ N) :
      iIndepFun (W_right N) P ∧ ∀ u : Fin 1, HasLaw (W_right N u) (gaussianReal 0 1) P := by
    let p1 : (Fin N → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj (R := ℝ) ⟨N - 1, by omega⟩
    have heq_fn : (fun ω (u : Fin 1) ↦ W_right N u ω) = p1 ∘ (fun ω n ↦ Z N n ω) := by
      ext ω u; simp [W_right, hN, p1]
    have hg : HasGaussianLaw (fun ω (u : Fin 1) ↦ W_right N u ω) P := by
      rw [heq_fn]; exact (hbm N (by omega)).1.map p1
    refine ⟨hg.iIndepFun_of_covariance_eq_zero fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun u ↦ ?_⟩
    have heq_u : W_right N u = Z N ⟨N - 1, by omega⟩ := by ext ω; simp [W_right, hN]
    rw [heq_u]
    exact (hbm N (by omega)).2.2.1 _
  have hae_right := ae_tendsto_sum_sq_div_of_stdNormal_array W_right (N₀ := 4) (by omega)
    (fun N hN ↦ by simp; omega)
    (fun N hN ↦ (hright_law N hN).1) (fun N hN ↦ (hright_law N hN).2) hlim_one
  -- 3. Even-indexed interior pairs `n.1 = 2 * k + 1` (`k : Fin ((N - 1) / 2)`, `card / N → 1 / 2`)
  let W_odd (N : ℕ) (k : Fin ((N - 1) / 2)) (ω : Ω) : ℝ :=
    if hN : 4 ≤ N then
      (Z N ⟨2 * k.1 + 2, by omega⟩ ω - Z N ⟨2 * k.1 + 1, by omega⟩ ω) / √2
    else 0
  have hodd_law (N : ℕ) (hN : 4 ≤ N) :
      iIndepFun (W_odd N) P ∧
        ∀ k : Fin ((N - 1) / 2), HasLaw (W_odd N k) (gaussianReal 0 1) P := by
    have hd := disjoint_pair_diff_stdNormal (M := (N - 1) / 2) (hbm N (by omega)).1
      (hZ_mean N (by omega)) (hbm N (by omega)).2.2.2
      (fun k ↦ ⟨2 * k.1 + 1, by omega⟩) (fun k ↦ ⟨2 * k.1 + 2, by omega⟩)
      (fun k h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)
      (fun j k hjk ↦ by
        have hjv : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (have := Fin.ext_iff.mp h; dsimp at this; omega))
    have heq : W_odd N = fun k ω ↦
        (Z N ⟨2 * k.1 + 2, by omega⟩ ω - Z N ⟨2 * k.1 + 1, by omega⟩ ω) / √2 := by
      ext k ω; simp [W_odd, hN]
    rwa [heq]
  have hlim_odd : Tendsto
      (fun N : ℕ ↦ (Fintype.card (Fin ((N - 1) / 2)) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨max M 4, fun N hN ↦ ?_⟩
    have hN4 : 4 ≤ N := le_of_max_le_right hN
    have hNM : M ≤ N := le_of_max_le_left hN
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Fintype.card_fin, Real.dist_eq]
    have hdiv_lo : (N : ℝ) - 2 ≤ 2 * (((N - 1) / 2 : ℕ) : ℝ) := by
      have : N - 2 ≤ 2 * ((N - 1) / 2) := by omega
      have hcast : ((N - 2 : ℕ) : ℝ) ≤ ((2 * ((N - 1) / 2) : ℕ) : ℝ) := Nat.cast_le.mpr this
      rw [Nat.cast_sub (by omega), Nat.cast_mul] at hcast; simpa using hcast
    have hdiv_hi : 2 * (((N - 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : 2 * ((N - 1) / 2) ≤ N := by omega
      exact_mod_cast this
    rw [abs_lt]
    have h2N : 2 / (N : ℝ) < ε := by
      have hgt : 2 / ε < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hNM)
      exact (div_lt_iff₀ hNR).mpr ((div_lt_iff₀ hε).mp hgt |> fun h ↦ by linarith)
    have hlo : (1 : ℝ) / 2 - 1 / (N : ℝ) ≤ (((N - 1) / 2 : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_sub_div _ _ two_ne_zero hNR.ne', div_le_div_iff₀ (by positivity) hNR]
      nlinarith
    have hhi : (((N - 1) / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hNR two_pos]; linarith
    have h1N : 1 / (N : ℝ) < ε :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right one_le_two hNR.le) h2N
    refine ⟨by linarith, by linarith⟩
  have hae_odd := ae_tendsto_sum_sq_div_of_stdNormal_array W_odd (N₀ := 4) (by omega)
    (fun N _ ↦ by rw [Fintype.card_fin]; omega)
    (fun N hN ↦ (hodd_law N hN).1) (fun N hN ↦ (hodd_law N hN).2) hlim_odd
  -- 4. Odd-indexed interior pairs `n.1 = 2 * k + 2` (`k : Fin ((N - 2) / 2)`, `card / N → 1 / 2`)
  let W_even (N : ℕ) (k : Fin ((N - 2) / 2)) (ω : Ω) : ℝ :=
    if hN : 4 ≤ N then
      (Z N ⟨2 * k.1 + 3, by omega⟩ ω - Z N ⟨2 * k.1 + 2, by omega⟩ ω) / √2
    else 0
  have heven_law (N : ℕ) (hN : 4 ≤ N) :
      iIndepFun (W_even N) P ∧
        ∀ k : Fin ((N - 2) / 2), HasLaw (W_even N k) (gaussianReal 0 1) P := by
    have hd := disjoint_pair_diff_stdNormal (M := (N - 2) / 2) (hbm N (by omega)).1
      (hZ_mean N (by omega)) (hbm N (by omega)).2.2.2
      (fun k ↦ ⟨2 * k.1 + 2, by omega⟩) (fun k ↦ ⟨2 * k.1 + 3, by omega⟩)
      (fun k h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega)
      (fun j k hjk ↦ by
        have hjv : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          (have := Fin.ext_iff.mp h; dsimp at this; omega))
    have heq : W_even N = fun k ω ↦
        (Z N ⟨2 * k.1 + 3, by omega⟩ ω - Z N ⟨2 * k.1 + 2, by omega⟩ ω) / √2 := by
      ext k ω; simp [W_even, hN]
    rwa [heq]
  have hlim_even : Tendsto
      (fun N : ℕ ↦ (Fintype.card (Fin ((N - 2) / 2)) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
    refine ⟨max M 4, fun N hN ↦ ?_⟩
    have hN4 : 4 ≤ N := le_of_max_le_right hN
    have hNM : M ≤ N := le_of_max_le_left hN
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Fintype.card_fin, Real.dist_eq, abs_lt]
    have hdiv_lo : (N : ℝ) - 3 ≤ 2 * (((N - 2) / 2 : ℕ) : ℝ) := by
      have : N - 3 ≤ 2 * ((N - 2) / 2) := by omega
      have hcast : ((N - 3 : ℕ) : ℝ) ≤ ((2 * ((N - 2) / 2) : ℕ) : ℝ) := Nat.cast_le.mpr this
      rw [Nat.cast_sub (by omega), Nat.cast_mul] at hcast; simpa using hcast
    have hdiv_hi : 2 * (((N - 2) / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : 2 * ((N - 2) / 2) ≤ N := by omega
      exact_mod_cast this
    have h3N : 3 / (N : ℝ) < ε := by
      have hgt : 3 / ε < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hNM)
      exact (div_lt_iff₀ hNR).mpr ((div_lt_iff₀ hε).mp hgt |> fun h ↦ by linarith)
    have hlo : (1 : ℝ) / 2 - 3 / (2 * (N : ℝ)) ≤ (((N - 2) / 2 : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_sub_div _ _ two_ne_zero (by positivity),
        div_le_div_iff₀ (by positivity) hNR]
      nlinarith
    have hhi : (((N - 2) / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hNR two_pos]; linarith
    have h32N : 3 / (2 * (N : ℝ)) < ε :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) hNR (by linarith)) h3N
    refine ⟨by linarith, by linarith⟩
  have hae_even := ae_tendsto_sum_sq_div_of_stdNormal_array W_even (N₀ := 4) (by omega)
    (fun N _ ↦ by rw [Fintype.card_fin]; omega)
    (fun N hN ↦ (heven_law N hN).1) (fun N hN ↦ (heven_law N hN).2) hlim_even
  -- 5. Combine all four almost-sure limits into `sigmaSqCV → σ₀Sq`!
  filter_upwards [hf0, hae_left, hae_right, hae_odd, hae_even] with
    ω hω0 hL hR hOdd hEven
  have hω0' : f 0 ω = 0 := hω0
  have hcomb : Tendsto (fun N : ℕ ↦
      σ₀Sq * ((∑ u : Fin 1, W_left N u ω ^ 2) / (N : ℝ) +
        (∑ k : Fin ((N - 1) / 2), W_odd N k ω ^ 2) / (N : ℝ) +
        (∑ k : Fin ((N - 2) / 2), W_even N k ω ^ 2) / (N : ℝ) +
        (∑ u : Fin 1, W_right N u ω ^ 2) / (N : ℝ))) atTop (𝓝 σ₀Sq) := by
    have hsum' := (((hL.add hOdd).add hEven).add hR).const_mul σ₀Sq
    have hval : σ₀Sq * ((0 : ℝ) + 1 / 2 + 1 / 2 + 0) = σ₀Sq := by ring
    rwa [hval] at hsum'
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN4
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hPN := isIntervalPartition_equispacedPts hT hN1
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  let h := T / (N : ℝ)
  have hh : 0 < h := div_pos hT hNR
  have hσh : 0 < σ₀Sq * h := mul_pos hσ hh
  rw [sigmaSqCV_eq_explicit hN2 (obsPts_pos hPN) (strictMono_obsPts hPN) (f · ω)]
  -- Match left boundary
  have hB1_eq : cvBoundaryLeft (obsPts (equispacedPts T N)) (f · ω) =
      σ₀Sq * ((∑ u : Fin 1, W_left N u ω ^ 2) / (N : ℝ)) := by
    rw [cvBoundaryLeft_of_ge hN2, Fin.sum_univ_one]
    have hW_val : W_left N 0 ω =
        ((f h ω - f 0 ω) / √(σ₀Sq * h) - (f (2 * h) ω - f h ω) / √(σ₀Sq * h)) / √2 := by
      simp only [W_left, hN4, ↓reduceDIte, Z, equispacedPts_apply]
      have e0 : ((⟨0, by omega⟩ : Fin N).castSucc.1 : ℝ) * T / (N : ℝ) = 0 := by simp
      have e1 : ((⟨0, by omega⟩ : Fin N).succ.1 : ℝ) * T / (N : ℝ) = h := by simp [h]
      have e1' : ((⟨1, by omega⟩ : Fin N).castSucc.1 : ℝ) * T / (N : ℝ) = h := by simp [h]
      have e2 : ((⟨1, by omega⟩ : Fin N).succ.1 : ℝ) * T / (N : ℝ) = 2 * h := by
        change ((1 + 1 : ℕ) : ℝ) * T / (N : ℝ) = 2 * h
        push_cast; dsimp [h]; ring
      rw [e0, e1, e1', e2]
    have hx1 : obsPts (equispacedPts T N) ⟨0, by omega⟩ = h := by
      simp [obsPts_apply, equispacedPts_apply, h]
    have hx2 : obsPts (equispacedPts T N) ⟨1, by omega⟩ = 2 * h := by
      rw [obsPts_apply, equispacedPts_apply]
      change ((1 + 1 : ℕ) : ℝ) * T / (N : ℝ) = 2 * h
      push_cast; dsimp [h]; ring
    rw [hW_val, hx1, hx2, hω0', sub_zero,
      show (f h ω / √(σ₀Sq * h) - (f (2 * h) ω - f h ω) / √(σ₀Sq * h)) =
        (2 * f h ω - f (2 * h) ω) / √(σ₀Sq * h) by ring,
      div_pow, Real.sq_sqrt zero_le_two, div_pow, Real.sq_sqrt hσh.le]
    field_simp [hσ.ne', hh.ne', hNR.ne']
    ring
  -- Match right boundary
  have hB2_eq : cvBoundaryRight (obsPts (equispacedPts T N)) (f · ω) =
      σ₀Sq * ((∑ u : Fin 1, W_right N u ω ^ 2) / (N : ℝ)) := by
    rw [cvBoundaryRight_of_ge hN2, Fin.sum_univ_one]
    have hW_val : W_right N 0 ω =
        (f (obsPts (equispacedPts T N) ⟨N - 1, by omega⟩) ω -
          f (obsPts (equispacedPts T N) ⟨N - 2, by omega⟩) ω) / √(σ₀Sq * h) := by
      simp only [W_right, hN4, ↓reduceDIte, Z]
      have hc : (⟨N - 1, by omega⟩ : Fin N).castSucc = (⟨N - 2, by omega⟩ : Fin N).succ :=
        Fin.ext (by dsimp; omega)
      rw [hc, ← obsPts_apply (equispacedPts T N), ← obsPts_apply (equispacedPts T N)]
    have hstep : obsPts (equispacedPts T N) ⟨N - 1, by omega⟩ -
        obsPts (equispacedPts T N) ⟨N - 2, by omega⟩ = h := by
      have hc : (⟨N - 1, by omega⟩ : Fin N).castSucc = (⟨N - 2, by omega⟩ : Fin N).succ :=
        Fin.ext (by dsimp; omega)
      rw [obsPts_apply, obsPts_apply, ← hc]
      simpa [stepSize_apply, h] using stepSize_equispacedPts T hN1 ⟨N - 1, by omega⟩
    rw [hW_val, hstep, div_pow, Real.sq_sqrt hσh.le]
    field_simp [hσ.ne', hh.ne', hNR.ne']
  -- Match interior sum by splitting `n.1 ∈ {1, ..., N - 2}` into odd `2k + 1` and even `2k + 2`
  have hIS_eq : cvInteriorSum (obsPts (equispacedPts T N)) (f · ω) =
      σ₀Sq * ((∑ k : Fin ((N - 1) / 2), W_odd N k ω ^ 2) / (N : ℝ) +
        (∑ k : Fin ((N - 2) / 2), W_even N k ω ^ 2) / (N : ℝ)) := by
    rw [cvInteriorSum_def]
    have hterm_eq (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
        cvInteriorTerm (obsPts (equispacedPts T N)) (f · ω) n hn0 hn1 =
          σ₀Sq * ((Z N ⟨n.1 + 1, hn1⟩ ω - Z N n ω) / √2) ^ 2 := by
      rw [cvInteriorTerm_def]
      have hd1 : obsPts (equispacedPts T N) n - obsPts (equispacedPts T N) ⟨n.1 - 1, by omega⟩ =
          h := by
        have hc : n.castSucc = (⟨n.1 - 1, by omega⟩ : Fin N).succ := Fin.ext (by dsimp; omega)
        rw [obsPts_apply, obsPts_apply, ← hc]
        simpa [stepSize_apply, h] using stepSize_equispacedPts T hN1 n
      have hd2 : obsPts (equispacedPts T N) ⟨n.1 + 1, hn1⟩ - obsPts (equispacedPts T N) n = h := by
        have hc : (⟨n.1 + 1, hn1⟩ : Fin N).castSucc = n.succ := rfl
        rw [obsPts_apply, obsPts_apply, ← hc]
        simpa [stepSize_apply, h] using stepSize_equispacedPts T hN1 ⟨n.1 + 1, hn1⟩
      have hZ1 : Z N ⟨n.1 + 1, hn1⟩ ω =
          (f (obsPts (equispacedPts T N) ⟨n.1 + 1, hn1⟩) ω -
            f (obsPts (equispacedPts T N) n) ω) / √(σ₀Sq * h) := by
        dsimp only [Z]
        have hc2 : (⟨n.1 + 1, hn1⟩ : Fin N).castSucc = n.succ := rfl
        rw [hc2, ← obsPts_apply (equispacedPts T N), ← obsPts_apply (equispacedPts T N)]
      have hZ2 : Z N n ω =
          (f (obsPts (equispacedPts T N) n) ω -
            f (obsPts (equispacedPts T N) ⟨n.1 - 1, by omega⟩) ω) / √(σ₀Sq * h) := by
        dsimp only [Z]
        have hc1 : n.castSucc = (⟨n.1 - 1, by omega⟩ : Fin N).succ := Fin.ext (by dsimp; omega)
        rw [hc1, ← obsPts_apply (equispacedPts T N), ← obsPts_apply (equispacedPts T N)]
      rw [hd1, hd2, hZ1, hZ2,
        show ((f (obsPts (equispacedPts T N) ⟨n.1 + 1, hn1⟩) ω -
            f (obsPts (equispacedPts T N) n) ω) / √(σ₀Sq * h) -
          (f (obsPts (equispacedPts T N) n) ω -
            f (obsPts (equispacedPts T N) ⟨n.1 - 1, by omega⟩) ω) / √(σ₀Sq * h)) =
          ((f (obsPts (equispacedPts T N) ⟨n.1 + 1, hn1⟩) ω -
            f (obsPts (equispacedPts T N) n) ω) -
          (f (obsPts (equispacedPts T N) n) ω -
            f (obsPts (equispacedPts T N) ⟨n.1 - 1, by omega⟩) ω)) / √(σ₀Sq * h) by ring,
        div_pow, Real.sq_sqrt zero_le_two, div_pow, Real.sq_sqrt hσh.le]
      field_simp [hσ.ne', hh.ne']
      ring
    let g (m : ℕ) : ℝ :=
      if hm : 0 < m ∧ m + 1 < N then
        ((Z N ⟨m + 1, hm.2⟩ ω - Z N ⟨m, by omega⟩ ω) / √2) ^ 2
      else 0
    have hsum_g : (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm (obsPts (equispacedPts T N)) (f · ω) n hn.1 hn.2 else 0) =
        σ₀Sq * ∑ m ∈ Finset.Icc 1 (N - 2), g m := by
      have h1 : (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts (equispacedPts T N)) (f · ω) n hn.1 hn.2 else 0) =
          ∑ n : Fin N, σ₀Sq * g n.1 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : 0 < n.1 ∧ n.1 + 1 < N
        · simp [hn, g, hterm_eq n hn.1 hn.2]
        · simp [hn, g]
      rw [h1, ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun m ↦ g m) N]
      congr 1
      have hsub : Finset.Icc 1 (N - 2) ⊆ Finset.range N := fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      refine (Finset.sum_subset hsub fun m hm hnot ↦ ?_).symm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc] at hnot
      have hfalse : ¬ (0 < m ∧ m + 1 < N) := by omega
      simp [g, hfalse]
    -- Partition `Icc 1 (N - 2)` into odd `m` and even `m`
    have hpart : ∑ m ∈ Finset.Icc 1 (N - 2), g m =
        (∑ k : Fin ((N - 1) / 2), W_odd N k ω ^ 2) +
          (∑ k : Fin ((N - 2) / 2), W_even N k ω ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 2)) (fun m ↦ m % 2 = 1)]
      congr 1
      · refine (Finset.sum_bij (fun (k : Fin ((N - 1) / 2)) _ ↦ 2 * k.1 + 1)
          ?_ ?_ ?_ ?_).symm
        · intro k _
          rw [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ heq
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨⟨(m - 1) / 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro k _
          have hm_cond : 0 < 2 * k.1 + 1 ∧ (2 * k.1 + 1) + 1 < N := ⟨by omega, by omega⟩
          simp only [W_odd, hN4, ↓reduceDIte, g, hm_cond, and_self]
      · refine (Finset.sum_bij (fun (k : Fin ((N - 2) / 2)) _ ↦ 2 * k.1 + 2)
          ?_ ?_ ?_ ?_).symm
        · intro k _
          rw [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ heq
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨⟨(m - 2) / 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro k _
          have hm_cond : 0 < 2 * k.1 + 2 ∧ (2 * k.1 + 2) + 1 < N := ⟨by omega, by omega⟩
          simp only [W_even, hN4, ↓reduceDIte, g, hm_cond, and_self]
    rw [hsum_g, hpart, mul_div_assoc, add_div]
  rw [hB1_eq, hIS_eq, hB2_eq]
  ring

/-- Almost-sure consistency of the leave-one-out cross-validation scale estimator on equispaced
partitions in the well-specified Brownian setting $f \sim \mathcal{GP}(0, \sigma_0^2 k_{0, 1/2})$
($\sigma_0^2 > 0$): $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = \sigma_0^2$ almost
surely. -/
theorem ae_tendsto_sigmaSqCV_equispaced_of_bm {T σ₀Sq : ℝ} (hT : 0 < T) (hσ : 0 < σ₀Sq)
    {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (scaledKernel σ₀Sq (gpPriorKernel 0 (1 / 2))) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ sigmaSqCV (obsPts (equispacedPts T N)) (f · ω)) atTop (𝓝 σ₀Sq) :=
  ae_tendsto_sigmaSqCV_equispaced_of_bm_kernel hT hσ hf
    fun _ hx _ hx' ↦ scaledKernel_gpPrior_half_eq_bmKernel hx hx'

end WellSpecifiedConsistency

end Papers.arxiv_2307_07466
