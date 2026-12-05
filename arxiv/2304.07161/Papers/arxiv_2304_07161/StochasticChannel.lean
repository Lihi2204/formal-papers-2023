module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.ComplexGaussian
public import Papers.arxiv_2304_07161.Feasibility
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Stochastic Channel Estimation and Downlink SINR Derivations

Formalizes Section II-A (uplink pilot linear MMSE channel estimation), Section II-B1 (per-AP
downlink transmit power budget normalization), and Section II-B3 with Appendix A (downlink
use-and-then-forget SINR moment derivations and the `\eqref{eq:EDIkkp}` index-mismatch
counterexample) of Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`).

## Main declarations

- **MMSE estimation**: `cmkd`, `cmlu`, `dl_mmse_orthogonal_decomposition`,
  `ul_mmse_orthogonal_decomposition`.
- **Downlink power budget**: `expected_dl_ap_transmit_power`, `dl_ap_power_budget_iff_normalized`,
  `dl_power_cons_iff_theta_form`.
- **Downlink SINR derivation**: `DLCoherenceBlock`, `canonicalDLCoherenceBlock`,
  `dlCoherenceBlock_nonempty`, `dl_expected_desired_signal`, `dl_beamforming_uncertainty_moment`,
  `dl_interuser_interference_moment`, `dl_crosslink_interference_moment`,
  `dl_use_and_forget_sinr_eq`, `exists_appendixDIExpectationPrinted_ne_repaired`.

## Source correspondence & formalization notes

Section II (`\label{phase:ULforCE}`, `\eqref{a}`–`\eqref{eq:Sdlk1}`) and Appendix A
(`\label{DL:SE:proof}`, `\eqref{eq:ykdl:detect}`–`\eqref{eq:EDIkkp}`) of `arXiv:2304.07161v1`
(`ArXiv.tex`). Proves the `\eqref{eq:EDIkkp}` counterexample
`exists_appendixDIExpectationPrinted_ne_repaired` and its sharp repair; see
`Papers/arxiv_2304_07161/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_07161

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix

noncomputable section

/-! ### 1. Probability, Orthogonality, and Isotropic Gaussian Moment Helpers -/

section Helpers

private lemma complex_ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma normSq_sum_eq_sum_re_mul_star {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∑ i : ι, f i‖ ^ 2 = (∑ i : ι, ∑ j : ι, f i * star (f j)).re := by
  have hcast : (((‖∑ i : ι, f i‖ ^ 2 : ℝ) : ℂ)) = ∑ i : ι, ∑ j : ι, f i * star (f j) := by
    rw [complex_ofReal_norm_sq, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ (f i)
  simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

/-- Second-moment additivity for a finite sum of pairwise uncorrelated `L^2` complex variables. -/
theorem integral_normSq_sum_of_uncorrelated {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {X : ι → Ω → ℂ} (hmem : ∀ i, MemLp (X i) 2 P)
    (hcross : ∀ i j, i ≠ j → ∫ ω, X i ω * star (X j ω) ∂P = 0) :
    ∫ ω, ‖∑ i : ι, X i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
  classical
  have hp (i j : ι) : Integrable (fun ω ↦ X i ω * star (X j ω)) P :=
    (hmem i).integrable_mul (hmem j).star
  have hall := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hp i j
  simp_rw [normSq_sum_eq_sum_re_mul_star]; rw [← RCLike.re_eq_complex_re, integral_re hall,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hp i j]
  have hinner (i : ι) :
      ∫ ω, (∑ j : ι, X i ω * star (X j ω)) ∂P = ((∫ ω, ‖X i ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hp i j]
    have ht (j : ι) : ∫ ω, X i ω * star (X j ω) ∂P =
        if j = i then ((∫ ω, ‖X i ω‖ ^ 2 ∂P : ℝ) : ℂ) else 0 := by
      by_cases hji : j = i
      · subst hji; simp only [reduceIte]
        rw [show (fun ω ↦ X j ω * star (X j ω)) = fun ω ↦ ((‖X j ω‖ ^ 2 : ℝ) : ℂ) from
          funext fun ω ↦ (complex_ofReal_norm_sq (X j ω)).symm, integral_complex_ofReal]
      · simp only [hji, reduceIte]; exact hcross i j (Ne.symm hji)
    simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  simp_rw [hinner]; simp

/-- Second-moment additivity for pairwise independent zero-mean `L^2` complex variables. -/
theorem integral_normSq_sum_of_indep_zero_mean {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {X : ι → Ω → ℂ} (hmem : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
    ∫ ω, ‖∑ i : ι, X i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖X i ω‖ ^ 2 ∂P :=
  integral_normSq_sum_of_uncorrelated hmem fun i j hij ↦ by
    have hc : IndepFun (X i) (fun ω ↦ star (X j ω)) P :=
      (hind i j hij).comp measurable_id continuous_star.measurable
    rw [hc.integral_fun_mul_eq_mul_integral (hmem i).aestronglyMeasurable
      (hmem j).star.aestronglyMeasurable, hmean i, zero_mul]

private lemma integral_normSq_add_of_orthog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℂ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hUV : ∫ ω, U ω * star (V ω) ∂P = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hVU : ∫ ω, V ω * star (U ω) ∂P = 0 := by
    rw [show (fun ω ↦ V ω * star (U ω)) = fun ω ↦ Complex.conjCLE (U ω * star (V ω)) from
      funext fun _ ↦ by simp [mul_comm], Complex.conjCLE.integral_comp_comm, hUV, map_zero]
  simpa [Fintype.sum_bool, add_comm] using
    integral_normSq_sum_of_uncorrelated (X := fun b : Bool ↦ if b then U else V)
      (fun b ↦ by cases b <;> assumption) (fun i j hij ↦ by cases i <;> cases j <;> simp_all)

/-- Hölder exponent triple `(4, 4, 2)` (`4⁻¹ + 4⁻¹ = 2⁻¹`). -/
theorem holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

/-- Finite-exponent `L^p` membership of each coordinate of an isotropic proper complex Gaussian. -/
theorem memLp_eval_proper {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {Z : Ω → ι → ℂ} {γ : ℝ} (p : ℝ≥0∞) (hp : p ≠ ∞)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) (i : ι) :
    MemLp (fun ω ↦ Z ω i) p P :=
  hZ.memLp_fun_comp (memLp_apply_properComplexGaussianMeasure 0 ((γ : ℂ) • 1) i p hp)

/-- Zero coordinate expectation for a zero-mean isotropic proper complex Gaussian vector. -/
theorem integral_eval_proper_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {Z : Ω → ι → ℂ} {γ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) (i : ι) :
    ∫ ω, Z ω i ∂P = 0 := by
  have hcomp := hZ.integral_comp (f := fun z : ι → ℂ ↦ z i)
    (Measurable.aestronglyMeasurable (by fun_prop))
  dsimp only [Function.comp_apply] at hcomp; rw [hcomp]
  simpa [integral_id_properComplexGaussianMeasure] using
    (ContinuousLinearMap.proj (R := ℝ) i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm
      (IsGaussian.integrable_id (μ := properComplexGaussianMeasure 0 ((γ : ℂ) • 1)))

/-- `L^2` membership of the Hermitian inner product of two isotropic proper complex Gaussians. -/
theorem memLp_two_inner_proper {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {U V : Ω → ι → ℂ} {γ₁ γ₂ : ℝ}
    (hU : HasLaw U (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hV : HasLaw V (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) :
    MemLp (fun ω ↦ ∑ i : ι, U ω i * star (V ω i)) 2 P := by
  have := holderTriple_4_4_2
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_eval_proper 4 (by simp) hU i).fun_mul (memLp_eval_proper 4 (by simp) hV i).star

private lemma inner_self_plus_indep_split {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (∑ i : ι, (u i + v i) * star (u i)) =
      ((∑ i : ι, ‖u i‖ ^ 2 : ℝ) : ℂ) + ∑ i : ι, v i * star (u i) := by
  simp_rw [add_mul, Finset.sum_add_distrib]; congr 1; rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (complex_ofReal_norm_sq (u i)).symm

/-- Integrability and expectation `(Fintype.card ι) * γ` of `⟨gHat + gTilde, gHat⟩`. -/
theorem integral_inner_self_plus_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {gHat gTilde : Ω → ι → ℂ} {γ β : ℝ}
    (hgHat : HasLaw gHat (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P)
    (hgTilde : HasLaw gTilde (properComplexGaussianMeasure 0 (((β - γ : ℝ) : ℂ) • 1)) P)
    (hind : IndepFun gHat gTilde P) (hγ : 0 ≤ γ) :
    Integrable (fun ω ↦ ∑ i : ι, (gHat ω i + gTilde ω i) * star (gHat ω i)) P ∧
      ∫ ω, (∑ i : ι, (gHat ω i + gTilde ω i) * star (gHat ω i)) ∂P =
        ((Fintype.card ι : ℝ) * γ : ℂ) := by
  have h1 : Integrable (fun ω ↦ ((∑ i : ι, ‖gHat ω i‖ ^ 2 : ℝ) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp (integrable_normSq_properComplexGaussianMeasure hgHat)
  have h2 := integrable_inner_properComplexGaussianMeasure_of_indep hind.symm hgTilde hgHat
  simp_rw [inner_self_plus_indep_split]; refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_complex_ofReal,
    integral_normSq_properComplexGaussianMeasure hgHat hγ,
    integral_inner_properComplexGaussianMeasure_of_indep hind.symm hgTilde hgHat, add_zero,
    Complex.ofReal_mul, Complex.ofReal_natCast]

private lemma hasLaw_add_proper_isotropic {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X Y : Ω → ι → ℂ} {γ₁ γ₂ : ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    HasLaw (fun ω ↦ X ω + Y ω) (properComplexGaussianMeasure 0 (((γ₁ + γ₂ : ℝ) : ℂ) • 1)) P := by
  let e := TauCeti.complexToRealEuclidean ι
  have hXY' : IndepFun (fun ω ↦ e (X ω)) (fun ω ↦ e (Y ω)) P :=
    hXY.comp e.continuous.measurable e.continuous.measurable
  have hX' : HasLaw (fun ω ↦ e (X ω))
      (multivariateGaussian 0 (complexGaussianRealCovariance ((γ₁ : ℂ) • 1))) P := by
    simpa only [map_zero] using hX.complexToRealEuclidean_properComplexGaussianMeasure
  have hY' : HasLaw (fun ω ↦ e (Y ω))
      (multivariateGaussian 0 (complexGaussianRealCovariance ((γ₂ : ℂ) • 1))) P := by
    simpa only [map_zero] using hY.complexToRealEuclidean_properComplexGaussianMeasure
  have hsum := hXY'.hasLaw_add_multivariateGaussian_zero hX' hY'
    ((posSemidef_complexGaussianRealCovariance_iff _).2 (posSemidef_ofReal_smul_one hγ₁))
    ((posSemidef_complexGaussianRealCovariance_iff _).2 (posSemidef_ofReal_smul_one hγ₂))
  have hcov : complexGaussianRealCovariance ((γ₁ : ℂ) • (1 : Matrix ι ι ℂ)) +
      complexGaussianRealCovariance ((γ₂ : ℂ) • (1 : Matrix ι ι ℂ)) =
      complexGaussianRealCovariance (((γ₁ + γ₂ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.smul_apply, Matrix.one_apply] <;>
      split_ifs <;> simp <;> ring
  have hmap := (hasLaw_map e.symm.continuous.measurable.aemeasurable).comp hsum
  rw [hcov, ← map_zero e, ← properComplexGaussianMeasure_def] at hmap
  have hfn : e.symm ∘ ((fun ω ↦ e (X ω)) + fun ω ↦ e (Y ω)) = fun ω ↦ X ω + Y ω := by
    funext ω; simp [Function.comp_apply, Pi.add_apply, ← map_add]
  rwa [hfn] at hmap

/-- Centered second moment `(Fintype.card ι) * β * γ` of `⟨gHat + gTilde, gHat⟩`. -/
theorem integral_normSq_centered_self_plus_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {gHat gTilde : Ω → ι → ℂ} {γ β : ℝ}
    (hgHat : HasLaw gHat (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P)
    (hgTilde : HasLaw gTilde (properComplexGaussianMeasure 0 (((β - γ : ℝ) : ℂ) • 1)) P)
    (hind : IndepFun gHat gTilde P) (hγ : 0 ≤ γ) (hγβ : γ ≤ β) :
    ∫ ω, ‖(∑ i : ι, (gHat ω i + gTilde ω i) * star (gHat ω i)) -
        ((Fintype.card ι : ℝ) * γ : ℂ)‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * β * γ := by
  have : IsProbabilityMeasure P := hgHat.isProbabilityMeasure
  let A : Ω → ℂ := fun ω ↦ (((∑ i : ι, ‖gHat ω i‖ ^ 2) - (Fintype.card ι : ℝ) * γ : ℝ) : ℂ)
  let B : Ω → ℂ := fun ω ↦ ∑ i : ι, gTilde ω i * star (gHat ω i)
  simp_rw [show ∀ ω, (∑ i : ι, (gHat ω i + gTilde ω i) * star (gHat ω i)) -
      ((Fintype.card ι : ℝ) * γ : ℂ) = A ω + B ω from fun ω ↦ by
    rw [inner_self_plus_indep_split]
    simp only [A, B, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
  have hA_sq : ∫ ω, ‖A ω‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * γ ^ 2 := by
    simp_rw [show ∀ ω, ‖A ω‖ ^ 2 = ((∑ i : ι, ‖gHat ω i‖ ^ 2) ^ 2 -
        2 * ((Fintype.card ι : ℝ) * γ) * (∑ i : ι, ‖gHat ω i‖ ^ 2)) +
        ((Fintype.card ι : ℝ) * γ) ^ 2 from fun ω ↦ by
      simp only [A, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring]
    have h1 := integrable_normSq_sq_properComplexGaussianMeasure hgHat
    have h2 := (integrable_normSq_properComplexGaussianMeasure hgHat).const_mul
      (2 * ((Fintype.card ι : ℝ) * γ))
    have h12 : Integrable (fun ω ↦ (∑ i : ι, ‖gHat ω i‖ ^ 2) ^ 2 -
        2 * ((Fintype.card ι : ℝ) * γ) * (∑ i : ι, ‖gHat ω i‖ ^ 2)) P := h1.sub h2
    rw [integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
      integral_const, probReal_univ, one_smul,
      integral_normSq_sq_properComplexGaussianMeasure hgHat hγ,
      integral_normSq_properComplexGaussianMeasure hgHat hγ]; ring
  have hmemA : MemLp A 2 P := by
    have heq : (fun ω ↦ (∑ i : ι, gHat ω i * star (gHat ω i)) -
        ((Fintype.card ι : ℝ) * γ : ℂ)) = A := by
      funext ω; simp only [A, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (complex_ofReal_norm_sq (gHat ω i)).symm
    exact heq ▸ (memLp_two_inner_proper hgHat hgHat).sub (memLp_const _)
  have hmemB : MemLp B 2 P := memLp_two_inner_proper hgTilde hgHat
  have hcross : ∫ ω, A ω * star (B ω) ∂P = 0 := by
    simp_rw [show ∀ ω, A ω * star (B ω) = ∑ i : ι, (A ω * gHat ω i) * star (gTilde ω i) from
      fun ω ↦ by
        simp only [B, star_sum, star_mul, star_star, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hind_t (i : ι) : IndepFun (fun ω ↦ A ω * gHat ω i) (fun ω ↦ star (gTilde ω i)) P :=
      hind.comp (φ := fun z : ι → ℂ ↦
          (((∑ j : ι, ‖z j‖ ^ 2) - (Fintype.card ι : ℝ) * γ : ℝ) : ℂ) * z i)
        (ψ := fun z : ι → ℂ ↦ star (z i))
        ((Complex.continuous_ofReal.measurable.comp
          ((Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop).sub measurable_const)).mul
          (by fun_prop)) (by fun_prop)
    have hL (i : ι) := hmemA.integrable_mul (memLp_eval_proper 2 (by simp) hgHat i)
    have hR (i : ι) := (memLp_eval_proper 2 (by simp) hgTilde i).star.integrable one_le_two
    have hint (i : ι) : Integrable (fun ω ↦ (A ω * gHat ω i) * star (gTilde ω i)) P :=
      (hind_t i).integrable_mul (hL i) (hR i)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(hind_t i).integral_fun_mul_eq_mul_integral (hL i).aestronglyMeasurable
      (hR i).aestronglyMeasurable,
      show (fun ω ↦ star (gTilde ω i)) = fun ω ↦ Complex.conjCLE (gTilde ω i) from rfl,
      Complex.conjCLE.integral_comp_comm, integral_eval_proper_zero hgTilde i, map_zero, mul_zero]
  rw [integral_normSq_add_of_orthog hmemA hmemB hcross, hA_sq,
    integral_normSq_inner_properComplexGaussianMeasure_of_indep hind.symm hgTilde
      (sub_nonneg.mpr hγβ) hgHat hγ]; ring

/-- Pullback of `IndepFun` along a `MeasurePreserving` map. -/
theorem indepFun_of_measurePreserving {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {Q : Measure Ω'}
    {π : Ω → Ω'} {f : Ω' → α} {g : Ω' → β} (hmp : MeasurePreserving π P Q)
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g Q) :
    IndepFun (fun ω ↦ f (π ω)) (fun ω ↦ g (π ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  rw [show (fun ω ↦ f (π ω)) ⁻¹' s ∩ (fun ω ↦ g (π ω)) ⁻¹' t = π ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) from rfl,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet, hind s t hs ht]
  exact congrArg₂ (· * ·) (hmp.measure_preimage (hf hs).nullMeasurableSet).symm
    (hmp.measure_preimage (hg ht).nullMeasurableSet).symm

/-- Pullback of `iIndepFun` along a `MeasurePreserving` map. -/
theorem iIndepFun_of_measurePreserving {Ω Ω' ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} {Q : Measure Ω'} {π : Ω → Ω'} {f : ∀ i, Ω' → α i}
    (hmp : MeasurePreserving π P Q) (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f Q) :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (π ω)) ⁻¹' sets i) = π ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) by
      ext ω; simp,
    hmp.measure_preimage
      (S.measurableSet_biInter fun i hi ↦ hf i (hsets i hi)).nullMeasurableSet, hind S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (hf i (hsets i hi)).nullMeasurableSet).symm

/-- Marginal `HasLaw` of coordinate evaluation on a finite product probability measure. -/
theorem hasLaw_eval_pi_measure {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : HasLaw (fun ω : ∀ j, α j ↦ ω i) (μ i) (Measure.pi μ) :=
  (measurePreserving_eval μ i).hasLaw

end Helpers

/-! ### 2. Pilot Estimation and Linear MMSE Orthogonal Decomposition (Section II-A) -/

section PilotMMSE
variable {d : CellFreeDimensions} (c : ChannelStatistics d)

/-- Downlink MMSE channel estimator gain `c_{mk}^{\dl}`. -/
def cmkd (m : Fin d.numAPs) (k : Fin d.numDLUsers) : ℝ :=
  Real.sqrt ((d.pilotLen : ℝ) * c.pilotPower) * c.betaDL m k /
    ((d.pilotLen : ℝ) * c.pilotPower * c.betaDL m k + 1)

theorem cmkd_def (m : Fin d.numAPs) (k : Fin d.numDLUsers) :
    cmkd c m k = Real.sqrt ((d.pilotLen : ℝ) * c.pilotPower) * c.betaDL m k /
      ((d.pilotLen : ℝ) * c.pilotPower * c.betaDL m k + 1) := by rfl

/-- Uplink MMSE channel estimator gain `c_{m\ell}^{\ul}`. -/
def cmlu (m : Fin d.numAPs) (l : Fin d.numULUsers) : ℝ :=
  Real.sqrt ((d.pilotLen : ℝ) * c.pilotPower) * c.betaUL m l /
    ((d.pilotLen : ℝ) * c.pilotPower * c.betaUL m l + 1)

theorem cmlu_def (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    cmlu c m l = Real.sqrt ((d.pilotLen : ℝ) * c.pilotPower) * c.betaUL m l /
      ((d.pilotLen : ℝ) * c.pilotPower * c.betaUL m l + 1) := by rfl

/-- Orthogonal linear MMSE decomposition for the downlink channel vector `g_{mk}^{\dl}` given
jointly proper complex Gaussian channel and despread pilot noise. -/
theorem dl_mmse_orthogonal_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Fin d.numAPs) (k : Fin d.numDLUsers) {g w : Ω → Fin d.numAntennas → ℂ}
    (hgw : HasLaw (fun ω ↦ Sum.elim (g ω) (w ω)) (properComplexGaussianMeasure 0
      (Matrix.fromBlocks ((c.betaDL m k : ℂ) • (1 : Matrix (Fin d.numAntennas)
        (Fin d.numAntennas) ℂ)) 0 0 1)) P) :
    let y := fun ω ↦ (Real.sqrt ((d.pilotLen : ℝ) * c.pilotPower) : ℂ) • g ω + w ω
    let gHat := fun ω ↦ (cmkd c m k : ℂ) • y ω
    let gTilde := fun ω ↦ g ω - gHat ω
    HasLaw g (properComplexGaussianMeasure 0 ((c.betaDL m k : ℂ) • 1)) P ∧
      HasLaw gHat (properComplexGaussianMeasure 0 ((gammaDL c m k : ℂ) • 1)) P ∧
      HasLaw gTilde
        (properComplexGaussianMeasure 0 (((c.betaDL m k - gammaDL c m k : ℝ) : ℂ) • 1)) P ∧
      IndepFun gHat gTilde P ∧
      ∫ ω, ‖∑ n : Fin d.numAntennas, gTilde ω n * star (gHat ω n)‖ ^ 2 ∂P =
        (d.numAntennas : ℝ) * gammaDL c m k * (c.betaDL m k - gammaDL c m k) := by
  simpa only [cmkd_def, gammaDL_def, Fintype.card_fin, Complex.ofReal_sub] using
    properComplexGaussian_mmse_decomposition hgw (c.betaDL_nonneg m k)
      (mul_nonneg (Nat.cast_nonneg _) c.pilotPower_pos.le)

/-- Orthogonal linear MMSE decomposition for the uplink channel vector `g_{m\ell}^{\ul}` given
jointly proper complex Gaussian channel and despread pilot noise. -/
theorem ul_mmse_orthogonal_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Fin d.numAPs) (l : Fin d.numULUsers) {g w : Ω → Fin d.numAntennas → ℂ}
    (hgw : HasLaw (fun ω ↦ Sum.elim (g ω) (w ω)) (properComplexGaussianMeasure 0
      (Matrix.fromBlocks ((c.betaUL m l : ℂ) • (1 : Matrix (Fin d.numAntennas)
        (Fin d.numAntennas) ℂ)) 0 0 1)) P) :
    let y := fun ω ↦ (Real.sqrt ((d.pilotLen : ℝ) * c.pilotPower) : ℂ) • g ω + w ω
    let gHat := fun ω ↦ (cmlu c m l : ℂ) • y ω
    let gTilde := fun ω ↦ g ω - gHat ω
    HasLaw g (properComplexGaussianMeasure 0 ((c.betaUL m l : ℂ) • 1)) P ∧
      HasLaw gHat (properComplexGaussianMeasure 0 ((gammaUL c m l : ℂ) • 1)) P ∧
      HasLaw gTilde
        (properComplexGaussianMeasure 0 (((c.betaUL m l - gammaUL c m l : ℝ) : ℂ) • 1)) P ∧
      IndepFun gHat gTilde P ∧
      ∫ ω, ‖∑ n : Fin d.numAntennas, gTilde ω n * star (gHat ω n)‖ ^ 2 ∂P =
        (d.numAntennas : ℝ) * gammaUL c m l * (c.betaUL m l - gammaUL c m l) := by
  simpa only [cmlu_def, gammaUL_def, Fintype.card_fin, Complex.ofReal_sub] using
    properComplexGaussian_mmse_decomposition hgw (c.betaUL_nonneg m l)
      (mul_nonneg (Nat.cast_nonneg _) c.pilotPower_pos.le)

end PilotMMSE

/-! ### 3. Per-AP Downlink Transmit Power Budget Normalization (Section II-B1) -/

section DownlinkPowerBudget
variable {d : CellFreeDimensions} (c : ChannelStatistics d)

/-- Expected squared norm of the conjugate-beamformed transmit vector at AP `m` for mutually
independent centered channel estimates `\hat{g}_{mk}^{\dl} ~ CN(0, \gamma_{mk}^{\dl} I_N)` and
zero-mean unit-variance data symbols independent of the channels (`\eqref{DL:power:cons}`). -/
theorem expected_dl_ap_transmit_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Fin d.numAPs) (am : ℝ) (eta : Fin d.numDLUsers → ℝ) (heta : ∀ k, 0 ≤ eta k)
    (gHat : Fin d.numDLUsers → Ω → Fin d.numAntennas → ℂ) (s : Fin d.numDLUsers → Ω → ℂ)
    (hgHat : ∀ k, HasLaw (gHat k) (properComplexGaussianMeasure 0 ((gammaDL c m k : ℂ) • 1)) P)
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hind_gs : ∀ k, IndepFun (gHat k) (s k) P)
    (hind_k : ∀ k₁ k₂, k₁ ≠ k₂ →
      IndepFun (fun ω ↦ (gHat k₁ ω, s k₁ ω)) (fun ω ↦ (gHat k₂ ω, s k₂ ω)) P) :
    ∫ ω, (∑ n : Fin d.numAntennas,
        ‖((am * Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
          ∑ k : Fin d.numDLUsers, ((Real.sqrt (eta k) : ℝ) : ℂ) *
            star (gHat k ω n) * s k ω‖ ^ 2) ∂P =
      am ^ 2 * c.dlMaxPower * (d.numAntennas : ℝ) *
        ∑ k : Fin d.numDLUsers, eta k * gammaDL c m k := by
  have : IsProbabilityMeasure P := (hgHat ⟨0, d.numDLUsers_pos⟩).isProbabilityMeasure
  let X (n : Fin d.numAntennas) (k : Fin d.numDLUsers) (ω : Ω) : ℂ :=
    ((am * Real.sqrt c.dlMaxPower * Real.sqrt (eta k) : ℝ) : ℂ) * star (gHat k ω n) * s k ω
  have hind_sq (n : Fin d.numAntennas) (k : Fin d.numDLUsers) :
      IndepFun (fun ω ↦ ‖gHat k ω n‖ ^ 2) (fun ω ↦ ‖s k ω‖ ^ 2) P :=
    (hind_gs k).comp (φ := fun z : Fin d.numAntennas → ℂ ↦ ‖z n‖ ^ 2)
      (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
  have hmemX (n : Fin d.numAntennas) (k : Fin d.numDLUsers) : MemLp (X n k) 2 P := by
    have h1 : MemLp (fun ω ↦ star (gHat k ω n)) 2 P :=
      (memLp_eval_proper 2 (by simp) (hgHat k) n).star
    have hprod : MemLp (fun ω ↦ star (gHat k ω n) * s k ω) 2 P := by
      refine (memLp_two_iff_integrable_sq_norm
        (h1.aestronglyMeasurable.mul (hs_mem k).aestronglyMeasurable)).2 ?_
      change Integrable (fun ω ↦ ‖star (gHat k ω n) * s k ω‖ ^ 2) P
      rw [show (fun ω ↦ ‖star (gHat k ω n) * s k ω‖ ^ 2) =
        fun ω ↦ ‖gHat k ω n‖ ^ 2 * ‖s k ω‖ ^ 2 from funext fun _ ↦ by
          rw [norm_mul, mul_pow, norm_star]]
      exact (hind_sq n k).integrable_mul
        ((memLp_eval_proper 2 (by simp) (hgHat k) n).integrable_norm_pow (by norm_num))
        ((hs_mem k).integrable_norm_pow (by norm_num))
    simpa only [X, mul_assoc] using hprod.const_mul _
  have hmeanX (n : Fin d.numAntennas) (k : Fin d.numDLUsers) : ∫ ω, X n k ω ∂P = 0 := by
    have hind_ns : IndepFun
        (fun ω ↦ ((am * Real.sqrt c.dlMaxPower * Real.sqrt (eta k) : ℝ) : ℂ) * star (gHat k ω n))
        (s k) P :=
      (hind_gs k).comp (φ := fun z : Fin d.numAntennas → ℂ ↦
          ((am * Real.sqrt c.dlMaxPower * Real.sqrt (eta k) : ℝ) : ℂ) * star (z n))
        (ψ := id) (by fun_prop) measurable_id
    have h1 := ((memLp_eval_proper 2 (by simp) (hgHat k) n).star.integrable one_le_two).const_mul
      ((am * Real.sqrt c.dlMaxPower * Real.sqrt (eta k) : ℝ) : ℂ)
    rw [hind_ns.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable
      (hs_mem k).aestronglyMeasurable, hs_mean k, mul_zero]
  have hindX (n : Fin d.numAntennas) (k₁ k₂ : Fin d.numDLUsers) (hk : k₁ ≠ k₂) :
      IndepFun (X n k₁) (X n k₂) P :=
    (hind_k k₁ k₂ hk).comp
      (φ := fun p : (Fin d.numAntennas → ℂ) × ℂ ↦
        ((am * Real.sqrt c.dlMaxPower * Real.sqrt (eta k₁) : ℝ) : ℂ) * star (p.1 n) * p.2)
      (ψ := fun p : (Fin d.numAntennas → ℂ) × ℂ ↦
        ((am * Real.sqrt c.dlMaxPower * Real.sqrt (eta k₂) : ℝ) : ℂ) * star (p.1 n) * p.2)
      (by fun_prop) (by fun_prop)
  simp_rw [show ∀ ω n, ((am * Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
      ∑ k, ((Real.sqrt (eta k) : ℝ) : ℂ) * star (gHat k ω n) * s k ω = ∑ k, X n k ω from
    fun ω n ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [X, Complex.ofReal_mul]; ring]
  rw [integral_finsetSum Finset.univ fun n _ ↦
    (memLp_finsetSum Finset.univ fun k _ ↦ hmemX n k).integrable_norm_pow (by norm_num)]
  have hper_n (n : Fin d.numAntennas) :
      ∫ ω, ‖∑ k, X n k ω‖ ^ 2 ∂P =
        ∑ k, am ^ 2 * c.dlMaxPower * eta k * ∫ ω, ‖gHat k ω n‖ ^ 2 ∂P := by
    rw [integral_normSq_sum_of_indep_zero_mean (hmemX n) (hmeanX n) (hindX n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [show ∀ ω, ‖X n k ω‖ ^ 2 = (am ^ 2 * c.dlMaxPower * eta k) *
      (‖gHat k ω n‖ ^ 2 * ‖s k ω‖ ^ 2) from fun ω ↦ by
        simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs,
          Real.sq_sqrt c.dlMaxPower_pos.le, Real.sq_sqrt (heta k)]; ring]
    rw [integral_const_mul,
      (hind_sq n k).integral_fun_mul_eq_mul_integral
        ((memLp_eval_proper 2 (by simp) (hgHat k) n).integrable_norm_pow
          (by norm_num)).aestronglyMeasurable
        ((hs_mem k).integrable_norm_pow (by norm_num)).aestronglyMeasurable, hs_var k, mul_one]
  simp_rw [hper_n]; rw [Finset.sum_comm]
  have hper_k (k : Fin d.numDLUsers) :
      (∑ n : Fin d.numAntennas, am ^ 2 * c.dlMaxPower * eta k * ∫ ω, ‖gHat k ω n‖ ^ 2 ∂P) =
        am ^ 2 * c.dlMaxPower * (d.numAntennas : ℝ) * (eta k * gammaDL c m k) := by
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun n _ ↦
      (memLp_eval_proper 2 (by simp) (hgHat k) n).integrable_norm_pow (by norm_num),
      integral_normSq_properComplexGaussianMeasure (hgHat k) (gammaDL_nonneg c m k),
      Fintype.card_fin]; ring
  simp_rw [hper_k, ← Finset.mul_sum]

/-- Normalization equivalence: `a_m^2 \rho_d N \sum_k \eta_{mk} \gamma_{mk}^{\dl} \le \rho_d`
holds iff `a_m^2 \sum_k \eta_{mk} \gamma_{mk}^{\dl} \le 1 / N`. -/
theorem dl_ap_power_budget_iff_normalized (m : Fin d.numAPs) (am : ℝ)
    (eta : Fin d.numDLUsers → ℝ) :
    am ^ 2 * c.dlMaxPower * (d.numAntennas : ℝ) *
        (∑ k : Fin d.numDLUsers, eta k * gammaDL c m k) ≤ c.dlMaxPower ↔
      am ^ 2 * (∑ k : Fin d.numDLUsers, eta k * gammaDL c m k) ≤ 1 / (d.numAntennas : ℝ) := by
  have hN : (0 : ℝ) < (d.numAntennas : ℝ) := Nat.cast_pos.mpr d.numAntennas_pos
  have hρ : 0 < c.dlMaxPower := c.dlMaxPower_pos
  rw [le_div_iff₀ hN]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Equivalence between the per-AP power budget in `(a_m, \eta_{mk})` and the substituted
`\theta_{mk} = a_m \sqrt{\eta_{mk}}` form (`\eqref{etaa:relation}` and `\eqref{DL:power:cons}`). -/
theorem dl_power_cons_iff_theta_form (m : Fin d.numAPs) (am : ℝ)
    (eta : Fin d.numDLUsers → ℝ) (heta : ∀ k, 0 ≤ eta k) :
    let theta : Fin d.numDLUsers → ℝ := fun k ↦ am * Real.sqrt (eta k)
    (am = 0 → ∀ k, theta k = 0) ∧
      ((∑ k : Fin d.numDLUsers, gammaDL c m k * (theta k) ^ 2) ≤ 1 / (d.numAntennas : ℝ) ↔
        am ^ 2 * (∑ k : Fin d.numDLUsers, eta k * gammaDL c m k) ≤ 1 / (d.numAntennas : ℝ)) := by
  intro theta; refine ⟨fun h0 k ↦ by simp [theta, h0], ?_⟩
  rw [show (∑ k : Fin d.numDLUsers, gammaDL c m k * (theta k) ^ 2) =
    am ^ 2 * ∑ k : Fin d.numDLUsers, eta k * gammaDL c m k by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [theta, mul_pow, Real.sq_sqrt (heta k)]; ring]

end DownlinkPowerBudget

/-! ### 4. Downlink Use-and-Then-Forget Moment Derivation & Appendix A Discrepancy -/

section DownlinkDerivation

/-- Concrete stochastic coherence-block channel ensemble for downlink user `k` (Section II-B3 &
Appendix A): per-AP MMSE estimates `\hat{g}_{mk'}^{\dl}`, estimation errors `\tilde{g}_{mk}^{\dl}`,
and UL-to-DL cross-link gains `h_{k\ell}`. -/
structure DLCoherenceBlock (d : CellFreeDimensions) (c : ChannelStatistics d)
    (k : Fin d.numDLUsers) where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable space structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure `P`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  [isProb : IsProbabilityMeasure P]
  /-- MMSE downlink channel estimates `\hat{g}_{mk'}^{\dl} \in \mathbb{C}^N`. -/
  gHatDL : Fin d.numAPs → Fin d.numDLUsers → Ω → Fin d.numAntennas → ℂ
  /-- Downlink estimation errors `\tilde{g}_{mk}^{\dl} \in \mathbb{C}^N`. -/
  gTildeDL : Fin d.numAPs → Ω → Fin d.numAntennas → ℂ
  /-- UL-to-DL cross-link fading gains `h_{k\ell} \in \mathbb{C}`. -/
  hDU : Fin d.numULUsers → Ω → Fin 1 → ℂ
  /-- Marginal law `\hat{g}_{mk'}^{\dl} ~ CN(0, \gamma_{mk'}^{\dl} I_N)`. -/
  law_gHatDL : ∀ m k',
    HasLaw (gHatDL m k') (properComplexGaussianMeasure 0 ((gammaDL c m k' : ℂ) • 1)) P
  /-- Marginal law `\tilde{g}_{mk}^{\dl} ~ CN(0, (\beta_{mk}^{\dl} - \gamma_{mk}^{\dl}) I_N)`. -/
  law_gTildeDL : ∀ m, HasLaw (gTildeDL m)
    (properComplexGaussianMeasure 0 (((c.betaDL m k - gammaDL c m k : ℝ) : ℂ) • 1)) P
  /-- Marginal law `h_{k\ell} ~ CN(0, \beta_{k\ell}^{\mathtt{du}})`. -/
  law_hDU : ∀ l, HasLaw (hDU l) (properComplexGaussianMeasure 0 ((c.betaDU k l : ℂ) • 1)) P
  /-- Mutual independence across APs of all channel estimates and estimation errors at AP `m`. -/
  indep_AP : iIndepFun (fun m ω ↦ (fun k' ↦ gHatDL m k' ω, gTildeDL m ω)) P
  /-- Within AP `m`, `\hat{g}_{mk}^{\dl}` and `\tilde{g}_{mk}^{\dl}` are independent. -/
  indep_hat_tilde : ∀ m, IndepFun (gHatDL m k) (gTildeDL m) P
  /-- For `k' ≠ k`, `(\hat{g}_{mk}^{\dl}, \tilde{g}_{mk}^{\dl})` is independent of
  `\hat{g}_{mk'}^{\dl}`. -/
  indep_hat_tilde_other : ∀ m k', k' ≠ k →
    IndepFun (fun ω ↦ (gHatDL m k ω, gTildeDL m ω)) (gHatDL m k') P

attribute [local instance] DLCoherenceBlock.mΩ DLCoherenceBlock.isProb

/-- Canonical product proper-complex-Gaussian probability space instantiating `DLCoherenceBlock`
for arbitrary network dimensions and channel statistics. -/
def canonicalDLCoherenceBlock (d : CellFreeDimensions) (c : ChannelStatistics d)
    (k : Fin d.numDLUsers) : DLCoherenceBlock d c k := by
  let Vec := Fin d.numAntennas → ℂ
  let APBlock := (Fin d.numDLUsers → Vec) × Vec
  let Sample := (Fin d.numAPs → APBlock) × (Fin d.numULUsers → Fin 1 → ℂ)
  let μHat (m : Fin d.numAPs) (k' : Fin d.numDLUsers) : Measure Vec :=
    properComplexGaussianMeasure 0 ((gammaDL c m k' : ℂ) • 1)
  let μTilde (m : Fin d.numAPs) : Measure Vec :=
    properComplexGaussianMeasure 0 (((c.betaDL m k - gammaDL c m k : ℝ) : ℂ) • 1)
  let μAP (m : Fin d.numAPs) : Measure APBlock := (Measure.pi (μHat m)).prod (μTilde m)
  let μDU (l : Fin d.numULUsers) : Measure (Fin 1 → ℂ) :=
    properComplexGaussianMeasure 0 ((c.betaDU k l : ℂ) • 1)
  let P : Measure Sample := (Measure.pi μAP).prod (Measure.pi μDU)
  let toAP (m : Fin d.numAPs) (ω : Sample) : APBlock := ω.1 m
  have hmpAP (m : Fin d.numAPs) : MeasurePreserving (toAP m) P (μAP m) :=
    (measurePreserving_eval μAP m).comp MeasureTheory.measurePreserving_fst
  refine
    { Ω := Sample, P := P, gHatDL := fun m k' ω ↦ (toAP m ω).1 k'
      gTildeDL := fun m ω ↦ (toAP m ω).2, hDU := fun l ω ↦ ω.2 l
      law_gHatDL := fun m k' ↦ (hasLaw_eval_pi_measure (μHat m) k').fun_comp
        (MeasureTheory.measurePreserving_fst.hasLaw.fun_comp (hmpAP m).hasLaw)
      law_gTildeDL := fun m ↦ MeasureTheory.measurePreserving_snd.hasLaw.fun_comp (hmpAP m).hasLaw
      law_hDU := fun l ↦
        (hasLaw_eval_pi_measure μDU l).fun_comp MeasureTheory.measurePreserving_snd.hasLaw
      indep_AP := iIndepFun_of_measurePreserving MeasureTheory.measurePreserving_fst
        (fun m ↦ measurable_pi_apply m) (iIndepFun_pi fun _ ↦ aemeasurable_id)
      indep_hat_tilde := fun m ↦ indepFun_of_measurePreserving (hmpAP m)
        ((measurable_pi_apply k).comp measurable_fst) measurable_snd
        (indepFun_prod (measurable_pi_apply k) measurable_id)
      indep_hat_tilde_other := ?_ }
  intro m k' hk'
  refine indepFun_of_measurePreserving (hmpAP m)
    (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)
    ((measurable_pi_apply k').comp measurable_fst) ?_
  have h1 : HasLaw (fun p : APBlock ↦ p.1 k) (μHat m k) (μAP m) :=
    (hasLaw_eval_pi_measure (μHat m) k).fun_comp MeasureTheory.measurePreserving_fst.hasLaw
  have h2 : HasLaw (fun p : APBlock ↦ p.2) (μTilde m) (μAP m) :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have h3 : HasLaw (fun p : APBlock ↦ p.1 k') (μHat m k') (μAP m) :=
    (hasLaw_eval_pi_measure (μHat m) k').fun_comp MeasureTheory.measurePreserving_fst.hasLaw
  have hkk' : IndepFun (fun x : Fin d.numDLUsers → Vec ↦ x k) (fun x ↦ x k')
      (Measure.pi (μHat m)) := (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun (Ne.symm hk')
  have hlaw12 : HasLaw (fun p : APBlock ↦ (p.1 k, p.2)) ((μHat m k).prod (μTilde m)) (μAP m) :=
    (indepFun_iff_hasLaw_prodMk_prod h1 h2).1 (indepFun_prod (measurable_pi_apply k) measurable_id)
  have hlaw13 : HasLaw (fun p : APBlock ↦ (p.1 k, p.1 k')) ((μHat m k).prod (μHat m k')) (μAP m) :=
    ((indepFun_iff_hasLaw_prodMk_prod (hasLaw_eval_pi_measure (μHat m) k)
      (hasLaw_eval_pi_measure (μHat m) k')).1 hkk').fun_comp
      MeasureTheory.measurePreserving_fst.hasLaw
  have hlaw_13_2 : HasLaw (fun p : APBlock ↦ ((p.1 k, p.1 k'), p.2))
      (((μHat m k).prod (μHat m k')).prod (μTilde m)) (μAP m) :=
    (indepFun_iff_hasLaw_prodMk_prod hlaw13 h2).1
      (indepFun_prod ((measurable_pi_apply k).prodMk (measurable_pi_apply k')) measurable_id)
  have hmp2 : MeasurePreserving (Prod.map id Prod.swap)
      ((μHat m k).prod ((μHat m k').prod (μTilde m)))
      ((μHat m k).prod ((μTilde m).prod (μHat m k'))) :=
    (MeasurePreserving.id (μHat m k)).prod Measure.measurePreserving_swap
  exact (indepFun_iff_hasLaw_prodMk_prod hlaw12 h3).2
    (((MeasureTheory.measurePreserving_prodAssoc (μHat m k) (μTilde m) (μHat m k')).symm.comp
      (hmp2.comp (MeasureTheory.measurePreserving_prodAssoc
        (μHat m k) (μHat m k') (μTilde m)))).fun_comp_hasLaw hlaw_13_2)

/-- Every downlink coherence-block channel ensemble is inhabited by the canonical product
proper-complex-Gaussian probability space. -/
theorem dlCoherenceBlock_nonempty (d : CellFreeDimensions) (c : ChannelStatistics d)
    (k : Fin d.numDLUsers) : Nonempty (DLCoherenceBlock d c k) :=
  ⟨canonicalDLCoherenceBlock d c k⟩

/-- Desired downlink signal mean `\mathbb{DS}_k = \Xi_k(\theta)` (`\eqref{eq:DSk}`). -/
theorem dl_expected_desired_signal {d : CellFreeDimensions} {c : ChannelStatistics d}
    {k : Fin d.numDLUsers} (B : DLCoherenceBlock d c k) (x : NAFDVariables d) :
    ((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
      ∫ ω, (∑ m : Fin d.numAPs, ((x.theta m k : ℝ) : ℂ) *
        ∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
          star (B.gHatDL m k ω n)) ∂B.P = ((dlSignalStrength c x k : ℝ) : ℂ) := by
  have hm (m : Fin d.numAPs) := integral_inner_self_plus_indep (B.law_gHatDL m k)
    (B.law_gTildeDL m) (B.indep_hat_tilde m) (gammaDL_nonneg c m k)
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hm m).1.const_mul _]
  simp_rw [show ∀ m, ∫ ω, ((x.theta m k : ℝ) : ℂ) * ∑ n, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
      star (B.gHatDL m k ω n) ∂B.P = ((x.theta m k * (d.numAntennas : ℝ) * gammaDL c m k : ℝ) : ℂ)
    from fun m ↦ by rw [integral_const_mul, (hm m).2, Fintype.card_fin]; push_cast; ring]
  rw [dlSignalStrength_def]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Beamforming gain uncertainty second moment
`\mathbb{E}\{|\mathbb{BU}_k|^2\} = \rho_d N \sum_m \theta_{mk}^2 \beta_{mk}^{\dl} \gamma_{mk}^{\dl}`
(`\eqref{eq:EBUk}`). -/
theorem dl_beamforming_uncertainty_moment {d : CellFreeDimensions} {c : ChannelStatistics d}
    {k : Fin d.numDLUsers} (B : DLCoherenceBlock d c k) (x : NAFDVariables d) :
    ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
        (∑ m : Fin d.numAPs, ((x.theta m k : ℝ) : ℂ) *
          ((∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
              star (B.gHatDL m k ω n)) - ((d.numAntennas : ℝ) * gammaDL c m k : ℂ)))‖ ^ 2 ∂B.P =
      c.dlMaxPower * (d.numAntennas : ℝ) *
        ∑ m : Fin d.numAPs, (x.theta m k) ^ 2 * c.betaDL m k * gammaDL c m k := by
  let X (m : Fin d.numAPs) (ω : B.Ω) : ℂ := ((x.theta m k : ℝ) : ℂ) *
    ((∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
        star (B.gHatDL m k ω n)) - ((d.numAntennas : ℝ) * gammaDL c m k : ℂ))
  have hmemX (m : Fin d.numAPs) : MemLp (X m) 2 B.P := by
    have h12 : MemLp (fun ω ↦ (∑ n, B.gHatDL m k ω n * star (B.gHatDL m k ω n)) +
        ∑ n, B.gTildeDL m ω n * star (B.gHatDL m k ω n)) 2 B.P :=
      (memLp_two_inner_proper (B.law_gHatDL m k) (B.law_gHatDL m k)).add
        (memLp_two_inner_proper (B.law_gTildeDL m) (B.law_gHatDL m k))
    have heq : (fun ω ↦ ∑ n, (B.gHatDL m k ω n + B.gTildeDL m ω n) * star (B.gHatDL m k ω n)) =
        fun ω ↦ (∑ n, B.gHatDL m k ω n * star (B.gHatDL m k ω n)) +
          ∑ n, B.gTildeDL m ω n * star (B.gHatDL m k ω n) :=
      funext fun _ ↦ by simp_rw [add_mul, Finset.sum_add_distrib]
    have hsub : MemLp (fun ω ↦ (∑ n, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
        star (B.gHatDL m k ω n)) - ((d.numAntennas : ℝ) * gammaDL c m k : ℂ)) 2 B.P :=
      (heq ▸ h12).sub (memLp_const _)
    exact hsub.const_mul _
  have hmeanX (m : Fin d.numAPs) : ∫ ω, X m ω ∂B.P = 0 := by
    have hm := integral_inner_self_plus_indep (B.law_gHatDL m k) (B.law_gTildeDL m)
      (B.indep_hat_tilde m) (gammaDL_nonneg c m k)
    simp only [X]; rw [integral_const_mul, integral_sub hm.1 (integrable_const _), hm.2,
      integral_const, probReal_univ, one_smul, Fintype.card_fin, sub_self, mul_zero]
  have hindX (m₁ m₂ : Fin d.numAPs) (hm : m₁ ≠ m₂) : IndepFun (X m₁) (X m₂) B.P :=
    (B.indep_AP.indepFun hm).comp
      (φ := fun p : (Fin d.numDLUsers → Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ) ↦
        ((x.theta m₁ k : ℝ) : ℂ) * ((∑ n, (p.1 k n + p.2 n) * star (p.1 k n)) -
          ((d.numAntennas : ℝ) * gammaDL c m₁ k : ℂ)))
      (ψ := fun p : (Fin d.numDLUsers → Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ) ↦
        ((x.theta m₂ k : ℝ) : ℂ) * ((∑ n, (p.1 k n + p.2 n) * star (p.1 k n)) -
          ((d.numAntennas : ℝ) * gammaDL c m₂ k : ℂ)))
      (measurable_const.mul ((Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop).sub
        measurable_const))
      (measurable_const.mul ((Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop).sub
        measurable_const))
  change ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 ∂B.P = _
  simp_rw [show ∀ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 =
    c.dlMaxPower * ‖∑ m, X m ω‖ ^ 2 from fun ω ↦ by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt c.dlMaxPower_pos.le]]
  rw [integral_const_mul, integral_normSq_sum_of_indep_zero_mean hmemX hmeanX hindX]
  have hper (m : Fin d.numAPs) : ∫ ω, ‖X m ω‖ ^ 2 ∂B.P =
      (d.numAntennas : ℝ) * ((x.theta m k) ^ 2 * c.betaDL m k * gammaDL c m k) := by
    simp_rw [show ∀ ω, ‖X m ω‖ ^ 2 = (x.theta m k) ^ 2 *
      ‖(∑ n, (B.gHatDL m k ω n + B.gTildeDL m ω n) * star (B.gHatDL m k ω n)) -
        ((d.numAntennas : ℝ) * gammaDL c m k : ℂ)‖ ^ 2 from fun ω ↦ by
          simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    rw [integral_const_mul]
    have hm := integral_normSq_centered_self_plus_indep (B.law_gHatDL m k) (B.law_gTildeDL m)
      (B.indep_hat_tilde m) (gammaDL_nonneg c m k) (gammaDL_le_betaDL c m k)
    simp only [Fintype.card_fin] at hm; rw [hm]; ring
  simp_rw [hper, ← Finset.mul_sum]; ring

/-- Multi-user downlink interference second moment for `k' ≠ k`:
`\mathbb{E}\{|\mathbb{DI}_{kk'}|^2\} =
\rho_d N \sum_m \theta_{mk'}^2 \beta_{mk}^{\dl} \gamma_{mk'}^{\dl}`
(sharp repair of Appendix A `\eqref{eq:EDIkkp}`). -/
theorem dl_interuser_interference_moment {d : CellFreeDimensions} {c : ChannelStatistics d}
    {k : Fin d.numDLUsers} (B : DLCoherenceBlock d c k) (x : NAFDVariables d)
    {k' : Fin d.numDLUsers} (hk' : k' ≠ k) :
    ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
        ∑ m : Fin d.numAPs, ((x.theta m k' : ℝ) : ℂ) *
          ∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
            star (B.gHatDL m k' ω n)‖ ^ 2 ∂B.P =
      appendixDIExpectationRepaired d c x k k' := by
  let G (m : Fin d.numAPs) (ω : B.Ω) : Fin d.numAntennas → ℂ := B.gHatDL m k ω + B.gTildeDL m ω
  have hG (m : Fin d.numAPs) :
      HasLaw (G m) (properComplexGaussianMeasure 0 ((c.betaDL m k : ℂ) • 1)) B.P := by
    simpa only [G, add_sub_cancel] using hasLaw_add_proper_isotropic (B.indep_hat_tilde m)
      (B.law_gHatDL m k) (B.law_gTildeDL m) (gammaDL_nonneg c m k)
      (sub_nonneg.mpr (gammaDL_le_betaDL c m k))
  have hG_ind (m : Fin d.numAPs) : IndepFun (G m) (B.gHatDL m k') B.P :=
    (B.indep_hat_tilde_other m k' hk').comp
      (φ := fun p : (Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ) ↦ p.1 + p.2)
      (ψ := id) (by fun_prop) measurable_id
  let X (m : Fin d.numAPs) (ω : B.Ω) : ℂ :=
    ((x.theta m k' : ℝ) : ℂ) * ∑ n : Fin d.numAntennas, G m ω n * star (B.gHatDL m k' ω n)
  have hmemX (m : Fin d.numAPs) : MemLp (X m) 2 B.P :=
    (memLp_two_inner_proper (hG m) (B.law_gHatDL m k')).const_mul _
  have hmeanX (m : Fin d.numAPs) : ∫ ω, X m ω ∂B.P = 0 := by
    simp only [X]; rw [integral_const_mul,
      integral_inner_properComplexGaussianMeasure_of_indep (hG_ind m) (hG m) (B.law_gHatDL m k'),
      mul_zero]
  have hindX (m₁ m₂ : Fin d.numAPs) (hm : m₁ ≠ m₂) : IndepFun (X m₁) (X m₂) B.P :=
    (B.indep_AP.indepFun hm).comp
      (φ := fun p : (Fin d.numDLUsers → Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ) ↦
        ((x.theta m₁ k' : ℝ) : ℂ) * ∑ n, (p.1 k n + p.2 n) * star (p.1 k' n))
      (ψ := fun p : (Fin d.numDLUsers → Fin d.numAntennas → ℂ) × (Fin d.numAntennas → ℂ) ↦
        ((x.theta m₂ k' : ℝ) : ℂ) * ∑ n, (p.1 k n + p.2 n) * star (p.1 k' n))
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop))
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦ by fun_prop))
  change ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 ∂B.P = _
  simp_rw [show ∀ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) * ∑ m, X m ω‖ ^ 2 =
    c.dlMaxPower * ‖∑ m, X m ω‖ ^ 2 from fun ω ↦ by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt c.dlMaxPower_pos.le]]
  rw [integral_const_mul, integral_normSq_sum_of_indep_zero_mean hmemX hmeanX hindX,
    appendixDIExpectationRepaired_def]
  have hper (m : Fin d.numAPs) : ∫ ω, ‖X m ω‖ ^ 2 ∂B.P =
      (d.numAntennas : ℝ) * ((x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') := by
    simp_rw [show ∀ ω, ‖X m ω‖ ^ 2 = (x.theta m k') ^ 2 *
      ‖∑ n, G m ω n * star (B.gHatDL m k' ω n)‖ ^ 2 from fun ω ↦ by
        simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    rw [integral_const_mul,
      integral_normSq_inner_properComplexGaussianMeasure_of_indep (hG_ind m) (hG m)
        (c.betaDL_nonneg m k) (B.law_gHatDL m k') (gammaDL_nonneg c m k'), Fintype.card_fin]; ring
  simp_rw [hper, ← Finset.mul_sum]; ring

/-- UL-to-DL cross-link interference second moment
`\mathbb{E}\{|\mathbb{UI}_\ell|^2\} = \rho_u \varsigma_\ell \beta_{k\ell}^{\mathtt{du}}`
(`\eqref{eq:EDIkkp}`). -/
theorem dl_crosslink_interference_moment {d : CellFreeDimensions} {c : ChannelStatistics d}
    {k : Fin d.numDLUsers} (B : DLCoherenceBlock d c k) (x : NAFDVariables d)
    (l : Fin d.numULUsers) (hvar : 0 ≤ x.varsigma l) :
    ∫ ω, ‖B.hDU l ω 0 * ((Real.sqrt (c.ulMaxPower * x.varsigma l) : ℝ) : ℂ)‖ ^ 2 ∂B.P =
      c.ulMaxPower * x.varsigma l * c.betaDU k l := by
  simp_rw [show ∀ ω, ‖B.hDU l ω 0 * ((Real.sqrt (c.ulMaxPower * x.varsigma l) : ℝ) : ℂ)‖ ^ 2 =
    (c.ulMaxPower * x.varsigma l) * (∑ n : Fin 1, ‖B.hDU l ω n‖ ^ 2) from fun ω ↦ by
      simp only [Fin.sum_univ_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (mul_nonneg c.ulMaxPower_pos.le hvar), mul_comm]]
  rw [integral_const_mul,
    integral_normSq_properComplexGaussianMeasure (B.law_hDU l) (c.betaDU_nonneg k l),
    Fintype.card_fin, Nat.cast_one, one_mul]

/-- Downlink use-and-then-forget SINR identity recovering `dlSINR c x k`
(`\eqref{eq:DL:SE}` and `\eqref{eq:Sdlk1}`). -/
theorem dl_use_and_forget_sinr_eq {d : CellFreeDimensions} {c : ChannelStatistics d}
    {k : Fin d.numDLUsers} (B : DLCoherenceBlock d c k) (x : NAFDVariables d)
    (hvar : ∀ l, 0 ≤ x.varsigma l) :
    let ds : ℂ := ((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
      ∫ ω, (∑ m : Fin d.numAPs, ((x.theta m k : ℝ) : ℂ) *
        ∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
          star (B.gHatDL m k ω n)) ∂B.P
    let bu : ℝ := ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
      (∑ m : Fin d.numAPs, ((x.theta m k : ℝ) : ℂ) *
        ((∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
            star (B.gHatDL m k ω n)) - ((d.numAntennas : ℝ) * gammaDL c m k : ℂ)))‖ ^ 2 ∂B.P
    let di (k' : Fin d.numDLUsers) : ℝ := ∫ ω, ‖((Real.sqrt c.dlMaxPower : ℝ) : ℂ) *
      ∑ m : Fin d.numAPs, ((x.theta m k' : ℝ) : ℂ) *
        ∑ n : Fin d.numAntennas, (B.gHatDL m k ω n + B.gTildeDL m ω n) *
          star (B.gHatDL m k' ω n)‖ ^ 2 ∂B.P
    let ui (l : Fin d.numULUsers) : ℝ :=
      ∫ ω, ‖B.hDU l ω 0 * ((Real.sqrt (c.ulMaxPower * x.varsigma l) : ℝ) : ℂ)‖ ^ 2 ∂B.P
    ‖ds‖ ^ 2 / (bu + (∑ k' ∈ Finset.univ.erase k, di k') + (∑ l : Fin d.numULUsers, ui l) + 1) =
      dlSINR c x k := by
  intro ds bu di ui
  have hds : ‖ds‖ ^ 2 = (dlSignalStrength c x k) ^ 2 := by
    dsimp only [ds]
    rw [dl_expected_desired_signal B x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbu : bu = appendixDIExpectationRepaired d c x k k := by
    rw [appendixDIExpectationRepaired_def]; exact dl_beamforming_uncertainty_moment B x
  have hdi : ∑ k' ∈ Finset.univ.erase k, di k' =
      ∑ k' ∈ Finset.univ.erase k, appendixDIExpectationRepaired d c x k k' :=
    Finset.sum_congr rfl fun k' hk' ↦
      dl_interuser_interference_moment B x (Finset.mem_erase.mp hk').1
  have hcomb : bu + ∑ k' ∈ Finset.univ.erase k, di k' = c.dlMaxPower * (d.numAntennas : ℝ) *
      ∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' := by
    rw [hbu, hdi, Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp_rw [appendixDIExpectationRepaired_def, ← Finset.mul_sum]
  have hui : ∑ l, ui l = c.ulMaxPower * ∑ l, x.varsigma l * c.betaDU k l := by
    dsimp only [ui]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [dl_crosslink_interference_moment B x l (hvar l)]; ring
  rw [dlSINR_def, dlInterferencePlusNoise_def, hds, hcomb, hui]

/-- Counterexample to the printed Appendix A formula `\eqref{eq:EDIkkp}` on a concrete feasible
2-DL-user NAFD network satisfying all standing assumptions. -/
theorem exists_appendixDIExpectationPrinted_ne_repaired :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (x : NAFDVariables d)
      (k k' : Fin d.numDLUsers),
      k' ≠ k ∧ IsBinaryMode x ∧ IsFeasibleBase c x ∧
      appendixDIExpectationPrinted d c x k k' ≠ appendixDIExpectationRepaired d c x k k' := by
  let d : CellFreeDimensions :=
    { numAPs := 1, numDLUsers := 2, numULUsers := 1, numAntennas := 1, coherenceLen := 4
      pilotLen := 3, bandwidth := 1, noiseVar := 1, numAPs_pos := by omega
      numDLUsers_pos := by omega, numULUsers_pos := by omega, numAntennas_pos := by omega
      pilotLen_pos := by omega, pilotLen_lt_coherenceLen := by omega
      pilotLen_ge_users := by omega, bandwidth_pos := by norm_num, noiseVar_pos := by norm_num }
  let c : ChannelStatistics d :=
    { pilotPower := 1, dlMaxPower := 1, ulMaxPower := 1, betaDL := fun _ _ ↦ 1
      betaUL := fun _ _ ↦ 1, betaDU := fun _ _ ↦ 1, betaAP := fun _ _ ↦ 0
      pilotPower_pos := by norm_num, dlMaxPower_pos := by norm_num, ulMaxPower_pos := by norm_num
      betaDL_nonneg := fun _ _ ↦ by norm_num, betaUL_nonneg := fun _ _ ↦ by norm_num
      betaDU_nonneg := fun _ _ ↦ by norm_num, betaAP_nonneg := fun _ _ ↦ by norm_num
      betaAP_diag := fun _ ↦ rfl }
  let x : NAFDVariables d :=
    { a := fun _ ↦ 1, b := fun _ ↦ 0, theta := fun _ j ↦ if j = 0 then 1 else 0
      varsigma := fun _ ↦ 0, alpha := fun _ _ ↦ 0 }
  have h10 : (1 : Fin d.numDLUsers) ≠ 0 := by decide
  refine ⟨d, c, x, 0, 1, h10, (isBinaryMode_iff x).mpr fun _ ↦ ⟨Or.inr rfl, Or.inl rfl⟩,
    (isFeasibleBase_iff c x).mpr ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num [x], fun _ j ↦ by by_cases hj : j = 0 <;> simp [x, hj],
      fun _ h ↦ by norm_num [x] at h,
      fun _ ↦ by simp only [Fin.sum_univ_two, gammaDL_def, d, c, x, h10, reduceIte]; norm_num,
      fun _ ↦ by norm_num [x], fun _ _ ↦ by norm_num [x]⟩
  · simp only [appendixDIExpectationPrinted_def, appendixDIExpectationRepaired_def,
      Fin.sum_univ_one, gammaDL_def, d, c, x, h10, reduceIte]; norm_num

end DownlinkDerivation

end

end Papers.arxiv_2304_07161
