module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Papers.arxiv_2307_06537.BackwardForward
public import Papers.arxiv_2307_06537.SpectralSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Lyapunov–Perron Integrals and Theorem `Thm_BF`

This module formalizes the convergence, smoothness, forced homological equation, and unforced
closed-form spectral expansion of the Lyapunov–Perron integral from Section 3.2
(`Eq_h1_withforcing`, `Thm_BF`, `Eq_homoligical`, `Eq_PB_limit`, `Eq_LP_integral`) of
M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing Manifolds for Anticipating
Tipping Points and Higher-order Critical Transitions* (`arXiv:2307.06537v2`, compiled from
`OPM_transitions_arXiv_v2.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_06537.thm_bf_integrableOn_and_tendsto`
- `Papers.arxiv_2307_06537.thm_bf_integrableOn_and_tendsto_of_le_two`
- `Papers.arxiv_2307_06537.thm_bf_integrableOn_and_tendsto_of_zero_coarse_forcing`
- `Papers.arxiv_2307_06537.contDiff_lyapunovPerronIntegral_comp_coarseProj`
- `Papers.arxiv_2307_06537.thm_bf_homological_eq`
- `Papers.arxiv_2307_06537.thm_bf_homological_eq_within`
- `Papers.arxiv_2307_06537.lyapunovPerronIntegralUnforced_eq_sum`

## Source correspondence

Corresponds to Section 3.2 (lines 385–421) in `OPM_transitions_arXiv_v2.tex`
(`arXiv:2307.06537v2`), proved under standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2307_06537/README.md` (`## Formalization Notes`) for verified boundary
discrepancies in Theorem `Thm_BF` (`OPM_transitions_arXiv_v2.tex`, lines 397–421).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_06537

open scoped InnerProductSpace Topology ContDiff Nat
open MeasureTheory NormedSpace Set Filter

/-! ### Convergence, Well-Definedness, Smoothness, and Homological Equation -/

section TheoremBF

/-- Polynomial times complex exponential `(s : ℂ)^m * exp (a * s)` is integrable on `(-∞, 0]`
whenever `0 < Re a`. -/
private theorem integrableOn_pow_mul_exp_Iic (m : ℕ) {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ m * Complex.exp (a * (s : ℂ))) (Iic (0 : ℝ)) := by
  have hhalf : 0 < a.re / 2 := half_pos ha
  have hdom : IntegrableOn (fun s : ℝ ↦
      ((m ! : ℝ) * (2 / a.re) ^ m) * Real.exp ((a.re / 2) * s)) (Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_Iic hhalf 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.pow m).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hpow := Real.pow_div_factorial_le_exp ((a.re / 2) * (-s))
      (mul_nonneg hhalf.le (neg_nonneg.2 hs)) m
    have hmul_pow :
        |s| ^ m ≤ (m ! : ℝ) * (2 / a.re) ^ m * Real.exp ((a.re / 2) * (-s)) := by
      rw [abs_of_nonpos hs]
      have h1 : (a.re / 2) ^ m * (-s) ^ m ≤ (m ! : ℝ) * Real.exp ((a.re / 2) * (-s)) := by
        rw [← mul_pow, mul_comm (m ! : ℝ)]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < (m ! : ℝ))).1 hpow
      have hinv : (2 / a.re) ^ m * (a.re / 2) ^ m = 1 := by
        rw [← mul_pow, show (2 / a.re) * (a.re / 2) = 1 by field_simp [ha.ne'], one_pow]
      calc (-s) ^ m = (2 / a.re) ^ m * ((a.re / 2) ^ m * (-s) ^ m) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ (2 / a.re) ^ m * ((m ! : ℝ) * Real.exp ((a.re / 2) * (-s))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (m ! : ℝ) * (2 / a.re) ^ m * Real.exp ((a.re / 2) * (-s)) := by ring
    have hnorm :
        ‖(s : ℂ) ^ m * Complex.exp (a * (s : ℂ))‖ = |s| ^ m * Real.exp (a.re * s) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm]
    calc |s| ^ m * Real.exp (a.re * s)
        ≤ ((m ! : ℝ) * (2 / a.re) ^ m * Real.exp ((a.re / 2) * (-s))) *
            Real.exp (a.re * s) :=
          mul_le_mul_of_nonneg_right hmul_pow (Real.exp_pos _).le
      _ = ((m ! : ℝ) * (2 / a.re) ^ m) * Real.exp ((a.re / 2) * s) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A product of affine functions of `s` times `exp (a * s)` is integrable on `(-∞, 0]` whenever
`0 < Re a`. -/
private theorem integrableOn_prod_affine_mul_exp_Iic {ι : Type*} (T : Finset ι)
    (c1 c0 : ι → ℂ) {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn
      (fun s : ℝ ↦ (∏ p ∈ T, (c1 p * (s : ℂ) + c0 p)) * Complex.exp (a * (s : ℂ)))
      (Iic (0 : ℝ)) := by
  classical
  have hexp : ∀ s : ℝ,
      (∏ p ∈ T, (c1 p * (s : ℂ) + c0 p)) * Complex.exp (a * (s : ℂ)) =
        ∑ U ∈ T.powerset, ((∏ p ∈ U, c1 p) * (∏ p ∈ T \ U, c0 p)) *
          ((s : ℂ) ^ U.card * Complex.exp (a * (s : ℂ))) := fun s ↦ by
    rw [Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
  simp_rw [hexp]
  exact integrable_finsetSum T.powerset fun U _ ↦
    (integrableOn_pow_mul_exp_Iic U.card ha).const_mul _

/-- Helper identity combining modewise exponentials in `bfIntegrand_mode_expansion` and the
unforced expansion. -/
private lemma cexp_neg_mul_mul_exp_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ) (μ : ℂ) (s : ℝ) :
    Complex.exp (((-s : ℝ) : ℂ) * μ) * Complex.exp (∑ p ∈ S, (s : ℂ) * f p) =
      Complex.exp (((∑ p ∈ S, f p) - μ) * (s : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; rw [← Finset.mul_sum]; push_cast; ring

/-- Expansion of the Lyapunov–Perron integrand into a finite sum of modewise terms for
`X ∈ range Π_c`. -/
private lemma bfIntegrand_mode_expansion {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) (s : ℝ) :
    opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) (-s)
        (smallPolyMap Gk e eStar mc
          (bfBackwardSolConst ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            (spectralCoarseProj e eStar mc F) X s) +
          spectralSmallProj e eStar mc F) =
      (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∑ tuple ∈ Fintype.piFinset (fun _ : Fin k ↦
            Finset.univ.filter (fun j : Fin N ↦ j.val < mc)),
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (interactionCoeff Gk e eStar tuple n *
              (∏ p ∈ S, if lam (tuple p) = 0 then inner ℂ (eStar (tuple p)) X
                else inner ℂ (eStar (tuple p)) X +
                  inner ℂ (eStar (tuple p)) F / lam (tuple p))) *
              ((∏ p ∈ Finset.univ \ S,
                  ((if lam (tuple p) = 0 then inner ℂ (eStar (tuple p)) F else 0) * (s : ℂ) +
                    if lam (tuple p) = 0 then 0
                    else -(inner ℂ (eStar (tuple p)) F / lam (tuple p)))) *
                Complex.exp (((∑ p ∈ S, lam (tuple p)) - lam n) * (s : ℂ)))) • e n) +
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (Complex.exp ((-lam n) * (s : ℂ)) * inner ℂ (eStar n) F) • e n := by
  let coarseIdx := Finset.univ.filter (fun j : Fin N ↦ j.val < mc)
  let α : Fin N → ℂ := fun j ↦
    if lam j = 0 then inner ℂ (eStar j) X
    else inner ℂ (eStar j) X + inner ℂ (eStar j) F / lam j
  let b1 : Fin N → ℂ := fun j ↦ if lam j = 0 then inner ℂ (eStar j) F else 0
  let b0 : Fin N → ℂ := fun j ↦ if lam j = 0 then 0 else -(inner ℂ (eStar j) F / lam j)
  rw [smallLinearOp_def, coarseLinearOp_def, smallPolyMap_apply, map_add,
    opExp_smallOp_apply_smallProj hA mc (-s) F]
  congr 1
  · rw [opExp_smallOp_apply_smallProj hA mc (-s)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    have hcoeff_split : ∀ j : Fin N,
        Complex.exp ((s : ℂ) * lam j) * inner ℂ (eStar j) X +
          (if lam j = 0 then (s : ℂ) else (Complex.exp ((s : ℂ) * lam j) - 1) / lam j) *
            inner ℂ (eStar j) F =
        α j * Complex.exp ((s : ℂ) * lam j) + (b1 j * (s : ℂ) + b0 j) := fun j ↦ by
      by_cases hj : lam j = 0
      · simp [α, b1, b0, hj]; ring
      · simp only [α, b1, b0, hj, ↓reduceIte]; field_simp [hj]; ring
    have hp' :
        bfBackwardSolConst (((spectralCoarseProj e eStar mc).comp A).restrictScalars ℝ)
          (spectralCoarseProj e eStar mc F) X s =
        ∑ j ∈ coarseIdx,
          (α j * Complex.exp ((s : ℂ) * lam j) + (b1 j * (s : ℂ) + b0 j)) • e j := by
      rw [bfBackwardSolConst_mode_expansion hA mc F X hX s]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_split j]
    rw [hp']
    have hmulti := Gk.toMultilinearMap.map_sum_finset
      (g := fun (_ : Fin k) (j : Fin N) ↦
        (α j * Complex.exp ((s : ℂ) * lam j) + (b1 j * (s : ℂ) + b0 j)) • e j)
      (A := fun _ : Fin k ↦ coarseIdx)
    simp only [ContinuousMultilinearMap.coe_coe,
      ContinuousMultilinearMap.map_smul_univ] at hmulti
    rw [hmulti, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tuple _ ↦ ?_
    rw [inner_smul_right, ← interactionCoeff_def, Finset.prod_add, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum,
      ← cexp_neg_mul_mul_exp_sum S (fun p ↦ lam (tuple p)) (lam n) s]
    ring
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 3; push_cast; ring

/-- Integrability of an individual `(n, tuple, S)` summand from `bfIntegrand_mode_expansion`. -/
private lemma integrableOn_bfIntegrand_summand {N k : ℕ} {mc : ℕ} {lam : Fin N → ℂ}
    {Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N))}
    {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hNR : SatisfiesSubsetNonResonance mc lam Gk e eStar) (c1 c0 : Fin N → ℂ)
    {n : Fin N} (hn : n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val))
    {tuple : Fin k → Fin N}
    (htuple : tuple ∈ Fintype.piFinset (fun _ : Fin k ↦
      Finset.univ.filter (fun j : Fin N ↦ j.val < mc)))
    (S : Finset (Fin k)) (coeff : ℂ) :
    IntegrableOn (fun s : ℝ ↦
      (interactionCoeff Gk e eStar tuple n * coeff) *
        ((∏ p ∈ Finset.univ \ S, (c1 (tuple p) * (s : ℂ) + c0 (tuple p))) *
          Complex.exp (((∑ p ∈ S, lam (tuple p)) - lam n) * (s : ℂ))))
      (Iic (0 : ℝ)) := by
  by_cases hG : interactionCoeff Gk e eStar tuple n = 0
  · simp [hG]
  · have hj : ∀ p : Fin k, (tuple p).val < mc := fun p ↦
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 htuple p)).2
    rw [satisfiesSubsetNonResonance_def] at hNR
    have ha : 0 < ((∑ p ∈ S, lam (tuple p)) - lam n).re := by
      have hlt := hNR tuple n S hj (Finset.mem_filter.1 hn).2 hG
      simp only [Complex.sub_re] at hlt ⊢; linarith
    exact (integrableOn_prod_affine_mul_exp_Iic (Finset.univ \ S)
      (fun p ↦ c1 (tuple p)) (fun p ↦ c0 (tuple p)) ha).const_mul _

/-- Integrability of a single small-scale constant-forcing exponential term on `(-∞, 0]`. -/
private lemma integrableOn_forcing_term {N : ℕ} {lam : Fin N → ℂ} {mc : ℕ}
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (e eStar : Fin N → EuclideanSpace ℂ (Fin N)) (F : EuclideanSpace ℂ (Fin N))
    {n : Fin N} (hn : n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val)) :
    IntegrableOn
      (fun s : ℝ ↦ (Complex.exp ((-lam n) * (s : ℂ)) * inner ℂ (eStar n) F) • e n)
      (Iic (0 : ℝ)) := by
  have ha : 0 < (-lam n).re := by
    simp only [Complex.neg_re, neg_pos]; exact hstable n (Finset.mem_filter.1 hn).2
  exact ((integrableOn_exp_mul_complex_Iic ha 0).mul_const _).smul_const (e n)

/-- Package integrability on `(-∞, 0]` into convergence of `bfForwardSol` at `t = 0` to
`lyapunovPerronIntegral`. -/
private lemma bf_integrable_and_tendsto_of_integrableOn {Hc Hs : Type*}
    [NormedAddCommGroup Hc] [NormedSpace ℝ Hc]
    [NormedAddCommGroup Hs] [NormedSpace ℝ Hs]
    (Ac : Hc →L[ℝ] Hc) (As : Hs →L[ℝ] Hs) (Gs : Hc → Hs) (Fc : Hc) (Fs : Hs) (X : Hc)
    (hint : IntegrableOn
      (fun s : ℝ ↦ opExp As (-s) (Gs (bfBackwardSolConst Ac Fc X s) + Fs)) (Iic (0 : ℝ))) :
    IntegrableOn
      (fun s : ℝ ↦ opExp As (-s) (Gs (bfBackwardSolConst Ac Fc X s) + Fs)) (Iic (0 : ℝ)) ∧
    Tendsto
      (fun τ : ℝ ↦ bfForwardSol Ac As Gs (fun _ ↦ Fc) (fun _ ↦ Fs) τ X 0)
      atTop (𝓝 (lyapunovPerronIntegral Ac As Gs Fc Fs X)) := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (b := (0 : ℝ)) hint
    Filter.tendsto_neg_atTop_atBot
  exact ⟨hint, by
    simpa only [bfForwardSol_apply, zero_sub, lyapunovPerronIntegral_apply,
      bfBackwardSolConst_def] using hlim⟩

/-- Under a biorthogonal eigenbasis, small-scale stability, and subset non-resonance, for every
coarse vector in the range of the coarse spectral projector, the forced Lyapunov–Perron integrand
is integrable on `(-∞, 0]` and the backward–forward solution at `t = 0` converges to
`lyapunovPerronIntegral` as `τ → ∞`. -/
theorem thm_bf_integrableOn_and_tendsto {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesSubsetNonResonance mc lam Gk e eStar)
    (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    IntegrableOn
      (fun s : ℝ ↦ opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) (-s)
        (smallPolyMap Gk e eStar mc
          (bfBackwardSolConst ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            (spectralCoarseProj e eStar mc F) X s) +
          spectralSmallProj e eStar mc F))
      (Iic (0 : ℝ)) ∧
    Tendsto
      (fun τ : ℝ ↦ bfForwardSol
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (fun _ ↦ spectralCoarseProj e eStar mc F)
        (fun _ ↦ spectralSmallProj e eStar mc F) τ X 0)
      atTop
      (𝓝 (lyapunovPerronIntegral
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F) X)) ∧
    Tendsto
      (fun τ : ℝ ↦ ‖bfForwardSol
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (fun _ ↦ spectralCoarseProj e eStar mc F)
        (fun _ ↦ spectralSmallProj e eStar mc F) τ X 0 -
        lyapunovPerronIntegral
          ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
          ((smallLinearOp A e eStar mc).restrictScalars ℝ)
          (smallPolyMap Gk e eStar mc)
          (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F) X‖)
      atTop (𝓝 0) := by
  have ⟨hint, htend⟩ := bf_integrable_and_tendsto_of_integrableOn
    ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
    ((smallLinearOp A e eStar mc).restrictScalars ℝ)
    (smallPolyMap Gk e eStar mc)
    (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F) X (by
      let b1 : Fin N → ℂ := fun j ↦ if lam j = 0 then inner ℂ (eStar j) F else 0
      let b0 : Fin N → ℂ := fun j ↦ if lam j = 0 then 0 else -(inner ℂ (eStar j) F / lam j)
      simp_rw [bfIntegrand_mode_expansion hA mc Gk F X hX]
      refine Integrable.add ?_ (integrable_finsetSum _ fun n hn ↦
        integrableOn_forcing_term hstable e eStar F hn)
      refine integrable_finsetSum _ fun n hn ↦ Integrable.smul_const ?_ (e n)
      refine integrable_finsetSum _ fun tuple htuple ↦ integrable_finsetSum _ fun S _ ↦ ?_
      exact integrableOn_bfIntegrand_summand hNR b1 b0 hn htuple S _)
  exact ⟨hint, htend, tendsto_iff_norm_sub_tendsto_zero.1 htend⟩

/-- For polynomial degree `k ≤ 2`, integrability of the forced Lyapunov–Perron integrand and
convergence of the backward–forward solution follow from ordinary non-resonance, small-scale
stability, and spectral separation between coarse and small eigenvalues. -/
theorem thm_bf_integrableOn_and_tendsto_of_le_two {N k : ℕ} (hk : k ≤ 2)
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hsep : ∀ j n : Fin N, j.val < mc → mc ≤ n.val → (lam n).re < (lam j).re)
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    IntegrableOn
      (fun s : ℝ ↦ opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) (-s)
        (smallPolyMap Gk e eStar mc
          (bfBackwardSolConst ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            (spectralCoarseProj e eStar mc F) X s) +
          spectralSmallProj e eStar mc F))
      (Iic (0 : ℝ)) ∧
    Tendsto
      (fun τ : ℝ ↦ bfForwardSol
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (fun _ ↦ spectralCoarseProj e eStar mc F)
        (fun _ ↦ spectralSmallProj e eStar mc F) τ X 0)
      atTop
      (𝓝 (lyapunovPerronIntegral
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F) X)) :=
  let h := thm_bf_integrableOn_and_tendsto hA mc Gk hstable
    (satisfiesSubsetNonResonance_of_le_two hk hstable hsep hNR) F X hX
  ⟨h.1, h.2.1⟩

/-- When the coarse forcing vanishes (`Π_c F = 0`), integrability of the Lyapunov–Perron integrand
and convergence of the backward–forward solution hold for every polynomial degree under ordinary
non-resonance and small-scale stability. -/
theorem thm_bf_integrableOn_and_tendsto_of_zero_coarse_forcing {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (F X : EuclideanSpace ℂ (Fin N)) (hFc : spectralCoarseProj e eStar mc F = 0)
    (hX : spectralCoarseProj e eStar mc X = X) :
    IntegrableOn
      (fun s : ℝ ↦ opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) (-s)
        (smallPolyMap Gk e eStar mc
          (bfBackwardSolConst ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
            (spectralCoarseProj e eStar mc F) X s) +
          spectralSmallProj e eStar mc F))
      (Iic (0 : ℝ)) ∧
    Tendsto
      (fun τ : ℝ ↦ bfForwardSol
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (fun _ ↦ spectralCoarseProj e eStar mc F)
        (fun _ ↦ spectralSmallProj e eStar mc F) τ X 0)
      atTop
      (𝓝 (lyapunovPerronIntegral
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ)
        (smallPolyMap Gk e eStar mc)
        (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F) X)) := by
  have hFcoord : ∀ j : Fin N, j.val < mc → inner ℂ (eStar j) F = 0 := fun j hj ↦ by
    have h := inner_eStar_spectralCoarseProj hA mc j F
    rw [hFc, inner_zero_right, ite_eq_left_iff.mpr fun hc ↦ (hc hj).elim] at h
    exact h.symm
  refine bf_integrable_and_tendsto_of_integrableOn _ _ _ _ _ X ?_
  simp_rw [bfIntegrand_mode_expansion hA mc Gk F X hX]
  refine Integrable.add ?_ (integrable_finsetSum _ fun n hn ↦
    integrableOn_forcing_term hstable e eStar F hn)
  refine integrable_finsetSum _ fun n hn ↦ Integrable.smul_const ?_ (e n)
  refine integrable_finsetSum _ fun tuple htuple ↦ integrable_finsetSum _ fun S _ ↦ ?_
  have hj : ∀ p : Fin k, (tuple p).val < mc := fun p ↦
    (Finset.mem_filter.1 (Fintype.mem_piFinset.1 htuple p)).2
  by_cases hS : S = Finset.univ
  · subst hS
    by_cases hG : interactionCoeff Gk e eStar tuple n = 0
    · simp [hG]
    · rw [satisfiesNonResonance_def] at hNR
      have ha : 0 < ((∑ p : Fin k, lam (tuple p)) - lam n).re := by
        have hlt := hNR tuple n hj (Finset.mem_filter.1 hn).2 hG
        simp only [Complex.sub_re] at hlt ⊢; linarith
      simp only [Finset.sdiff_self, Finset.prod_empty, one_mul]
      exact (integrableOn_exp_mul_complex_Iic ha 0).const_mul _
  · obtain ⟨q, hq⟩ : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.2 fun hsub ↦
      hS (Finset.Subset.antisymm (Finset.subset_univ S) hsub)
    have hzero : ∀ s : ℝ,
        (∏ p ∈ Finset.univ \ S,
          ((if lam (tuple p) = 0 then inner ℂ (eStar (tuple p)) F else 0) * (s : ℂ) +
            if lam (tuple p) = 0 then 0
            else -(inner ℂ (eStar (tuple p)) F / lam (tuple p)))) = 0 := fun s ↦
      Finset.prod_eq_zero hq (by simp [hFcoord (tuple q) (hj q)])
    simp_rw [hzero, zero_mul, mul_zero]; exact integrableOn_zero

/-- The projected Lyapunov–Perron map `Y ↦ 𝔍_F(Π_c Y)` is an explicit polynomial in the coarse
mode coordinates `⟨e_j^*, Y⟩`, hence `C^∞` on `EuclideanSpace ℂ (Fin N)`. -/
theorem contDiff_lyapunovPerronIntegral_comp_coarseProj {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesSubsetNonResonance mc lam Gk e eStar)
    (F : EuclideanSpace ℂ (Fin N)) :
    ContDiff ℝ ∞ (fun Y ↦
      lyapunovPerronIntegral ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) (smallPolyMap Gk e eStar mc)
        (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F)
        (spectralCoarseProj e eStar mc Y)) := by
  let coarseIdx := Finset.univ.filter (fun j : Fin N ↦ j.val < mc)
  let smallIdx := Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val)
  let α : EuclideanSpace ℂ (Fin N) → Fin N → ℂ := fun Y j ↦
    if lam j = 0 then inner ℂ (eStar j) (spectralCoarseProj e eStar mc Y)
    else inner ℂ (eStar j) (spectralCoarseProj e eStar mc Y) +
      inner ℂ (eStar j) F / lam j
  let b1 : Fin N → ℂ := fun j ↦ if lam j = 0 then inner ℂ (eStar j) F else 0
  let b0 : Fin N → ℂ := fun j ↦ if lam j = 0 then 0 else -(inner ℂ (eStar j) F / lam j)
  let I : Fin N → (Fin k → Fin N) → Finset (Fin k) → ℂ := fun n tuple S ↦
    ∫ s in Iic (0 : ℝ),
      (∏ p ∈ Finset.univ \ S, (b1 (tuple p) * (s : ℂ) + b0 (tuple p))) *
        Complex.exp (((∑ p ∈ S, lam (tuple p)) - lam n) * (s : ℂ))
  let cF : EuclideanSpace ℂ (Fin N) :=
    ∑ n ∈ smallIdx,
      (∫ s in Iic (0 : ℝ), Complex.exp ((-lam n) * (s : ℂ)) * inner ℂ (eStar n) F) • e n
  have heq : (fun Y ↦ lyapunovPerronIntegral
        ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) (smallPolyMap Gk e eStar mc)
        (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F)
        (spectralCoarseProj e eStar mc Y)) =
      fun Y ↦
        (∑ n ∈ smallIdx,
          (∑ tuple ∈ Fintype.piFinset (fun _ : Fin k ↦ coarseIdx),
            ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
              (interactionCoeff Gk e eStar tuple n * (∏ p ∈ S, α Y (tuple p))) *
                I n tuple S) • e n) + cF := by
    funext Y
    rw [lyapunovPerronIntegral_apply]
    simp_rw [bfIntegrand_mode_expansion hA mc Gk F (spectralCoarseProj e eStar mc Y)
      (spectralCoarseProj_idem hA mc Y)]
    have hterm_int : ∀ n ∈ smallIdx, ∀ tuple ∈ Fintype.piFinset (fun _ : Fin k ↦ coarseIdx),
        ∀ S : Finset (Fin k),
        IntegrableOn (fun s : ℝ ↦
          (interactionCoeff Gk e eStar tuple n * (∏ p ∈ S, α Y (tuple p))) *
            ((∏ p ∈ Finset.univ \ S, (b1 (tuple p) * (s : ℂ) + b0 (tuple p))) *
              Complex.exp (((∑ p ∈ S, lam (tuple p)) - lam n) * (s : ℂ))))
          (Iic (0 : ℝ)) :=
      fun n hn tuple htuple S ↦ integrableOn_bfIntegrand_summand hNR b1 b0 hn htuple S _
    have hF_int : ∀ n ∈ smallIdx,
        IntegrableOn (fun s : ℝ ↦
          (Complex.exp ((-lam n) * (s : ℂ)) * inner ℂ (eStar n) F) • e n) (Iic (0 : ℝ)) :=
      fun _ hn ↦ integrableOn_forcing_term hstable e eStar F hn
    have hmode_int : ∀ n ∈ smallIdx,
        IntegrableOn (fun s : ℝ ↦
          (∑ tuple ∈ Fintype.piFinset (fun _ : Fin k ↦ coarseIdx),
            ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
              (interactionCoeff Gk e eStar tuple n * (∏ p ∈ S, α Y (tuple p))) *
                ((∏ p ∈ Finset.univ \ S, (b1 (tuple p) * (s : ℂ) + b0 (tuple p))) *
                  Complex.exp (((∑ p ∈ S, lam (tuple p)) - lam n) * (s : ℂ)))) • e n)
          (Iic (0 : ℝ)) := fun n hn ↦
      (integrable_finsetSum _ fun tuple htuple ↦
        integrable_finsetSum _ fun S _ ↦ hterm_int n hn tuple htuple S).smul_const (e n)
    rw [integral_add (integrable_finsetSum _ hmode_int) (integrable_finsetSum _ hF_int)]
    congr 1
    · rw [integral_finsetSum _ hmode_int]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [integral_smul_const]; congr 1
      rw [integral_finsetSum _ fun tuple htuple ↦
        integrable_finsetSum _ fun S _ ↦ hterm_int n hn tuple htuple S]
      refine Finset.sum_congr rfl fun tuple htuple ↦ ?_
      rw [integral_finsetSum _ fun S _ ↦ hterm_int n hn tuple htuple S]
      exact Finset.sum_congr rfl fun S _ ↦ integral_const_mul _ _
    · rw [integral_finsetSum _ hF_int]
      exact Finset.sum_congr rfl fun n _ ↦ integral_smul_const _ _
  rw [heq]
  have hα_cd : ∀ j : Fin N, ContDiff ℝ ∞ (fun Y ↦ α Y j) := fun j ↦ by
    have hlin :
        ContDiff ℝ ∞ (fun Y ↦ inner ℂ (eStar j) (spectralCoarseProj e eStar mc Y)) :=
      (((innerSL ℂ (eStar j)).comp (spectralCoarseProj e eStar mc)).restrictScalars ℝ).contDiff
    by_cases hj : lam j = 0
    · simpa [α, hj] using hlin
    · simpa [α, hj] using hlin.add contDiff_const
  refine (ContDiff.sum fun n _ ↦ ?_).add contDiff_const
  refine ((((ContinuousLinearMap.id ℂ ℂ).smulRight (e n)).restrictScalars ℝ).contDiff).comp ?_
  refine ContDiff.sum fun tuple _ ↦ ContDiff.sum fun S _ ↦ ?_
  exact (contDiff_const.mul (contDiff_prod fun p _ ↦ hα_cd (tuple p))).mul contDiff_const

/-- The projected Lyapunov–Perron map `J_c(Y) := 𝔍_F(Π_c Y)` is `ℝ`-differentiable everywhere
and satisfies the forced homological equation
`𝓛_A[J_c](X) + D J_c(X)(Π_c F) = G_s(X) + Π_s F` for every `X` in the coarse subspace. -/
theorem thm_bf_homological_eq {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesSubsetNonResonance mc lam Gk e eStar)
    (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    let Jc : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N) := fun Y ↦
      lyapunovPerronIntegral ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) (smallPolyMap Gk e eStar mc)
        (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F)
        (spectralCoarseProj e eStar mc Y)
    DifferentiableAt ℝ Jc X ∧
    homologicalOp ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) Jc X +
      fderiv ℝ Jc X (spectralCoarseProj e eStar mc F) =
      smallPolyMap Gk e eStar mc X + spectralSmallProj e eStar mc F := by
  intro Jc
  let AcR := (coarseLinearOp A e eStar mc).restrictScalars ℝ
  let AsR := (smallLinearOp A e eStar mc).restrictScalars ℝ
  let PcF := spectralCoarseProj e eStar mc F
  let PsF := spectralSmallProj e eStar mc F
  have hJc_cd : ContDiff ℝ ∞ Jc :=
    contDiff_lyapunovPerronIntegral_comp_coarseProj hA mc Gk hstable hNR F
  have hJc_diff : DifferentiableAt ℝ Jc X := hJc_cd.differentiable (by simp) X
  refine ⟨hJc_diff, ?_⟩
  let p : ℝ → EuclideanSpace ℂ (Fin N) := bfBackwardSolConst AcR PcF X
  have hp_coarse : ∀ r : ℝ, spectralCoarseProj e eStar mc (p r) = p r := fun r ↦ by
    dsimp only [p, AcR]; rw [coarseLinearOp_def]
    exact spectralCoarseProj_bfBackwardSolConst hA mc F X hX r
  have hp_deriv : ∀ r : ℝ, HasDerivAt p (AcR (p r) + PcF) r := fun r ↦ by
    simpa only [p, bfBackwardSolConst_def] using
      hasDerivAt_bfBackwardSol AcR (Fc := fun _ ↦ PcF) continuous_const 0 X r
  have hp_zero : p 0 = X := by simp [p, bfBackwardSolConst_def]
  have hp_semi : ∀ r s : ℝ, bfBackwardSolConst AcR PcF (p r) s = p (s + r) := by
    intro r s
    have hqd : ∀ u : ℝ, HasDerivAt (fun v ↦ p (v + r)) (AcR (p (u + r)) + PcF) u := fun u ↦ by
      simpa only [Function.comp_def, one_smul] using
        (hp_deriv (u + r)).scomp u ((hasDerivAt_id' u).add_const r)
    have heq := eq_bfBackwardSol_of_hasDerivAt AcR (Fc := fun _ ↦ PcF) (X := p r)
      (p := fun u ↦ p (u + r)) continuous_const (congrArg p (zero_add r)) hqd
    simpa only [bfBackwardSolConst_def] using (congrFun heq s).symm
  let f : ℝ → EuclideanSpace ℂ (Fin N) := fun u ↦
    opExp AsR (-u) (smallPolyMap Gk e eStar mc (p u) + PsF)
  have hf_cont : Continuous f := by
    have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun r ↦ (hp_deriv r).continuousAt
    have hexp_cont : Continuous (fun u : ℝ ↦ opExp AsR (-u)) := by
      rw [opExp_def]
      exact (differentiable_exp_smul_const ℝ AsR).continuous.comp continuous_neg
    exact hexp_cont.clm_apply
      (((continuous_smallPolyMap Gk e eStar mc).comp hp_cont).add continuous_const)
  have hind_shift : ∀ r : ℝ,
      (Iic (0 : ℝ)).indicator (fun s ↦ f (s + r)) = fun s ↦ (Iic r).indicator f (s + r) := by
    intro r; funext s
    by_cases hs : s ≤ 0
    · simp [Set.indicator_of_mem, hs, show s + r ≤ r by linarith]
    · simp [Set.indicator_of_notMem, hs, show ¬ s + r ≤ r by linarith]
  have hf_int_Iic : ∀ r : ℝ, IntegrableOn f (Iic r) := fun r ↦ by
    have hbase := (thm_bf_integrableOn_and_tendsto hA mc Gk hstable hNR F (p r) (hp_coarse r)).1
    have hshift_eq : (fun s : ℝ ↦ f (s + r)) =
        fun s : ℝ ↦ opExp AsR (-r)
          (opExp AsR (-s) (smallPolyMap Gk e eStar mc (bfBackwardSolConst AcR PcF (p r) s) +
            PsF)) := by
      funext s; simp only [f, hp_semi r s, opExp_apply]
      rw [← ContinuousLinearMap.exp_add_smul_apply, show -r + -s = -(s + r) by ring]
    have hcomp : IntegrableOn (fun s : ℝ ↦ f (s + r)) (Iic (0 : ℝ)) := by
      rw [hshift_eq]; exact (opExp AsR (-r)).integrable_comp hbase
    have hcomp' : Integrable ((Iic r).indicator f ∘ fun s : ℝ ↦ s + r) := by
      have h1 := (integrable_indicator_iff measurableSet_Iic).2 hcomp
      rwa [hind_shift r] at h1
    exact (integrable_indicator_iff measurableSet_Iic).1
      (by simpa [Function.comp_def, add_sub_cancel_right] using hcomp'.comp_add_right (-r))
  let I : ℝ → EuclideanSpace ℂ (Fin N) := fun r ↦ ∫ u in Iic r, f u
  have hφ_eq : (fun r : ℝ ↦ Jc (p r)) = fun r : ℝ ↦ opExp AsR r (I r) := by
    funext r
    simp only [Jc, hp_coarse r, lyapunovPerronIntegral_apply, I]
    have hrew : (fun s : ℝ ↦ opExp AsR (-s)
          (smallPolyMap Gk e eStar mc (bfBackwardSolConst AcR PcF (p r) s) + PsF)) =
        fun s : ℝ ↦ opExp AsR r (f (s + r)) := by
      funext s; simp only [f, hp_semi r s, opExp_apply]
      rw [← ContinuousLinearMap.exp_add_smul_apply, show r + -(s + r) = -s by ring]
    rw [hrew]
    have hshift_int : IntegrableOn (fun s : ℝ ↦ f (s + r)) (Iic (0 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Iic).1 (by
        rw [hind_shift r]; exact ((integrable_indicator_iff measurableSet_Iic).2
          (hf_int_Iic r)).comp_add_right r)
    rw [(opExp AsR r).integral_comp_comm hshift_int]
    congr 1
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      hind_shift r]
    exact MeasureTheory.integral_add_right_eq_self ((Iic r).indicator f) r
  have hI_split : ∀ r : ℝ, I r = I 0 + ∫ u in (0 : ℝ)..r, f u := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [intervalIntegral.integral_of_le hr]
      dsimp only [I]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hf_int_Iic 0) hf_cont.integrableOn_Ioc, Set.Iic_union_Ioc_eq_Iic hr]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hr,
        eq_add_neg_iff_add_eq]
      dsimp only [I]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hf_int_Iic r) hf_cont.integrableOn_Ioc, Set.Iic_union_Ioc_eq_Iic hr]
  have hI_deriv : HasDerivAt I (f 0) 0 := by
    rw [show I = (fun _ : ℝ ↦ I 0) + (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, f u) from funext hI_split]
    simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (I 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 0)
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt)
  have hd_rhs : HasDerivAt (fun r : ℝ ↦ Jc (p r))
      (AsR (Jc X) + (smallPolyMap Gk e eStar mc X + PsF)) 0 := by
    rw [hφ_eq]
    simp_rw [opExp_apply]
    convert (hasDerivAt_exp_smul_const' AsR 0).clm_apply hI_deriv using 1
    have hI0 : I 0 = Jc X := by dsimp only [I, Jc, f, p]; rw [hX, lyapunovPerronIntegral_apply]
    have hf0 : f 0 = smallPolyMap Gk e eStar mc X + PsF := by simp [f, opExp_apply, hp_zero]
    rw [hI0, hf0, zero_smul, NormedSpace.exp_zero, mul_apply_eq_comp,
      one_apply_eq_self, one_apply_eq_self]
  have hd_lhs : HasDerivAt (fun r : ℝ ↦ Jc (p r)) (fderiv ℝ Jc X (AcR X + PcF)) 0 :=
    (by rw [hp_zero]; exact hJc_diff.hasFDerivAt : HasFDerivAt Jc _ (p 0)).comp_hasDerivAt 0
      (by simpa only [hp_zero] using hp_deriv 0)
  have heq := hd_lhs.unique hd_rhs
  rw [map_add] at heq
  rw [homologicalOp_apply, sub_add_eq_add_sub, heq, add_sub_cancel_left]

/-- Within-subspace form of `thm_bf_homological_eq` directly for the unprojected
`lyapunovPerronIntegral` along the coarse subspace `Set.range (spectralCoarseProj e eStar mc)`. -/
theorem thm_bf_homological_eq_within {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hstable : ∀ n : Fin N, mc ≤ n.val → (lam n).re < 0)
    (hNR : SatisfiesSubsetNonResonance mc lam Gk e eStar)
    (F X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    let J := lyapunovPerronIntegral ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
      ((smallLinearOp A e eStar mc).restrictScalars ℝ) (smallPolyMap Gk e eStar mc)
      (spectralCoarseProj e eStar mc F) (spectralSmallProj e eStar mc F)
    ∃ L : EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N),
      HasFDerivWithinAt J L (Set.range (spectralCoarseProj e eStar mc)) X ∧
      L (((coarseLinearOp A e eStar mc).restrictScalars ℝ) X) -
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) (J X) +
        L (spectralCoarseProj e eStar mc F) =
        smallPolyMap Gk e eStar mc X + spectralSmallProj e eStar mc F := by
  intro J
  obtain ⟨hdiff, hhom⟩ := thm_bf_homological_eq hA mc Gk hstable hNR F X hX
  refine ⟨fderiv ℝ (fun Y ↦ J (spectralCoarseProj e eStar mc Y)) X, ?_, ?_⟩
  · refine hdiff.hasFDerivAt.hasFDerivWithinAt.congr (fun Y hY ↦ ?_) (congrArg J hX.symm)
    exact congrArg J ((mem_range_spectralCoarseProj_iff hA mc Y).1 hY).symm
  · simpa only [hX, homologicalOp_apply] using hhom

end TheoremBF

/-! ### Unforced Closed-Form Spectral Expansion -/

section UnforcedClosedForm

/-- Closed-form spectral expansion of the unforced Lyapunov–Perron integral `𝔍(X)` for a coarse
vector `X ∈ range Π_c` under ordinary non-resonance. -/
theorem lyapunovPerronIntegralUnforced_eq_sum {N k : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hA : IsBiorthogonalEigenbasis A lam e eStar) (mc : ℕ)
    (Gk : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)))
    (hNR : SatisfiesNonResonance mc lam Gk e eStar)
    (X : EuclideanSpace ℂ (Fin N)) (hX : spectralCoarseProj e eStar mc X = X) :
    lyapunovPerronIntegralUnforced ((coarseLinearOp A e eStar mc).restrictScalars ℝ)
        ((smallLinearOp A e eStar mc).restrictScalars ℝ) (smallPolyMap Gk e eStar mc) X =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val),
        (∑ j : Fin k → Fin N,
          if (∀ p : Fin k, (j p).val < mc) then
            (interactionCoeff Gk e eStar j n / ((∑ p : Fin k, lam (j p)) - lam n)) *
              ∏ p : Fin k, inner ℂ (eStar (j p)) X
          else 0) • e n := by
  let coarseIdx := Finset.univ.filter (fun j : Fin N ↦ j.val < mc)
  let smallIdx := Finset.univ.filter (fun n : Fin N ↦ mc ≤ n.val)
  let coarseTuples := Fintype.piFinset (fun _ : Fin k ↦ coarseIdx)
  have ha_pos : ∀ {n} (_ : n ∈ smallIdx) {j} (_ : ∀ p : Fin k, (j p).val < mc)
      (_ : interactionCoeff Gk e eStar j n ≠ 0),
      0 < ((∑ p : Fin k, lam (j p)) - lam n).re := by
    intro n hn j hj hG
    rw [satisfiesNonResonance_def] at hNR
    have hlt := hNR j n hj (Finset.mem_filter.1 hn).2 hG
    simp only [Complex.sub_re] at hlt ⊢; linarith
  have hexp : ∀ s : ℝ,
      opExp ((smallLinearOp A e eStar mc).restrictScalars ℝ) (-s)
        (smallPolyMap Gk e eStar mc
          (opExp ((coarseLinearOp A e eStar mc).restrictScalars ℝ) s X)) =
      ∑ n ∈ smallIdx,
        (∑ j ∈ coarseTuples,
          (interactionCoeff Gk e eStar j n * ∏ p : Fin k, inner ℂ (eStar (j p)) X) *
            Complex.exp (((∑ p : Fin k, lam (j p)) - lam n) * (s : ℂ))) • e n := by
    intro s
    rw [smallLinearOp_def, coarseLinearOp_def, smallPolyMap_apply,
      opExp_smallOp_apply_smallProj hA mc (-s), opExp_coarseOp_apply_coarse hA mc X hX s]
    have hmulti := Gk.toMultilinearMap.map_sum_finset
      (g := fun (_ : Fin k) (j : Fin N) ↦
        (Complex.exp ((s : ℂ) * lam j) * inner ℂ (eStar j) X) • e j)
      (A := fun _ : Fin k ↦ coarseIdx)
    simp only [ContinuousMultilinearMap.coe_coe,
      ContinuousMultilinearMap.map_smul_univ] at hmulti
    rw [hmulti]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, ← interactionCoeff_def, Finset.prod_mul_distrib, ← Complex.exp_sum,
      ← cexp_neg_mul_mul_exp_sum Finset.univ (fun p ↦ lam (j p)) (lam n) s]
    ring
  have hterm_int : ∀ n ∈ smallIdx, ∀ j ∈ coarseTuples,
      IntegrableOn (fun s : ℝ ↦
        (interactionCoeff Gk e eStar j n * ∏ p : Fin k, inner ℂ (eStar (j p)) X) *
          Complex.exp (((∑ p : Fin k, lam (j p)) - lam n) * (s : ℂ))) (Iic (0 : ℝ)) := by
    intro n hn j hj
    by_cases hG : interactionCoeff Gk e eStar j n = 0
    · simp [hG]
    · exact (integrableOn_exp_mul_complex_Iic (ha_pos hn (fun p ↦
        (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hj p)).2) hG) 0).const_mul _
  rw [lyapunovPerronIntegralUnforced_apply]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun n hn ↦
    (integrable_finsetSum _ (hterm_int n hn)).smul_const (e n)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_smul_const]; congr 1
  rw [integral_finsetSum _ (hterm_int n hn)]
  have hfilter : coarseTuples =
      Finset.univ.filter (fun j : Fin k → Fin N ↦ ∀ p, (j p).val < mc) := by
    ext j; simp [coarseTuples, coarseIdx]
  rw [hfilter, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul]
  by_cases hG : interactionCoeff Gk e eStar j n = 0
  · simp [hG]
  · rw [integral_exp_mul_complex_Iic (ha_pos hn (Finset.mem_filter.1 hj).2 hG) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring

end UnforcedClosedForm

end Papers.arxiv_2307_06537

end
