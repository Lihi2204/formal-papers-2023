module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14790.DynamicERCuts
public import Papers.arxiv_2309_14790.DynamicERDefs
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Target Distribution Concentration for Dynamic Erdős–Rényi Graphs

This module formalizes the high-probability upper and lower envelope concentration analysis for
the backward limiting target distributions $(\pi_t)_{t \in \mathbb{Z}}$ of lazy random walks on
dynamic Erdős–Rényi graphs from Section 5.1 of Raphael Erb, *"Bounds on Mixing Time for
Time-Inhomogeneous Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 645–648, 662–672, and 726–959),
under standard Lean axioms:

1. **Upper-envelope descent (`descentLemma_joint`, `descentLemma`)**: conditional on
   $F_{u, t - 1}$, the upper target-distribution envelope $\alpha_2^{(t)} / n$ descends with
   failure probability at most $n^{-\rho}$ for some $\rho > 2 + \beta$ on regular degree events
   $D_t$, proved via coordinate-splitting Fubini factorization and star-edge MGF tilting.
2. **Lower-envelope ascent (`ascentLemmaHelper`)**: on $t \le n^{1.2}$, connectivity and
   uniform upper degree bounds yield paths of length $n - 1$ establishing the initial exponential
   lower bound; on $n^{1.2} < t \le n^2$, star-edge concentration advances the lower envelope
   $\alpha_1^{(t)} / n$ up to $\alpha_1^* / n$.
3. **Target distribution concentration (`PiConcProp_explicit`, `PiConcProp`, `piconcequation2`)**:
   telescoping across $0 \le t \le n^2$ yields $\alpha_1^{(t)} / n \le \pi_t(x) \le
   \alpha_2^{(t)} / n$ simultaneously for all $t \in \{0, \dots, n^2\}$ and $x \in \mathrm{Fin}\,n$
   with probability at least $1 - n^{-\beta}$, and time translation yields the stationary-window
   bound $\alpha_1^* / n \le \pi_t(x) \le \alpha_2^* / n$ on $\{0, \dots, n\}$.

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 5.1, Lemma 5.5 (`\label{descentLemma}`, lines 756–848): `descentLemma_joint`,
    `descentLemma`.
  * Section 5.1, Lemma 5.6 (`\label{ascentLemmaHelper}`, lines 850–953): `ascentLemmaHelper`.
  * Section 5.1, Proposition 5.2 (`\label{PiConcProp}`, lines 662–669, 726–746, 957–959):
    `PiConcProp_explicit`, `PiConcProp`.
  * Section 5.1, Remark 5.3 & Eq. (5.2) (`\label{piconcequation2}`, lines 645–648, 670–672):
    `piconcequation2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Elementary Convexity, Exponential, and Constant Inequalities -/

section AnalyticHelpers

private lemma one_add_rpow_le_one_add_mul {δ l : ℝ} (hδ : 0 ≤ δ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 + δ) ^ l ≤ 1 + l * δ := by
  have h1δ : 0 < 1 + δ := by linarith
  rw [Real.rpow_def_of_pos h1δ, mul_comm]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 + δ)))
    (sub_nonneg.mpr hl1) hl0 (sub_add_cancel 1 l)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log h1δ] at hconv
  linarith

private lemma exp_neg_le_one_sub_add_sq_div_two {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  let f' : ℝ → ℝ := fun x ↦ -1 + x + Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    convert (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
      ((hasDerivAt_id x).neg).exp using 1
    · ext y; simp [f]
    · simp [f']
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
    fun x ↦ by
      rw [(hderiv x).deriv]; have hphi := bennettPhi_nonneg (-x)
      rw [bennettPhi_def] at hphi; dsimp only [f']; linarith
  have hf0 : f 0 ≤ f z := hmono hz; dsimp only [f] at hf0; norm_num at hf0; linarith

private lemma descent_rate_upper_bound {η u : ℝ} (hη : 50 < η) (hu : erAlpha2Star ≤ u) :
    let K := (11 / 21 : ℝ) * (1 - 3 * erEps)
    ((K * u - 1 - K * u * Real.log (K * u)) / u) * (η / 2) ≤ -(34 / 10 : ℝ) := by
  intro K
  have hK_val : K = 109967 / 210000 := by dsimp only [K]; rw [erEps_def]; norm_num
  have hu_ge7 : (7 : ℝ) ≤ u := by rwa [erAlpha2Star_def] at hu
  have hu_pos : 0 < u := by linarith
  have hK_nn : 0 ≤ K := by rw [hK_val]; norm_num
  have hKu_ge : 7 * K ≤ K * u := (mul_le_mul_of_nonneg_left hu_ge7 hK_nn).trans_eq' (mul_comm K 7)
  have hexp97 : Real.exp (9 / 7 : ℝ) ≤ 7 * K := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) (by rw [hK_val]; norm_num) ?_
    have hpow : (Real.exp (9 / 7 : ℝ)) ^ 7 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (9 / 7 : ℝ) = ((9 : ℕ) : ℝ) by norm_num]
      simp
    have he1 : Real.exp 1 ≤ 27183 / 10000 := Real.exp_one_lt_d9.le.trans (by norm_num)
    rw [hpow, hK_val]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 9).trans (by norm_num)
  have hlog_ge : 9 / 7 ≤ Real.log (K * u) := by
    rw [← Real.log_exp (9 / 7 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) (hexp97.trans hKu_ge)
  have hquot_le : (K * u - 1 - K * u * Real.log (K * u)) / u ≤ -(2 / 7 : ℝ) * K := by
    rw [div_le_iff₀ hu_pos]
    have h1 : K * u * (9 / 7) ≤ K * u * Real.log (K * u) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith
  have hneg : -(2 / 7 : ℝ) * (109967 / 210000) ≤ 0 := by norm_num
  rw [← hK_val] at hneg
  have hmul : ((K * u - 1 - K * u * Real.log (K * u)) / u) * (η / 2) ≤ (-(2 / 7 : ℝ) * K) * 25 :=
    (mul_le_mul_of_nonpos_left (by linarith : (25 : ℝ) ≤ η / 2) hneg).trans'
      (mul_le_mul_of_nonneg_right hquot_le (by linarith : (0 : ℝ) ≤ η / 2))
  rw [hK_val] at hmul ⊢; linarith

private lemma ascent_rate_upper_bound {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let γ := 1 - 4 * (1 + 2 * erEps) * erAlpha1Star
      (34 / 10 : ℝ) ≤ (γ ^ 2 / 2) * (η / erAlpha2Star) * (1 - erAlpha2Star / (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1000 : ℕ)] with n hn γ
  have hγ_val : γ = 619999 / 625000 := by
    dsimp only [γ]; rw [erEps_def, erAlpha1Star_def]; norm_num
  have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : erAlpha2Star / (n : ℝ) ≤ 7 / 1000 := by
    rw [erAlpha2Star_def, div_le_iff₀ (by linarith)]; linarith
  have hfrac : (993 / 1000 : ℝ) ≤ 1 - erAlpha2Star / (n : ℝ) := by linarith
  have h1 : (γ ^ 2 / 2) * (50 / erAlpha2Star) * (993 / 1000) ≤
      (γ ^ 2 / 2) * (η / erAlpha2Star) * (1 - erAlpha2Star / (n : ℝ)) := by
    have hpos1 : 0 ≤ γ ^ 2 / 2 := by positivity
    have hpos3 : 0 ≤ (γ ^ 2 / 2) * (η / erAlpha2Star) := by rw [erAlpha2Star_def]; positivity
    have hη_div : 50 / erAlpha2Star ≤ η / erAlpha2Star := by rw [erAlpha2Star_def]; linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_div hpos1)
      (by norm_num)).trans (mul_le_mul_of_nonneg_left hfrac hpos3)
  rw [hγ_val, erAlpha2Star_def] at h1 ⊢; linarith
private lemma dynamicERMeasure_real_le_one {η : ℝ} {n : ℕ}
    (s : Set (ℤ → SimpleGraph (Fin n))) : (dynamicERMeasure η n).real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top _ _)).trans_eq probReal_univ
private lemma measurableSet_probDist_at (n : ℕ) (s : ℤ) :
    MeasurableSet {ω : ℤ → SimpleGraph (Fin n) |
      (∀ y : Fin n, 0 ≤ erTargetDist n ω s y) ∧ (∑ y : Fin n, erTargetDist n ω s y = 1)} := by
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun y ↦
    (measurableSet_Ici (a := (0 : ℝ))).preimage (measurable_erTargetDist n s y)).inter
    ((measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_sum Finset.univ fun y _ ↦ measurable_erTargetDist n s y))
private lemma prod_le_exp_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ Real.exp (g i)) :
    ∏ i ∈ s, f i ≤ Real.exp (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) (Real.exp_pos _).le
private lemma measureReal_le_of_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S Ω₀ : Set α}
    (hae : ∀ᵐ ω ∂μ, ω ∈ Ω₀) : μ.real S ≤ μ.real (S ∩ Ω₀) := by
  have h0 : μ Ω₀ᶜ = 0 := ae_iff.mp hae
  have hcompl0 : μ.real Ω₀ᶜ = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
  calc μ.real S ≤ μ.real ((S ∩ Ω₀) ∪ Ω₀ᶜ) :=
        measureReal_mono (fun ω hω ↦ by by_cases h : ω ∈ Ω₀ <;> simp [hω, h]) (measure_ne_top _ _)
    _ ≤ μ.real (S ∩ Ω₀) + μ.real Ω₀ᶜ := measureReal_union_le _ _
    _ = μ.real (S ∩ Ω₀) := by rw [hcompl0, add_zero]
private lemma rpow_twelve_tenths_lt_of_sub_le {n u : ℕ} (hn2 : 2 ≤ n)
    (hn4 : 4 ≤ (n : ℝ) ^ (8 / 10 : ℝ)) (hu : n ^ 2 - n ≤ u) :
    (n : ℝ) ^ (12 / 10 : ℝ) < (u : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : (n : ℝ) ^ (12 / 10 : ℝ) * (n : ℝ) ^ (8 / 10 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hnpos, show (12 / 10 : ℝ) + 8 / 10 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have h4m := mul_le_mul_of_nonneg_left hn4 (by positivity : 0 ≤ (n : ℝ) ^ (12 / 10 : ℝ))
  have hnsq : n ≤ n ^ 2 := (Nat.le_mul_self n).trans_eq (sq n).symm
  have hu_real : (n : ℝ) ^ 2 - (n : ℝ) ≤ (u : ℝ) := by
    have hcast : ((n ^ 2 - n : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    rwa [Nat.cast_sub hnsq, Nat.cast_pow] at hcast
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  nlinarith [sq_nonneg ((n : ℝ) - 1)]
end AnalyticHelpers
/-! ### 2. One-Step Lazy Walk Bounds and Star-Edge MGF Concentration -/
section OneStepMarkov

private lemma erTargetDist_step_eq_of_eventD {η : ℝ} {n t : ℕ} (ht : 1 ≤ t)
    (hc1_pos : 0 < erC1 η * Real.log (n : ℝ)) {ω : ℤ → SimpleGraph (Fin n)}
    [DecidableRel (ω (t : ℤ)).Adj]
    (hlim_prev : HasRankOneLimitAt (dynamicERWalkSeq ω) ((t - 1 : ℕ) : ℤ)
      (erTargetDist n ω ((t - 1 : ℕ) : ℤ)))
    (hlim_cur : HasRankOneLimitAt (dynamicERWalkSeq ω) (t : ℤ) (erTargetDist n ω (t : ℤ)))
    (hD : ω ∈ eventD η n t) (x : Fin n) :
    erTargetDist n ω (t : ℤ) x =
      (1 / 2 : ℝ) * erTargetDist n ω ((t - 1 : ℕ) : ℤ) x +
        ∑ y ∈ Finset.univ.erase x,
          if (ω (t : ℤ)).Adj x y then
            erTargetDist n ω ((t - 1 : ℕ) : ℤ) y * (1 / (2 * ((ω (t : ℤ)).degree y : ℝ)))
          else 0 := by
  have hrel : ((t - 1 : ℕ) : ℤ) + 1 = (t : ℤ) := by omega
  have hinv := hasRankOneLimitAt_vecMul_inhomogTransition (by omega : ((t - 1 : ℕ) : ℤ) ≤ (t : ℤ))
    hlim_prev hlim_cur
  rw [← hrel] at hinv; rw [inhomogTransition_add_one, dynamicERWalkSeq_def, hrel] at hinv
  have hx_eq : erTargetDist n ω (t : ℤ) x =
      ∑ y : Fin n, erTargetDist n ω ((t - 1 : ℕ) : ℤ) y * lazyGraphWalkMatrix (ω (t : ℤ)) y x := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hinv x
  rw [hx_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hdeg_x : 0 < (ω (t : ℤ)).degree x :=
    Nat.cast_pos.mp (hc1_pos.trans_le ((mem_eventD_iff.mp hD) x).1)
  rw [lazyGraphWalkMatrix_apply_self_of_deg_pos (ω (t : ℤ)) hdeg_x,
    mul_comm (erTargetDist n ω ((t - 1 : ℕ) : ℤ) x) (1 / 2 : ℝ)]
  congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  by_cases hadj : (ω (t : ℤ)).Adj x y
  · rw [ite_eq_left hadj, lazyGraphWalkMatrix_apply_of_adj (ω (t : ℤ)) hadj.symm]
  · rw [ite_eq_right hadj, lazyGraphWalkMatrix_apply_of_not_adj (ω (t : ℤ)) hyx
      (fun h ↦ hadj h.symm), mul_zero]

private lemma erTargetDist_step_upper_of_eventD {η : ℝ} {n t : ℕ} (ht : 1 ≤ t)
    (hc1_pos : 0 < erC1 η * Real.log (n : ℝ)) {ω : ℤ → SimpleGraph (Fin n)}
    [DecidableRel (ω (t : ℤ)).Adj]
    (hlim_prev : HasRankOneLimitAt (dynamicERWalkSeq ω) ((t - 1 : ℕ) : ℤ)
      (erTargetDist n ω ((t - 1 : ℕ) : ℤ)))
    (hlim_cur : HasRankOneLimitAt (dynamicERWalkSeq ω) (t : ℤ) (erTargetDist n ω (t : ℤ)))
    (hD : ω ∈ eventD η n t) (x : Fin n) :
    erTargetDist n ω (t : ℤ) x ≤
      (1 / 2 : ℝ) * erTargetDist n ω ((t - 1 : ℕ) : ℤ) x +
        (1 / (2 * erC1 η * Real.log (n : ℝ))) * ∑ y ∈ Finset.univ.erase x,
          if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0 := by
  rw [erTargetDist_step_eq_of_eventD ht hc1_pos hlim_prev hlim_cur hD x, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun y _ ↦ ?_) _
  by_cases hadj : (ω (t : ℤ)).Adj x y
  · rw [ite_eq_left hadj, ite_eq_left hadj, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hlim_prev.1.nonneg y)
    have hdeg_y : (0 : ℝ) < ((ω (t : ℤ)).degree y : ℝ) :=
      hc1_pos.trans_le ((mem_eventD_iff.mp hD) y).1
    rw [one_div_le_one_div (by linarith) (by linarith)]
    linarith [((mem_eventD_iff.mp hD) y).1]
  · rw [ite_eq_right hadj, ite_eq_right hadj, mul_zero]

private lemma erTargetDist_step_lower_of_eventD {η : ℝ} {n t : ℕ} (ht : 1 ≤ t)
    (hc1_pos : 0 < erC1 η * Real.log (n : ℝ)) {ω : ℤ → SimpleGraph (Fin n)}
    [DecidableRel (ω (t : ℤ)).Adj]
    (hlim_prev : HasRankOneLimitAt (dynamicERWalkSeq ω) ((t - 1 : ℕ) : ℤ)
      (erTargetDist n ω ((t - 1 : ℕ) : ℤ)))
    (hlim_cur : HasRankOneLimitAt (dynamicERWalkSeq ω) (t : ℤ) (erTargetDist n ω (t : ℤ)))
    (hD : ω ∈ eventD η n t) (x : Fin n) :
    (1 / 2 : ℝ) * erTargetDist n ω ((t - 1 : ℕ) : ℤ) x +
      (1 / (2 * erC2 η * Real.log (n : ℝ))) * ∑ y ∈ Finset.univ.erase x,
        (if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0) ≤
      erTargetDist n ω (t : ℤ) x := by
  rw [erTargetDist_step_eq_of_eventD ht hc1_pos hlim_prev hlim_cur hD x, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun y _ ↦ ?_) _
  by_cases hadj : (ω (t : ℤ)).Adj x y
  · rw [ite_eq_left hadj, ite_eq_left hadj, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hlim_prev.1.nonneg y)
    have hdeg_y : (0 : ℝ) < ((ω (t : ℤ)).degree y : ℝ) :=
      hc1_pos.trans_le ((mem_eventD_iff.mp hD) y).1
    have hc2_pos : 0 < erC2 η * Real.log (n : ℝ) :=
      hc1_pos.trans_le (((mem_eventD_iff.mp hD) y).1.trans ((mem_eventD_iff.mp hD) y).2)
    rw [one_div_le_one_div (by linarith) (by linarith)]
    linarith [((mem_eventD_iff.mp hD) y).2]
  · rw [ite_eq_right hadj, ite_eq_right hadj, mul_zero]

private lemma sum_ite_adj_mul_left {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ y ∈ Finset.univ.erase x, (if G.Adj x y then c * f y else 0) =
      c * ∑ y ∈ Finset.univ.erase x, if G.Adj x y then f y else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring

private lemma scaled_targetDist_mem_Icc {u : ℝ} {n : ℕ} {s : ℤ}
    (hu_pos : 0 < u) (hn1 : (1 : ℝ) ≤ (n : ℝ))
    {ω : ℤ → SimpleGraph (Fin n)} (hnn : ∀ y : Fin n, 0 ≤ erTargetDist n ω s y)
    (hup : ∀ y : Fin n, erTargetDist n ω s y ≤ u / (n : ℝ)) (y : Fin n) :
    0 ≤ ((n - 1 : ℝ) / u) * erTargetDist n ω s y ∧
      ((n - 1 : ℝ) / u) * erTargetDist n ω s y ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hscale_nn : 0 ≤ (n - 1 : ℝ) / u := div_nonneg (sub_nonneg.mpr hn1) hu_pos.le
  refine ⟨mul_nonneg hscale_nn (hnn y), ?_⟩
  calc ((n - 1 : ℝ) / u) * erTargetDist n ω s y
      ≤ ((n - 1 : ℝ) / u) * (u / (n : ℝ)) := mul_le_mul_of_nonneg_left (hup y) hscale_nn
    _ = ((n - 1 : ℝ) / (n : ℝ)) := by field_simp [hu_pos.ne', hn_pos.ne']
    _ ≤ 1 := (div_le_one hn_pos).mpr (by linarith)

private lemma erEdgeProb_mul_sum_scaled_targetDist {η u : ℝ} {n : ℕ} {s : ℤ}
    (hp : (erEdgeProb η n : ℝ) = η * Real.log (n : ℝ) / ((n : ℝ) - 1))
    (hn1_ne : (n : ℝ) - 1 ≠ 0) (hu_ne : u ≠ 0)
    {ω : ℤ → SimpleGraph (Fin n)} (htot : ∑ y : Fin n, erTargetDist n ω s y = 1)
    (x : Fin n) :
    (erEdgeProb η n : ℝ) *
      ∑ y ∈ Finset.univ.erase x, ((n - 1 : ℝ) / u) * erTargetDist n ω s y =
      (η * Real.log (n : ℝ) / u) * (1 - erTargetDist n ω s x) := by
  have hsum_π : ∑ y ∈ Finset.univ.erase x, erTargetDist n ω s y =
      1 - erTargetDist n ω s x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at htot; linarith
  rw [← Finset.mul_sum, hsum_π, hp]
  field_simp [hn1_ne, hu_ne]

/-- Unified exponential Markov + coordinate-Fubini + star-edge MGF bound for events measurable
with respect to the history up to time `t - 1`. -/
private lemma dynamicERMeasure_star_exp_le {η C_bound C_rate : ℝ} {n t : ℕ}
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj] (ht : 1 ≤ t)
    {GoodPrev : Set (ℤ → SimpleGraph (Fin n))} (hGood_meas : MeasurableSet GoodPrev)
    (hGood_indep : ∀ ω₁ ω₂,
      (∀ s ≤ ((t - 1 : ℕ) : ℤ), ω₁ s = ω₂ s) → (ω₁ ∈ GoodPrev ↔ ω₂ ∈ GoodPrev))
    (x : Fin n) (w : (ℤ → SimpleGraph (Fin n)) → Fin n → ℝ)
    (hw_meas : ∀ y, Measurable (fun ω ↦ w ω y))
    (hw_indep : ∀ ω₁ ω₂ y, (∀ s ≤ ((t - 1 : ℕ) : ℤ), ω₁ s = ω₂ s) → w ω₁ y = w ω₂ y)
    (b : (ℤ → SimpleGraph (Fin n)) → ℝ)
    (hb_meas : Measurable b)
    (hb_indep : ∀ ω₁ ω₂, (∀ s ≤ ((t - 1 : ℕ) : ℤ), ω₁ s = ω₂ s) → b ω₁ = b ω₂)
    (hH_bound : ∀ (G : SimpleGraph (Fin n)) ω, ω ∈ GoodPrev →
      (∑ y ∈ Finset.univ.erase x, if G.Adj x y then w ω y else 0) + b ω ≤ C_bound)
    (hmgf_le : ∀ ω ∈ GoodPrev,
      Real.exp (b ω) *
        ∏ y ∈ Finset.univ.erase x,
          (1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (w ω y)) ≤
        Real.exp C_rate) :
    (dynamicERMeasure η n).real
        (GoodPrev ∩
          {ω | 0 ≤ (∑ y ∈ Finset.univ.erase x, if (ω (t : ℤ)).Adj x y then w ω y else 0) + b ω}) ≤
      (dynamicERMeasure η n).real GoodPrev * Real.exp C_rate := by
  set μ := dynamicERMeasure η n
  set ν := G(Fin n, erEdgeProb η n)
  let S : SimpleGraph (Fin n) → (ℤ → SimpleGraph (Fin n)) → ℝ := fun G ω ↦
    (∑ y ∈ Finset.univ.erase x, if G.Adj x y then w ω y else 0) + b ω
  let H : SimpleGraph (Fin n) → (ℤ → SimpleGraph (Fin n)) → ℝ := fun G ω ↦
    GoodPrev.indicator (fun ω' ↦ Real.exp (S G ω')) ω
  have hS_meas : ∀ G, Measurable (S G) := fun G ↦
    (Finset.measurable_sum (Finset.univ.erase x) fun y _ ↦ by
      by_cases hadj : G.Adj x y <;> simp [hadj, hw_meas y]).add hb_meas
  have hH_meas : ∀ G, Measurable (H G) := fun G ↦ (hS_meas G).exp.indicator hGood_meas
  have hH_norm : ∀ G ω, ‖H G ω‖ ≤ Real.exp (max C_bound C_rate) := fun G ω ↦ by
    dsimp only [H]
    by_cases hω : ω ∈ GoodPrev
    · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((hH_bound G ω hω).trans (le_max_left C_bound C_rate))
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact (Real.exp_pos _).le
  have hH_indep : ∀ G ω₁ ω₂, (∀ s ≠ (t : ℤ), ω₁ s = ω₂ s) → H G ω₁ = H G ω₂ := by
    intro G ω₁ ω₂ hω
    have hle : ∀ s ≤ ((t - 1 : ℕ) : ℤ), ω₁ s = ω₂ s := fun s hs ↦ hω s (by omega)
    have hmem : ω₁ ∈ GoodPrev ↔ ω₂ ∈ GoodPrev := hGood_indep ω₁ ω₂ hle
    have hS : S G ω₁ = S G ω₂ := by
      dsimp only [S]; rw [hb_indep ω₁ ω₂ hle]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hw_indep ω₁ ω₂ y hle]
    dsimp only [H]
    by_cases h1 : ω₁ ∈ GoodPrev
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1), hS]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem.mpr h2))]
  have hH_int : ∀ G, Integrable (H G) μ := fun G ↦
    Integrable.of_bound (hH_meas G).aestronglyMeasurable
      (Real.exp (max C_bound C_rate)) (Eventually.of_forall (hH_norm G))
  let Bad : Set (ℤ → SimpleGraph (Fin n)) := GoodPrev ∩ {ω | 0 ≤ S (ω (t : ℤ)) ω}
  have hBad_meas : MeasurableSet Bad := by
    refine hGood_meas.inter (measurableSet_le measurable_const ?_)
    exact (Finset.measurable_sum (Finset.univ.erase x) fun y _ ↦ Measurable.ite
      ((Set.toFinite {G : SimpleGraph (Fin n) | G.Adj x y}).measurableSet.preimage
        (measurable_pi_apply (t : ℤ))) (hw_meas y) measurable_const).add hb_meas
  have hmarkov : μ.real Bad ≤ ∫ ω, H (ω (t : ℤ)) ω ∂μ := by
    rw [← integral_indicator_one hBad_meas]
    have hint_diag : Integrable (fun ω ↦ H (ω (t : ℤ)) ω) μ := by
      have hmeas_diag : Measurable (fun ω ↦ H (ω (t : ℤ)) ω) := by
        have hunc : Measurable (Function.uncurry H) := by
          intro s hs
          rw [show Function.uncurry H ⁻¹' s =
            ⋃ G : SimpleGraph (Fin n), ({G} : Set (SimpleGraph (Fin n))) ×ˢ (H G ⁻¹' s) by
              ext ⟨G, ω⟩; simp]
          exact MeasurableSet.iUnion fun G ↦
            (Set.toFinite ({G} : Set (SimpleGraph (Fin n)))).measurableSet.prod (hH_meas G hs)
        exact hunc.comp (f := fun ω ↦ (ω (t : ℤ), ω))
          ((measurable_pi_apply (t : ℤ)).prodMk measurable_id)
      exact Integrable.of_bound hmeas_diag.aestronglyMeasurable
        (Real.exp (max C_bound C_rate)) (Eventually.of_forall fun ω ↦ hH_norm (ω (t : ℤ)) ω)
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hBad_meas) hint_diag fun ω ↦ ?_
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem hω, Pi.one_apply]; dsimp only [H]
      rw [Set.indicator_of_mem hω.1, Real.one_le_exp_iff]; exact hω.2
    · rw [Set.indicator_of_notMem hω]; dsimp only [H]
      by_cases hG : ω ∈ GoodPrev
      · rw [Set.indicator_of_mem hG]; exact (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hG _]
  have hinner_bd : ∀ ω : ℤ → SimpleGraph (Fin n),
      ∫ G, H G ω ∂ν ≤ GoodPrev.indicator (fun _ ↦ Real.exp C_rate) ω := by
    intro ω
    by_cases hω : ω ∈ GoodPrev
    · rw [Set.indicator_of_mem hω]
      have hH_eq : ∀ G : SimpleGraph (Fin n), H G ω = Real.exp (b ω) *
          Real.exp (∑ y ∈ Finset.univ.erase x, (G.neighborSet x).indicator (w ω) y) := fun G ↦ by
        dsimp only [H, S]
        rw [Set.indicator_of_mem hω, add_comm, Real.exp_add]
        simp only [Set.indicator_apply, mem_neighborSet]
      simp_rw [hH_eq]
      rw [integral_const_mul, integral_exp_weighted_star_binomialRandom x (w ω) (erEdgeProb η n)]
      exact hmgf_le ω hω
    · rw [Set.indicator_of_notMem hω]
      have hH_zero : ∀ G : SimpleGraph (Fin n), H G ω = 0 := fun G ↦ by
        dsimp only [H]; exact Set.indicator_of_notMem hω _
      simp only [hH_zero, integral_zero, le_rfl]
  calc μ.real Bad ≤ ∫ ω, H (ω (t : ℤ)) ω ∂μ := hmarkov
    _ = ∫ ω, (∫ G, H G ω ∂ν) ∂μ :=
        dynamicERMeasure_split_coord_integral (t : ℤ) hH_indep hH_meas hH_int
    _ ≤ ∫ ω, GoodPrev.indicator (fun _ ↦ Real.exp C_rate) ω ∂μ := by
        refine integral_mono ?_ ((integrable_const _).indicator hGood_meas) hinner_bd
        have hmeas_int : Measurable (fun ω ↦ ∫ G, H G ω ∂ν) := by
          have : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
          rw [show (fun ω ↦ ∫ G, H G ω ∂ν) =
            fun ω ↦ ∑ G : SimpleGraph (Fin n), (ν {G}).toReal • H G ω by
              ext ω; exact integral_fintype (.of_finite)]
          exact Finset.measurable_sum Finset.univ fun G _ ↦ (hH_meas G).const_smul (ν {G}).toReal
        refine Integrable.of_bound hmeas_int.aestronglyMeasurable
          (Real.exp (max C_bound C_rate)) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun G ↦ by
          by_cases hω : ω ∈ GoodPrev <;> simp [H, hω, (Real.exp_pos _).le])]
        exact (hinner_bd ω).trans (by
          by_cases hω : ω ∈ GoodPrev <;>
            simp [hω, Real.exp_le_exp.mpr (le_max_right _ _), (Real.exp_pos _).le])
    _ = μ.real GoodPrev * Real.exp C_rate := by
        rw [integral_indicator_const _ hGood_meas, smul_eq_mul, mul_comm, measureReal_def]

end OneStepMarkov

/-! ### 3. Upper-Envelope Descent Lemma -/

section DescentLemma

private lemma descent_per_vertex_bound {η : ℝ} (hη : 50 < η) {n t : ℕ}
    (hp : (erEdgeProb η n : ℝ) = η * Real.log (n : ℝ) / ((n : ℝ) - 1))
    (hstep : ∀ t : ℕ, 1 ≤ t → alpha2Seq n (t - 1) ≤ alpha2Seq n t / (1 - erEps))
    (hn10000 : 10000 ≤ n) (hL1 : 1 ≤ Real.log (n : ℝ))
    (ht11 : (n : ℝ) ^ (11 / 10 : ℝ) < (t : ℝ)) (x : Fin n) :
    let Ω₀ : Set (ℤ → SimpleGraph (Fin n)) :=
      {ω | (∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) ∧
        (∀ u : ℤ, ∀ x : Fin n, erTargetDist n ω u x ≤ 1 / 2)}
    (dynamicERMeasure η n).real (eventFu n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
      {ω | alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x}) ≤
    (dynamicERMeasure η n).real (eventFu n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ)) := by
  classical
  intro Ω₀
  set μ := dynamicERMeasure η n
  have hη_pos : 0 < η := by linarith
  have hc1_pos : 0 < erC1 η := by rw [erC1_def]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
    linarith
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have ht1 : 1 ≤ t := Nat.cast_pos.mp ((Real.rpow_nonneg hn_pos.le _).trans_lt ht11)
  let u : ℝ := alpha2Seq n (t - 1)
  have hu_ge : erAlpha2Star ≤ u := alpha2Seq_ge_star (by omega : 14 ≤ n) (t - 1)
  have hu_pos : 0 < u := lt_of_lt_of_le (by rw [erAlpha2Star_def]; norm_num) hu_ge
  let K : ℝ := (11 / 21 : ℝ) * (1 - 3 * erEps)
  let δ : ℝ := K * u - 1
  let lam : ℝ := Real.log (1 + δ)
  have hK_val : K = 109967 / 210000 := by dsimp only [K]; rw [erEps_def]; norm_num
  have hKu_gt : (3 : ℝ) < K * u := by
    have hu7 : (7 : ℝ) ≤ u := by rwa [erAlpha2Star_def] at hu_ge
    rw [hK_val]; nlinarith
  have h1δ : 0 < 1 + δ := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlam : 0 < lam := by dsimp only [lam]; exact Real.log_pos (by linarith)
  let GoodPrev : Set (ℤ → SimpleGraph (Fin n)) := eventFu n (t - 1) ∩
    ({ω | (∀ y : Fin n, 0 ≤ erTargetDist n ω ((t - 1 : ℕ) : ℤ) y) ∧
      (∑ y : Fin n, erTargetDist n ω ((t - 1 : ℕ) : ℤ) y = 1)} ∩
     {ω | erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ 1 / 2})
  let Z : (ℤ → SimpleGraph (Fin n)) → Fin n → ℝ := fun ω y ↦
    ((n - 1 : ℝ) / u) * erTargetDist n ω ((t - 1 : ℕ) : ℤ) y
  let m : (ℤ → SimpleGraph (Fin n)) → ℝ := fun ω ↦
    (η * Real.log (n : ℝ) / u) * (1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x)
  have hGood_meas : MeasurableSet GoodPrev :=
    (measurableSet_eventFu n (t - 1)).inter ((measurableSet_probDist_at n ((t - 1 : ℕ) : ℤ)).inter
      (measurableSet_Iic.preimage (measurable_erTargetDist n ((t - 1 : ℕ) : ℤ) x)))
  have hZ_bounds : ∀ {ω}, ω ∈ GoodPrev → ∀ y : Fin n, 0 ≤ Z ω y ∧ Z ω y ≤ 1 := fun hω y ↦
    scaled_targetDist_mem_Icc hu_pos (by linarith) hω.2.1.1 (mem_eventFu_iff.mp hω.1) y
  have hsub_x : eventFu n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
        {ω | alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x} ⊆
      GoodPrev ∩
        {ω | 0 ≤ (∑ y ∈ Finset.univ.erase x,
              if (ω (t : ℤ)).Adj x y then lam * Z ω y else 0) + (-lam * (1 + δ) * m ω)} := by
    rintro ω ⟨⟨⟨hFu_prev, hD⟩, hΩ⟩, hgt_x⟩
    change alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x at hgt_x
    have hlim_prev := hΩ.1 ((t - 1 : ℕ) : ℤ)
    refine ⟨⟨hFu_prev, ⟨hlim_prev.1.nonneg, hlim_prev.1.sum_eq_one⟩,
      hΩ.2 ((t - 1 : ℕ) : ℤ) x⟩, ?_⟩
    have hstep_up := erTargetDist_step_upper_of_eventD ht1 (by positivity)
      hlim_prev (hΩ.1 (t : ℤ)) hD x
    have hx_prev : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ u / (n : ℝ) :=
      (mem_eventFu_iff.mp hFu_prev) x
    have hlt_comb : alpha2Seq n t / (n : ℝ) < (1 / 2 : ℝ) * (u / (n : ℝ)) +
        (1 / (2 * erC1 η * Real.log (n : ℝ))) * ∑ y ∈ Finset.univ.erase x,
          if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0 := by linarith
    have hmul_lt := mul_lt_mul_of_pos_left hlt_comb
      (by positivity : 0 < 2 * ((n - 1 : ℝ) / u) * (erC1 η * Real.log (n : ℝ)))
    have hc1L_ne : erC1 η * Real.log (n : ℝ) ≠ 0 := by positivity
    have hlhs_eq : 2 * ((n - 1 : ℝ) / u) * (erC1 η * Real.log (n : ℝ)) * (alpha2Seq n t / (n : ℝ)) =
        ((n - 1 : ℝ) / (n : ℝ)) * (2 * (alpha2Seq n t / u)) * (erC1 η * Real.log (n : ℝ)) := by
      field_simp [hu_pos.ne', hn_pos.ne']
    have hrhs_eq : 2 * ((n - 1 : ℝ) / u) * (erC1 η * Real.log (n : ℝ)) *
        ((1 / 2 : ℝ) * (u / (n : ℝ)) + (1 / (2 * erC1 η * Real.log (n : ℝ))) *
          ∑ y ∈ Finset.univ.erase x,
            if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0) =
        ((n - 1 : ℝ) / (n : ℝ)) * (erC1 η * Real.log (n : ℝ)) +
          ∑ y ∈ Finset.univ.erase x, if (ω (t : ℤ)).Adj x y then Z ω y else 0 := by
      calc _ = ((n - 1 : ℝ) / (n : ℝ)) * (erC1 η * Real.log (n : ℝ)) +
              ((n - 1 : ℝ) / u) * ∑ y ∈ Finset.univ.erase x,
                if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0 := by
            field_simp [hu_pos.ne', hn_pos.ne', hc1L_ne]
        _ = _ := by rw [← sum_ite_adj_mul_left]
    rw [hlhs_eq, hrhs_eq] at hmul_lt
    have hstep_ratio : 1 - 2 * erEps ≤ 2 * (alpha2Seq n t / u) - 1 := by
      have hs := hstep t ht1; rw [le_div_iff₀ (by rw [erEps_def]; norm_num)] at hs
      have hdiv : 1 - erEps ≤ alpha2Seq n t / u := (le_div_iff₀ hu_pos).mpr (by linarith)
      linarith
    have hfrac_n : 1 - 3 * erEps ≤ ((n - 1 : ℝ) / (n : ℝ)) * (1 - 2 * erEps) := by
      have h10000 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
      have h1 : 1 - erEps ≤ (n - 1 : ℝ) / (n : ℝ) := by
        rw [erEps_def, le_div_iff₀ hn_pos]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1
        (by rw [erEps_def]; norm_num : 0 ≤ 1 - 2 * erEps)
      have h3 : 1 - 3 * erEps ≤ (1 - erEps) * (1 - 2 * erEps) := by rw [erEps_def]; norm_num
      linarith
    have h1δ_eq : (1 + δ) * (η * Real.log (n : ℝ) / u) =
        (1 - 3 * erEps) * (erC1 η * Real.log (n : ℝ)) := by
      have : 1 + δ = K * u := by dsimp only [δ]; ring
      rw [this, erC1_def]; dsimp only [K]; field_simp [hu_pos.ne']
    have hlow : (1 + δ) * m ω ≤
        ((n - 1 : ℝ) / (n : ℝ)) * (2 * (alpha2Seq n t / u) - 1) * (erC1 η * Real.log (n : ℝ)) := by
      have h1_sub : 1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ 1 := by
        linarith [hlim_prev.1.nonneg x]
      have h1 : (1 + δ) * m ω ≤ (1 + δ) * (η * Real.log (n : ℝ) / u) := by
        dsimp only [m]; rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1_sub (by positivity)).trans_eq (mul_one _)
      have h2 := mul_le_mul_of_nonneg_right (hfrac_n.trans
        (mul_le_mul_of_nonneg_left hstep_ratio (by positivity)))
        (by positivity : 0 ≤ erC1 η * Real.log (n : ℝ))
      linarith
    change 0 ≤ (∑ y ∈ Finset.univ.erase x,
      if (ω (t : ℤ)).Adj x y then lam * Z ω y else 0) + (-lam * (1 + δ) * m ω)
    rw [sum_ite_adj_mul_left]
    have hgt_sum : (1 + δ) * m ω <
        ∑ y ∈ Finset.univ.erase x, if (ω (t : ℤ)).Adj x y then Z ω y else 0 := by linarith
    nlinarith
  have hstar := dynamicERMeasure_star_exp_le (η := η) (n := n) (t := t)
    (C_bound := lam * (n : ℝ)) (C_rate := -bennettRate δ * (η * Real.log (n : ℝ) / (2 * u)))
    ht1 hGood_meas
    (fun ω₁ ω₂ hle ↦ by
      have heq := erTargetDist_congr_le hle
      simp only [GoodPrev, Set.mem_inter_iff, eventFu_def, Set.mem_ofPred_eq, heq])
    x (fun ω y ↦ lam * Z ω y)
    (fun y ↦ measurable_const.mul (measurable_const.mul
      (measurable_erTargetDist n ((t - 1 : ℕ) : ℤ) y)))
    (fun ω₁ ω₂ y hle ↦ by dsimp only [Z]; rw [erTargetDist_congr_le hle])
    (fun ω ↦ -lam * (1 + δ) * m ω)
    (measurable_const.mul (measurable_const.mul
      (measurable_const.sub (measurable_erTargetDist n ((t - 1 : ℕ) : ℤ) x))))
    (fun ω₁ ω₂ hle ↦ by dsimp only [m]; rw [erTargetDist_congr_le hle])
    (fun G ω hω ↦ by
      have hΛ_le : ∑ y ∈ Finset.univ.erase x,
          (if G.Adj x y then lam * Z ω y else 0) ≤ lam * (n : ℝ) := by
        calc _ ≤ ∑ _y ∈ Finset.univ.erase x, lam := Finset.sum_le_sum fun y _ ↦ by
              split_ifs
              · exact (mul_le_mul_of_nonneg_left (hZ_bounds hω y).2 hlam.le).trans_eq (mul_one _)
              · exact hlam.le
          _ ≤ ∑ _y : Fin n, lam := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset _ _) fun _ _ _ ↦ hlam.le
          _ = lam * (n : ℝ) := by simp [mul_comm]
      have hpi_half : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ 1 / 2 := hω.2.2
      have hm_nn : 0 ≤ m ω := by
        have : 0 ≤ 1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x := by linarith
        dsimp only [m]; positivity
      nlinarith [mul_nonneg (mul_nonneg hlam.le h1δ.le) hm_nn])
    (fun ω hω ↦ by
      have hp_nn : 0 ≤ (erEdgeProb η n : ℝ) := (erEdgeProb η n).2.1
      have hp_le1 : (erEdgeProb η n : ℝ) ≤ 1 := (erEdgeProb η n).2.2
      have hprod_le : ∏ y ∈ Finset.univ.erase x,
          (1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (lam * Z ω y)) ≤
          Real.exp ((erEdgeProb η n : ℝ) * δ * ∑ y ∈ Finset.univ.erase x, Z ω y) := by
        rw [Finset.mul_sum]
        refine prod_le_exp_sum _ _ _ (fun y _ ↦ by
          have h1p : 0 ≤ 1 - (erEdgeProb η n : ℝ) := sub_nonneg.mpr hp_le1
          have hpexp : 0 ≤ (erEdgeProb η n : ℝ) * Real.exp (lam * Z ω y) :=
            mul_nonneg hp_nn (Real.exp_pos _).le
          linarith) (fun y _ ↦ ?_)
        obtain ⟨hZy_nn, hZy_le1⟩ := hZ_bounds hω y
        have hexp_eq : Real.exp (lam * Z ω y) = (1 + δ) ^ Z ω y := by
          rw [Real.rpow_def_of_pos h1δ, mul_comm]
        have hrpow := one_add_rpow_le_one_add_mul hδ_pos.le hZy_nn hZy_le1
        calc 1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (lam * Z ω y)
            = 1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * (1 + δ) ^ Z ω y := by rw [hexp_eq]
          _ ≤ 1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * (1 + Z ω y * δ) := by gcongr
          _ = (erEdgeProb η n : ℝ) * δ * Z ω y + 1 := by ring
          _ ≤ Real.exp ((erEdgeProb η n : ℝ) * δ * Z ω y) := Real.add_one_le_exp _
      have hsum_Z : (erEdgeProb η n : ℝ) * δ * ∑ y ∈ Finset.univ.erase x, Z ω y = δ * m ω := by
        rw [mul_comm _ δ, mul_assoc,
          erEdgeProb_mul_sum_scaled_targetDist hp hn1_pos.ne' hu_pos.ne' hω.2.1.2 x]
      calc Real.exp (-lam * (1 + δ) * m ω) *
            ∏ y ∈ Finset.univ.erase x,
              (1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (lam * Z ω y))
          ≤ Real.exp (-lam * (1 + δ) * m ω) * Real.exp (δ * m ω) :=
            mul_le_mul_of_nonneg_left (hprod_le.trans_eq (congrArg Real.exp hsum_Z))
              (Real.exp_pos _).le
        _ = Real.exp (-bennettRate δ * m ω) := by
            rw [← Real.exp_add, bennettRate_def]; congr 1; dsimp only [lam]; ring
        _ ≤ Real.exp (-bennettRate δ * (η * Real.log (n : ℝ) / (2 * u))) := by
            apply Real.exp_le_exp.mpr
            have hbr_nn : 0 ≤ bennettRate δ := bennettRate_nonneg hδ_pos.le
            have hpi_half : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ 1 / 2 := hω.2.2
            have hm_ge : η * Real.log (n : ℝ) / (2 * u) ≤ m ω := by
              have hhalf : (1 / 2 : ℝ) ≤ 1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x := by linarith
              calc η * Real.log (n : ℝ) / (2 * u) = (η * Real.log (n : ℝ) / u) * (1 / 2) := by ring
                _ ≤ (η * Real.log (n : ℝ) / u) * (1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x) :=
                    mul_le_mul_of_nonneg_left hhalf (by positivity)
            exact mul_le_mul_of_nonpos_left hm_ge (by linarith))
  have hexp_le : Real.exp (-bennettRate δ * (η * Real.log (n : ℝ) / (2 * u))) ≤
      (n : ℝ) ^ (-(34 / 10 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]; apply Real.exp_le_exp.mpr
    have hbr : -bennettRate δ * (η * Real.log (n : ℝ) / (2 * u)) =
        (((K * u - 1 - K * u * Real.log (K * u)) / u) * (η / 2)) * Real.log (n : ℝ) := by
      rw [bennettRate_def, show 1 + δ = K * u by dsimp only [δ]; ring]
      dsimp only [δ]; field_simp [hu_pos.ne']; ring
    rw [hbr]
    exact (mul_le_mul_of_nonneg_right (descent_rate_upper_bound hη hu_ge) hL_pos.le).trans_eq
      (mul_comm _ _)
  have hGood_le : μ.real GoodPrev ≤ μ.real (eventFu n (t - 1)) :=
    measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  calc μ.real (eventFu n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
          {ω | alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x})
      ≤ μ.real (GoodPrev ∩
          {ω | 0 ≤ (∑ y ∈ Finset.univ.erase x,
                if (ω (t : ℤ)).Adj x y then lam * Z ω y else 0) +
              (-lam * (1 + δ) * m ω)}) := measureReal_mono hsub_x (measure_ne_top _ _)
    _ ≤ μ.real GoodPrev * Real.exp (-bennettRate δ * (η * Real.log (n : ℝ) / (2 * u))) := hstar
    _ ≤ μ.real (eventFu n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ)) :=
        mul_le_mul hGood_le hexp_le (Real.exp_pos _).le measureReal_nonneg

/-- **Joint upper-envelope descent bound**: for $\eta > 50$, there exists $\rho > 2 + \beta$
such that for all sufficiently large $n$ and every $t \in \{0, \dots, n^2\}$,
$\mathbf{P}(F_{u, t - 1} \cap F_{u, t}^c \cap D_t) \le \mathbf{P}(F_{u, t - 1}) n^{-\rho}$. -/
theorem descentLemma_joint {η : ℝ} (hη : 50 < η) :
    ∃ ρ > 2 + erBeta, ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Finset.Icc 0 (n ^ 2),
      (dynamicERMeasure η n).real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ≤
        (dynamicERMeasure η n).real (eventFu n (t - 1)) * (n : ℝ) ^ (-ρ) := by
  refine ⟨24 / 10, by rw [erBeta_def]; norm_num, ?_⟩
  have hη_pos : 0 < η := by linarith
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [erEdgeProb_eq_of_large hη_pos, ae_exists_hasRankOneLimitAt_dynamicER hη_pos,
    ae_erTargetDist_le_half hη_pos, alpha2Seq_step_le,
    eventually_ge_atTop (10000 : ℕ), (tendsto_atTop.mp hlog_nat) 1] with
      n hp hae_lim hae_half hstep hn10000 hL1 t _
  set μ := dynamicERMeasure η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases ht11 : (t : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)
  · have hhalf_seq : alpha2Seq n t = (n : ℝ) / 2 := alpha2Seq_eq_half_of_le n t ht11
    have hzero_compl : μ.real (eventFu n t)ᶜ = 0 := by
      have hae_fu : ∀ᵐ ω ∂μ, ω ∈ eventFu n t := by
        filter_upwards [hae_half] with ω hω
        rw [mem_eventFu_iff]; intro x
        rw [hhalf_seq, show ((n : ℝ) / 2) / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne']]
        exact hω (t : ℤ) x
      have h0 : μ (eventFu n t)ᶜ = 0 := ae_iff.mp hae_fu
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hle0 : μ.real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ≤ 0 :=
      (measureReal_mono (Set.inter_subset_right.trans Set.inter_subset_left)
        (measure_ne_top _ _)).trans_eq hzero_compl
    exact hle0.trans (mul_nonneg measureReal_nonneg (Real.rpow_nonneg hn_pos.le _))
  · push Not at ht11
    let Ω₀ : Set (ℤ → SimpleGraph (Fin n)) :=
      {ω | (∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) ∧
        (∀ u : ℤ, ∀ x : Fin n, erTargetDist n ω u x ≤ 1 / 2)}
    have hcov : eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t) ∩ Ω₀ ⊆
        ⋃ x : Fin n, eventFu n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
          {ω | alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x} := by
      rintro ω ⟨⟨hFu_prev, hFu_c, hD⟩, hΩ⟩
      simp only [Set.mem_compl_iff, eventFu_def, Set.mem_ofPred_eq, not_forall, not_le] at hFu_c
      obtain ⟨x, hx⟩ := hFu_c
      exact Set.mem_iUnion.mpr ⟨x, ⟨⟨hFu_prev, hD⟩, hΩ⟩, hx⟩
    calc μ.real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t))
        ≤ μ.real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t) ∩ Ω₀) :=
            measureReal_le_of_ae μ (hae_lim.and hae_half)
      _ ≤ μ.real (⋃ x : Fin n, eventFu n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
              {ω | alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x}) :=
            measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ x : Fin n, μ.real (eventFu n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
              {ω | alpha2Seq n t / (n : ℝ) < erTargetDist n ω (t : ℤ) x}) :=
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _x : Fin n, μ.real (eventFu n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦
              descent_per_vertex_bound hη hp hstep hn10000 hL1 ht11 x
      _ = (n : ℝ) * (μ.real (eventFu n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = μ.real (eventFu n (t - 1)) * (n : ℝ) ^ (-(24 / 10 : ℝ)) := by
            rw [← mul_assoc, mul_comm (n : ℝ) _, mul_assoc]
            congr 1; nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num

/-- **Conditional upper-envelope descent lemma**: for $\eta > 50$, there exists $\rho > 2 + \beta$
such that for all sufficiently large $n$ and every $t \in \{0, \dots, n^2\}$,
$\mathbf{P}(F_{u, t}^c \cap D_t \mid F_{u, t - 1}) \le n^{-\rho}$. -/
theorem descentLemma {η : ℝ} (hη : 50 < η) :
    ∃ ρ > 2 + erBeta, ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Finset.Icc 0 (n ^ 2),
      ((dynamicERMeasure η n)[|eventFu n (t - 1)]).real ((eventFu n t)ᶜ ∩ eventD η n t) ≤
        (n : ℝ) ^ (-ρ) := by
  obtain ⟨ρ, hρ, hev⟩ := descentLemma_joint hη
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hev] with n hn t ht
  set μ := dynamicERMeasure η n
  set B := eventFu n (t - 1)
  set A := (eventFu n t)ᶜ ∩ eventD η n t
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, Measure.restrict_apply' (measurableSet_eventFu n (t - 1)),
    Set.inter_comm A B]
  by_cases hB0 : μ B = 0
  · have hBA0 : μ (B ∩ A) = 0 := measure_mono_null Set.inter_subset_left hB0
    rw [hB0, hBA0, ENNReal.toReal_zero, mul_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · have hB_ne : (μ B).toReal ≠ 0 := (ENNReal.toReal_pos hB0 (measure_ne_top μ B)).ne'
    have hjoint : (μ (B ∩ A)).toReal ≤ (μ B).toReal * (n : ℝ) ^ (-ρ) := by
      simpa [measureReal_def] using hn t ht
    rw [ENNReal.toReal_inv]
    calc (μ B).toReal⁻¹ * (μ (B ∩ A)).toReal
        ≤ (μ B).toReal⁻¹ * ((μ B).toReal * (n : ℝ) ^ (-ρ)) :=
          mul_le_mul_of_nonneg_left hjoint (inv_nonneg.mpr (ENNReal.toReal_nonneg))
      _ = (n : ℝ) ^ (-ρ) := by rw [← mul_assoc, inv_mul_cancel₀ hB_ne, one_mul]
end DescentLemma
/-! ### 4. Lower-Envelope Ascent Lemma -/
section AscentLemma

private lemma ascent_per_vertex_bound {η : ℝ} (hη : 50 < η) {n t : ℕ}
    (hp : (erEdgeProb η n : ℝ) = η * Real.log (n : ℝ) / ((n : ℝ) - 1))
    (ha2_prev : alpha2Seq n (t - 1) = erAlpha2Star)
    (ha1_step : ∀ t : ℕ, (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ) →
      alpha1Seq η n t ≤ (1 + erEps) * alpha1Seq η n (t - 1))
    (ha1_star : ∀ t : ℕ, alpha1Seq η n t ≤ erAlpha1Star)
    (hrate : let γ := 1 - 4 * (1 + 2 * erEps) * erAlpha1Star
      (34 / 10 : ℝ) ≤ (γ ^ 2 / 2) * (η / erAlpha2Star) * (1 - erAlpha2Star / (n : ℝ)))
    (hn1000 : 1000 ≤ n) (hL1 : 1 ≤ Real.log (n : ℝ))
    (ht12 : (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ)) (x : Fin n) :
    let Ω₀ : Set (ℤ → SimpleGraph (Fin n)) :=
      {ω | (∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) ∧
        (∀ u : ℤ, ∀ x : Fin n, erTargetDist n ω u x ≤ 1 / 2)}
    (dynamicERMeasure η n).real (eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
      {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)}) ≤
    (dynamicERMeasure η n).real (eventF η n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ)) := by
  classical
  intro Ω₀; set μ := dynamicERMeasure η n
  have hη_pos : 0 < η := by linarith
  have hc1_pos : 0 < erC1 η := by rw [erC1_def]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    linarith
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have ht1 : 1 ≤ t := Nat.cast_pos.mp ((Real.rpow_nonneg hn_pos.le _).trans_lt ht12)
  have hstar_pos : (0 : ℝ) < erAlpha2Star := by rw [erAlpha2Star_def]; norm_num
  let γ : ℝ := 1 - 4 * (1 + 2 * erEps) * erAlpha1Star
  have hγ_val : γ = 619999 / 625000 := by dsimp only [γ]; rw [erEps_def, erAlpha1Star_def]; norm_num
  have hγ0 : 0 < γ := by rw [hγ_val]; norm_num
  have hγ1 : γ < 1 := by rw [hγ_val]; norm_num
  let C_exp : ℝ := -(γ ^ 2 / 2) * (η * Real.log (n : ℝ) / erAlpha2Star) *
    (1 - erAlpha2Star / (n : ℝ))
  let GoodPrevF : Set (ℤ → SimpleGraph (Fin n)) := eventF η n (t - 1) ∩
    {ω | (∀ y : Fin n, 0 ≤ erTargetDist n ω ((t - 1 : ℕ) : ℤ) y) ∧
      (∑ y : Fin n, erTargetDist n ω ((t - 1 : ℕ) : ℤ) y = 1)}
  let Z : (ℤ → SimpleGraph (Fin n)) → Fin n → ℝ := fun ω y ↦
    ((n - 1 : ℝ) / erAlpha2Star) * erTargetDist n ω ((t - 1 : ℕ) : ℤ) y
  let m : (ℤ → SimpleGraph (Fin n)) → ℝ := fun ω ↦
    (η * Real.log (n : ℝ) / erAlpha2Star) * (1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x)
  have hGood_meas : MeasurableSet GoodPrevF :=
    (measurableSet_eventF η n (t - 1)).inter (measurableSet_probDist_at n ((t - 1 : ℕ) : ℤ))
  have hZ_bounds : ∀ {ω}, ω ∈ GoodPrevF → ∀ y : Fin n, 0 ≤ Z ω y ∧ Z ω y ≤ 1 := fun hω y ↦
    scaled_targetDist_mem_Icc hstar_pos (by linarith) hω.2.1 (fun z ↦ by
      simpa [ha2_prev] using (mem_eventFu_iff.mp (mem_eventF_iff.mp hω.1).1) z) y
  have hsub_x : eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
        {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)} ⊆
      GoodPrevF ∩
        {ω | 0 ≤ (∑ y ∈ Finset.univ.erase x,
              if (ω (t : ℤ)).Adj x y then -γ * Z ω y else 0) + (γ * (1 - γ) * m ω)} := by
    rintro ω ⟨⟨⟨hF_prev, hD⟩, hΩ⟩, hgt_x⟩
    change erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ) at hgt_x
    have hlim_prev := hΩ.1 ((t - 1 : ℕ) : ℤ)
    refine ⟨⟨hF_prev, hlim_prev.1.nonneg, hlim_prev.1.sum_eq_one⟩, ?_⟩
    have hstep_lo := erTargetDist_step_lower_of_eventD ht1 (by positivity)
      hlim_prev (hΩ.1 (t : ℤ)) hD x
    have hx_prev_lo : alpha1Seq η n (t - 1) / (n : ℝ) ≤
        erTargetDist n ω ((t - 1 : ℕ) : ℤ) x :=
      (mem_eventFl_iff.mp (mem_eventF_iff.mp hF_prev).2) x
    have hlt_comb : (1 / 2 : ℝ) * (alpha1Seq η n (t - 1) / (n : ℝ)) +
        (1 / (2 * erC2 η * Real.log (n : ℝ))) * ∑ y ∈ Finset.univ.erase x,
          (if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0) <
        alpha1Seq η n t / (n : ℝ) := by linarith
    have hc2_ne : erC2 η ≠ 0 := by rw [erC2_def]; positivity
    have hmul_lt := mul_lt_mul_of_pos_left hlt_comb
      (by rw [erC2_def]; positivity :
        0 < 2 * ((n - 1 : ℝ) / erAlpha2Star) * (erC2 η * Real.log (n : ℝ)))
    have hlhs_eq : 2 * ((n - 1 : ℝ) / erAlpha2Star) * (erC2 η * Real.log (n : ℝ)) *
        ((1 / 2 : ℝ) * (alpha1Seq η n (t - 1) / (n : ℝ)) +
          (1 / (2 * erC2 η * Real.log (n : ℝ))) * ∑ y ∈ Finset.univ.erase x,
            (if (ω (t : ℤ)).Adj x y then erTargetDist n ω ((t - 1 : ℕ) : ℤ) y else 0)) =
        ((n - 1 : ℝ) / (n : ℝ)) * (alpha1Seq η n (t - 1) / erAlpha2Star) *
          (erC2 η * Real.log (n : ℝ)) +
          ∑ y ∈ Finset.univ.erase x, if (ω (t : ℤ)).Adj x y then Z ω y else 0 := by
      have hs1 : 2 * ((n - 1 : ℝ) / erAlpha2Star) * (erC2 η * Real.log (n : ℝ)) *
          ((1 / 2 : ℝ) * (alpha1Seq η n (t - 1) / (n : ℝ))) =
          ((n - 1 : ℝ) / (n : ℝ)) * (alpha1Seq η n (t - 1) / erAlpha2Star) *
            (erC2 η * Real.log (n : ℝ)) := by field_simp [hstar_pos.ne', hn_pos.ne']
      have hs2 : 2 * ((n - 1 : ℝ) / erAlpha2Star) * (erC2 η * Real.log (n : ℝ)) *
          (1 / (2 * erC2 η * Real.log (n : ℝ))) = (n - 1 : ℝ) / erAlpha2Star := by
        field_simp [hstar_pos.ne', hL_pos.ne', hc2_ne]
      rw [mul_add, hs1, ← mul_assoc, ← mul_assoc, hs2, ← sum_ite_adj_mul_left]
    have hrhs_eq : 2 * ((n - 1 : ℝ) / erAlpha2Star) * (erC2 η * Real.log (n : ℝ)) *
        (alpha1Seq η n t / (n : ℝ)) =
        ((n - 1 : ℝ) / (n : ℝ)) * (2 * alpha1Seq η n t / erAlpha2Star) *
          (erC2 η * Real.log (n : ℝ)) := by field_simp [hstar_pos.ne', hn_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hmul_lt
    have hdiff_a1 : 2 * alpha1Seq η n t - alpha1Seq η n (t - 1) ≤
        (1 + 2 * erEps) * erAlpha1Star := by
      have h1 := ha1_step t ht12
      have h4 : 0 ≤ 1 + 2 * erEps := by rw [erEps_def]; norm_num
      have h2' := mul_le_mul_of_nonneg_left (ha1_star (t - 1)) h4
      linarith
    have hupper_rhs : ((n - 1 : ℝ) / (n : ℝ)) *
        ((2 * alpha1Seq η n t - alpha1Seq η n (t - 1)) / erAlpha2Star) *
        (erC2 η * Real.log (n : ℝ)) ≤ (1 - γ) * m ω := by
      have hx_up : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ erAlpha2Star / (n : ℝ) := by
        simpa [ha2_prev] using (mem_eventFu_iff.mp (mem_eventF_iff.mp hF_prev).1) x
      have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      have h2n : ((n - 1 : ℝ) / (n : ℝ)) ≤ 2 * (1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x) := by
        have hnum : (n - 1 : ℝ) / (n : ℝ) ≤ 2 * (1 - erAlpha2Star / (n : ℝ)) := by
          rw [erAlpha2Star_def, div_le_iff₀ hn_pos]
          have : 2 * (1 - 7 / (n : ℝ)) * (n : ℝ) = 2 * (n : ℝ) - 14 := by
            field_simp [hn_pos.ne']; ring
          linarith
        linarith
      have h1γ_eq : 1 - γ = 4 * (1 + 2 * erEps) * erAlpha1Star := by dsimp only [γ]; ring
      have hrewrite : ((n - 1 : ℝ) / (n : ℝ)) *
          ((2 * alpha1Seq η n t - alpha1Seq η n (t - 1)) / erAlpha2Star) *
          (erC2 η * Real.log (n : ℝ)) =
          2 * ((2 * alpha1Seq η n t - alpha1Seq η n (t - 1)) *
            (η * Real.log (n : ℝ) / erAlpha2Star)) * ((n - 1 : ℝ) / (n : ℝ)) := by
        rw [erC2_def]; ring
      rw [hrewrite, h1γ_eq]; dsimp only [m]
      have hfac1 : 2 * ((2 * alpha1Seq η n t - alpha1Seq η n (t - 1)) *
          (η * Real.log (n : ℝ) / erAlpha2Star)) ≤
          2 * ((1 + 2 * erEps) * erAlpha1Star * (η * Real.log (n : ℝ) / erAlpha2Star)) := by
        gcongr
      have hfac2 : 0 ≤ 2 * ((1 + 2 * erEps) * erAlpha1Star *
          (η * Real.log (n : ℝ) / erAlpha2Star)) := by
        rw [erEps_def, erAlpha1Star_def]; positivity
      calc 2 * ((2 * alpha1Seq η n t - alpha1Seq η n (t - 1)) *
            (η * Real.log (n : ℝ) / erAlpha2Star)) * ((n - 1 : ℝ) / (n : ℝ))
          ≤ 2 * ((1 + 2 * erEps) * erAlpha1Star * (η * Real.log (n : ℝ) / erAlpha2Star)) *
              ((n - 1 : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hfac1 (by positivity)
        _ ≤ 2 * ((1 + 2 * erEps) * erAlpha1Star * (η * Real.log (n : ℝ) / erAlpha2Star)) *
              (2 * (1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x)) :=
            mul_le_mul_of_nonneg_left h2n hfac2
        _ = 4 * (1 + 2 * erEps) * erAlpha1Star *
              ((η * Real.log (n : ℝ) / erAlpha2Star) *
                (1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x)) := by ring
    have hsub_eq : ((n - 1 : ℝ) / (n : ℝ)) * (2 * alpha1Seq η n t / erAlpha2Star) *
        (erC2 η * Real.log (n : ℝ)) -
        ((n - 1 : ℝ) / (n : ℝ)) * (alpha1Seq η n (t - 1) / erAlpha2Star) *
        (erC2 η * Real.log (n : ℝ)) =
        ((n - 1 : ℝ) / (n : ℝ)) *
        ((2 * alpha1Seq η n t - alpha1Seq η n (t - 1)) / erAlpha2Star) *
        (erC2 η * Real.log (n : ℝ)) := by ring
    change 0 ≤ (∑ y ∈ Finset.univ.erase x,
      if (ω (t : ℤ)).Adj x y then -γ * Z ω y else 0) + (γ * (1 - γ) * m ω)
    rw [sum_ite_adj_mul_left]
    have hlt_sum : ∑ y ∈ Finset.univ.erase x, (if (ω (t : ℤ)).Adj x y then Z ω y else 0) <
        (1 - γ) * m ω := by linarith
    have hγ_mul := mul_le_mul_of_nonneg_left hlt_sum.le hγ0.le
    linarith
  have hstar := dynamicERMeasure_star_exp_le (η := η) (n := n) (t := t)
    (C_bound := γ * (1 - γ) * (η * Real.log (n : ℝ) / erAlpha2Star)) (C_rate := C_exp)
    ht1 hGood_meas
    (fun ω₁ ω₂ hle ↦ by
      have heq := erTargetDist_congr_le hle
      simp only [GoodPrevF, Set.mem_inter_iff, eventF_def, eventFu_def, eventFl_def,
        Set.mem_ofPred_eq, heq])
    x (fun ω y ↦ -γ * Z ω y)
    (fun y ↦ measurable_const.mul (measurable_const.mul
      (measurable_erTargetDist n ((t - 1 : ℕ) : ℤ) y)))
    (fun ω₁ ω₂ y hle ↦ by dsimp only [Z]; rw [erTargetDist_congr_le hle])
    (fun ω ↦ γ * (1 - γ) * m ω)
    (measurable_const.mul (measurable_const.mul
      (measurable_const.sub (measurable_erTargetDist n ((t - 1 : ℕ) : ℤ) x))))
    (fun ω₁ ω₂ hle ↦ by dsimp only [m]; rw [erTargetDist_congr_le hle])
    (fun G ω hω ↦ by
      have hM_nonpos : ∑ y ∈ Finset.univ.erase x, (if G.Adj x y then -γ * Z ω y else 0) ≤ 0 := by
        have hsum_nn : 0 ≤ ∑ y ∈ Finset.univ.erase x, if G.Adj x y then Z ω y else 0 :=
          Finset.sum_nonneg fun y _ ↦ by split_ifs; exacts [(hZ_bounds hω y).1, le_rfl]
        rw [sum_ite_adj_mul_left]; have := mul_nonneg hγ0.le hsum_nn; linarith
      have hm_le : m ω ≤ η * Real.log (n : ℝ) / erAlpha2Star := by
        have : 1 - erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ 1 := by linarith [hω.2.1 x]
        dsimp only [m]
        exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (mul_one _)
      have h1 : 0 ≤ γ * (1 - γ) := mul_nonneg hγ0.le (by linarith)
      calc (∑ y ∈ Finset.univ.erase x, if G.Adj x y then -γ * Z ω y else 0) + γ * (1 - γ) * m ω
          ≤ 0 + γ * (1 - γ) * (η * Real.log (n : ℝ) / erAlpha2Star) :=
            add_le_add hM_nonpos (mul_le_mul_of_nonneg_left hm_le h1)
        _ = _ := zero_add _)
    (fun ω hω ↦ by
      have hp_nn : 0 ≤ (erEdgeProb η n : ℝ) := (erEdgeProb η n).2.1
      have hp_le1 : (erEdgeProb η n : ℝ) ≤ 1 := (erEdgeProb η n).2.2
      have hprod_le : ∏ y ∈ Finset.univ.erase x,
          (1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (-γ * Z ω y)) ≤
          Real.exp ((erEdgeProb η n : ℝ) * (-γ + γ ^ 2 / 2) *
            ∑ y ∈ Finset.univ.erase x, Z ω y) := by
        rw [Finset.mul_sum]
        refine prod_le_exp_sum _ _ _ (fun y _ ↦ by
          have h1p : 0 ≤ 1 - (erEdgeProb η n : ℝ) := sub_nonneg.mpr hp_le1
          have hpexp : 0 ≤ (erEdgeProb η n : ℝ) * Real.exp (-γ * Z ω y) :=
            mul_nonneg hp_nn (Real.exp_pos _).le
          linarith) (fun y _ ↦ ?_)
        obtain ⟨hZy_nn, hZy_le1⟩ := hZ_bounds hω y
        have hexp_neg : Real.exp (-γ * Z ω y) ≤ 1 - γ * Z ω y + (γ * Z ω y) ^ 2 / 2 := by
          simpa [neg_mul] using exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hγ0.le hZy_nn)
        have hsq_le : (γ * Z ω y) ^ 2 / 2 ≤ (γ ^ 2 / 2) * Z ω y := by
          have hsqZ : Z ω y ^ 2 ≤ Z ω y := by rw [sq]; exact mul_le_of_le_one_right hZy_nn hZy_le1
          calc (γ * Z ω y) ^ 2 / 2 = (γ ^ 2 / 2) * Z ω y ^ 2 := by ring
            _ ≤ (γ ^ 2 / 2) * Z ω y := mul_le_mul_of_nonneg_left hsqZ (by positivity)
        have hexp_lin : Real.exp (-γ * Z ω y) ≤ 1 - γ * Z ω y + (γ ^ 2 / 2) * Z ω y :=
          hexp_neg.trans (add_le_add_right hsq_le _)
        calc 1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (-γ * Z ω y)
            ≤ 1 - (erEdgeProb η n : ℝ) +
                (erEdgeProb η n : ℝ) * (1 - γ * Z ω y + (γ ^ 2 / 2) * Z ω y) := by gcongr
          _ = (erEdgeProb η n : ℝ) * (-γ + γ ^ 2 / 2) * Z ω y + 1 := by ring
          _ ≤ Real.exp ((erEdgeProb η n : ℝ) * (-γ + γ ^ 2 / 2) * Z ω y) :=
              Real.add_one_le_exp _
      have hsum_Z : (erEdgeProb η n : ℝ) * (-γ + γ ^ 2 / 2) * ∑ y ∈ Finset.univ.erase x, Z ω y =
          (-γ + γ ^ 2 / 2) * m ω := by
        rw [mul_comm _ (-γ + γ ^ 2 / 2), mul_assoc,
          erEdgeProb_mul_sum_scaled_targetDist hp hn1_pos.ne' hstar_pos.ne' hω.2.2 x]
      calc Real.exp (γ * (1 - γ) * m ω) *
            ∏ y ∈ Finset.univ.erase x,
              (1 - (erEdgeProb η n : ℝ) + (erEdgeProb η n : ℝ) * Real.exp (-γ * Z ω y))
          ≤ Real.exp (γ * (1 - γ) * m ω) * Real.exp ((-γ + γ ^ 2 / 2) * m ω) :=
            mul_le_mul_of_nonneg_left (hprod_le.trans_eq (congrArg Real.exp hsum_Z))
              (Real.exp_pos _).le
        _ = Real.exp (-(γ ^ 2 / 2) * m ω) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp C_exp := by
            apply Real.exp_le_exp.mpr
            have hx_le : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x ≤ erAlpha2Star / (n : ℝ) := by
              simpa [ha2_prev] using (mem_eventFu_iff.mp (mem_eventF_iff.mp hω.1).1) x
            have hm_ge : (η * Real.log (n : ℝ) / erAlpha2Star) * (1 - erAlpha2Star / (n : ℝ)) ≤
                m ω := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            dsimp only [C_exp]; nlinarith [sq_nonneg γ])
  have hexp_le : Real.exp C_exp ≤ (n : ℝ) ^ (-(34 / 10 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]; apply Real.exp_le_exp.mpr
    have hrew : C_exp =
        -((γ ^ 2 / 2) * (η / erAlpha2Star) * (1 - erAlpha2Star / (n : ℝ))) * Real.log (n : ℝ) := by
      dsimp only [C_exp]; ring
    rw [hrew]
    have hr : (34 / 10 : ℝ) ≤
        (γ ^ 2 / 2) * (η / erAlpha2Star) * (1 - erAlpha2Star / (n : ℝ)) := hrate
    nlinarith
  have hGood_le : μ.real GoodPrevF ≤ μ.real (eventF η n (t - 1)) :=
    measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  calc μ.real (eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
          {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)})
      ≤ μ.real (GoodPrevF ∩
          {ω | 0 ≤ (∑ y ∈ Finset.univ.erase x,
                if (ω (t : ℤ)).Adj x y then -γ * Z ω y else 0) +
              (γ * (1 - γ) * m ω)}) := measureReal_mono hsub_x (measure_ne_top _ _)
    _ ≤ μ.real GoodPrevF * Real.exp C_exp := hstar
    _ ≤ μ.real (eventF η n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ)) :=
        mul_le_mul hGood_le hexp_le (Real.exp_pos _).le measureReal_nonneg

private lemma ascentLemmaHelper_large_t {η : ℝ} (hη : 50 < η) :
    ∃ ρ > 2 + erBeta, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ t : ℕ, (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ) → t ≤ n ^ 2 →
        (dynamicERMeasure η n).real ((eventFl η n t)ᶜ ∩ eventF η n (t - 1)) ≤
          (n : ℝ) ^ (-ρ) := by
  have hη_pos : 0 < η := by linarith
  obtain ⟨ρD, hρD_gt, hdeg_ev⟩ := degreeLemma hη
  let mρ : ℝ := min ρD (24 / 10 : ℝ)
  have hmρ_gt : 2 + erBeta < mρ := lt_min hρD_gt (by rw [erBeta_def]; norm_num)
  let ρ : ℝ := (2 + erBeta + mρ) / 2
  have hρ_gt : 2 + erBeta < ρ := by dsimp only [ρ]; linarith
  have hρ_gap : 0 < mρ - ρ := by dsimp only [ρ]; linarith
  refine ⟨ρ, hρ_gt, ?_⟩
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_two : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (mρ - ρ)) atTop atTop :=
    (tendsto_rpow_atTop hρ_gap).comp tendsto_natCast_atTop_atTop
  filter_upwards [erEdgeProb_eq_of_large hη_pos, ae_exists_hasRankOneLimitAt_dynamicER hη_pos,
    ae_erTargetDist_le_half hη_pos, alpha2Seq_eq_star_of_gt, alpha1Seq_step_le hη_pos,
    alpha1Seq_le_star hη_pos, ascent_rate_upper_bound hη,
    hdeg_ev, eventually_ge_atTop (1000 : ℕ), (tendsto_atTop.mp hlog_nat) 1,
    (tendsto_atTop.mp hrpow_two) 2] with
      n hp hae_lim hae_half ha2_star ha1_step ha1_star hrate hdeg hn1000 hL1 hrpow2 t ht12 _
  set μ := dynamicERMeasure η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let Ω₀ : Set (ℤ → SimpleGraph (Fin n)) :=
    {ω | (∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) ∧
      (∀ u : ℤ, ∀ x : Fin n, erTargetDist n ω u x ≤ 1 / 2)}
  have hcov : (eventFl η n t)ᶜ ∩ eventF η n (t - 1) ∩ Ω₀ ⊆
      (⋃ x : Fin n, eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
        {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)}) ∪
      (eventD η n t)ᶜ := by
    rintro ω ⟨⟨hFl_c, hF_prev⟩, hΩ⟩
    by_cases hD : ω ∈ eventD η n t
    · left
      simp only [Set.mem_compl_iff, eventFl_def, Set.mem_ofPred_eq, not_forall, not_le] at hFl_c
      obtain ⟨x, hx⟩ := hFl_c
      exact Set.mem_iUnion.mpr ⟨x, ⟨⟨hF_prev, hD⟩, hΩ⟩, hx⟩
    · right; exact hD
  have hpart_D : μ.real ((eventFl η n t)ᶜ ∩ eventF η n (t - 1)) ≤
      (n : ℝ) ^ (-(24 / 10 : ℝ)) + (n : ℝ) ^ (-ρD) := by
    calc μ.real ((eventFl η n t)ᶜ ∩ eventF η n (t - 1))
        ≤ μ.real ((eventFl η n t)ᶜ ∩ eventF η n (t - 1) ∩ Ω₀) :=
            measureReal_le_of_ae μ (hae_lim.and hae_half)
      _ ≤ μ.real ((⋃ x : Fin n, eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
              {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)}) ∪
            (eventD η n t)ᶜ) := measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ μ.real (⋃ x : Fin n, eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
              {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)}) +
            μ.real (eventD η n t)ᶜ := measureReal_union_le _ _
      _ ≤ (∑ x : Fin n, μ.real (eventF η n (t - 1) ∩ eventD η n t ∩ Ω₀ ∩
              {ω | erTargetDist n ω (t : ℤ) x < alpha1Seq η n t / (n : ℝ)})) +
            (n : ℝ) ^ (-ρD) := add_le_add (measureReal_iUnion_fintype_le _) (hdeg (t : ℤ))
      _ ≤ (∑ _x : Fin n, μ.real (eventF η n (t - 1)) * (n : ℝ) ^ (-(34 / 10 : ℝ))) +
            (n : ℝ) ^ (-ρD) :=
            add_le_add_left (Finset.sum_le_sum fun x _ ↦
              ascent_per_vertex_bound hη hp (ha2_star t ht12).2 ha1_step ha1_star hrate
                hn1000 hL1 ht12 x) _
      _ ≤ (n : ℝ) * (1 * (n : ℝ) ^ (-(34 / 10 : ℝ))) + (n : ℝ) ^ (-ρD) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hF1 := dynamicERMeasure_real_le_one (η := η) (eventF η n (t - 1)); gcongr
      _ = (n : ℝ) ^ (-(24 / 10 : ℝ)) + (n : ℝ) ^ (-ρD) := by
            rw [one_mul]; nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
  have hcombine : (n : ℝ) ^ (-(24 / 10 : ℝ)) + (n : ℝ) ^ (-ρD) ≤ (n : ℝ) ^ (-ρ) := by
    have h1 : (n : ℝ) ^ (-(24 / 10 : ℝ)) ≤ (n : ℝ) ^ (-mρ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
    have h2 : (n : ℝ) ^ (-ρD) ≤ (n : ℝ) ^ (-mρ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
    calc (n : ℝ) ^ (-(24 / 10 : ℝ)) + (n : ℝ) ^ (-ρD) ≤ 2 * (n : ℝ) ^ (-mρ) := by linarith
      _ ≤ (n : ℝ) ^ (mρ - ρ) * (n : ℝ) ^ (-mρ) :=
          mul_le_mul_of_nonneg_right hrpow2 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-ρ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  exact hpart_D.trans hcombine

private lemma ascent_small_t_mem_eventFl {η : ℝ} (hη : 50 < η) {n t : ℕ}
    (hn4 : 4 ≤ n) (hlog_ge : 1 / (4 * η) ≤ Real.log (n : ℝ))
    (ht11 : (n : ℝ) ^ (11 / 10 : ℝ) < (t : ℝ)) (ht12 : (t : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ))
    {ω : ℤ → SimpleGraph (Fin n)} (hC : ω ∈ eventC n t)
    (hO : ω ∈ ⋂ k ∈ Finset.range t, degreeUpperEvent (4 * η) n (k : ℤ))
    (hΩ : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) :
    ω ∈ eventFl η n t := by
  classical
  have hη_pos : 0 < η := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h4η_pos : 0 < 1 / (4 * η) := by positivity
  have hL_pos : 0 < Real.log (n : ℝ) := h4η_pos.trans_le hlog_ge
  have hn_lt_t : n < t := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    exact Nat.cast_lt.mp (h1.trans_lt ht11)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [mem_eventFl_iff]; intro x
  let s : ℤ := ((t - n : ℕ) : ℤ)
  have hs_end : s + ((n - 1 : ℕ) : ℤ) = ((t - 1 : ℕ) : ℤ) := by omega
  have ht_step : ((t - 1 : ℕ) : ℤ) + 1 = (t : ℤ) := by omega
  have hP_raw : ∀ u, IsStochasticMatrix (lazyGraphWalkMatrix (ω u)) :=
    fun u ↦ isStochasticMatrix_lazyGraphWalkMatrix (ω u)
  have hP : ∀ u, IsStochasticMatrix (dynamicERWalkSeq ω u) := fun u ↦ by
    rw [dynamicERWalkSeq_def]; exact hP_raw u
  let c : ℝ := 1 / (8 * η * Real.log (n : ℝ))
  have hc_nn : 0 ≤ c := by positivity
  have hc_le_half : c ≤ 1 / 2 := by
    dsimp only [c]; rw [one_div_le_one_div (by positivity) (by norm_num)]
    have : 8 * η * (1 / (4 * η)) = 2 := by field_simp [hη_pos.ne']; norm_num
    nlinarith
  have hconn_win : ∀ j < Fintype.card (Fin n) - 1, (ω (s + (j : ℤ) + 1)).Connected := by
    intro j hj; rw [Fintype.card_fin] at hj
    have hm_lt : t - n + j + 1 < t := by omega
    have hm_eq : ((t - n + j + 1 : ℕ) : ℤ) = s + (j : ℤ) + 1 := by omega
    rw [← hm_eq]; exact (mem_eventC_iff.mp hC) (t - n + j + 1) hm_lt
  have hadj_win : ∀ j < n - 1, ∀ z v : Fin n,
      (ω (s + (j : ℤ) + 1)).Adj z v → c ≤ dynamicERWalkSeq ω (s + (j : ℤ) + 1) z v := by
    intro j hj z v hzv
    have hm_lt : t - n + j + 1 < t := by omega
    have hm_eq : ((t - n + j + 1 : ℕ) : ℤ) = s + (j : ℤ) + 1 := by omega
    have hmem_O : ω ∈ degreeUpperEvent (4 * η) n ((t - n + j + 1 : ℕ) : ℤ) :=
      Set.mem_iInter₂.mp hO (t - n + j + 1) (Finset.mem_range.mpr hm_lt)
    rw [← hm_eq] at hzv
    rw [← hm_eq, dynamicERWalkSeq_def, lazyGraphWalkMatrix_apply_of_adj _ hzv]
    have hdeg_le : ((ω ((t - n + j + 1 : ℕ) : ℤ)).degree z : ℝ) ≤ 4 * η * Real.log (n : ℝ) :=
      (mem_degreeUpperEvent_iff.mp hmem_O) z
    have hdeg_pos : (0 : ℝ) < ((ω ((t - n + j + 1 : ℕ) : ℤ)).degree z : ℝ) := by
      have : 0 < (ω ((t - n + j + 1 : ℕ) : ℤ)).degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ z v).mpr hzv⟩
      exact_mod_cast this
    dsimp only [c]; rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
  have htrans_ge : ∀ y : Fin n,
      c ^ (n - 1) ≤ inhomogTransition (dynamicERWalkSeq ω) s ((t - 1 : ℕ) : ℤ) y x := by
    intro y
    have hreach : x ∈ dynamicReachable (fun u ↦ ω u) s y (Fintype.card (Fin n) - 1) := by
      rw [dynamicReachable_eq_univ_of_connected (fun u ↦ ω u) s y hconn_win]
      exact Finset.mem_univ x
    rw [Fintype.card_fin] at hreach; rw [← hs_end]
    exact inhomogTransition_ge_pow_of_mem_dynamicReachable (fun u ↦ ω u) (dynamicERWalkSeq ω)
      s y (n - 1) hP hc_nn
      (fun _ _ z ↦ hc_le_half.trans (by
        rw [dynamicERWalkSeq_def]; exact lazyGraphWalkMatrix_self_ge_half _ z))
      hadj_win hreach
  have hprev_ge : c ^ (n - 1) ≤ erTargetDist n ω ((t - 1 : ℕ) : ℤ) x := by
    have hinv := hasRankOneLimitAt_vecMul_inhomogTransition (by omega : s ≤ ((t - 1 : ℕ) : ℤ))
      (hΩ s) (hΩ ((t - 1 : ℕ) : ℤ))
    have hx_eq : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x = ∑ y : Fin n, erTargetDist n ω s y *
        inhomogTransition (dynamicERWalkSeq ω) s ((t - 1 : ℕ) : ℤ) y x := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hinv x
    rw [hx_eq]
    calc c ^ (n - 1) = (∑ y : Fin n, erTargetDist n ω s y) * c ^ (n - 1) := by
          rw [(hΩ s).1.sum_eq_one, one_mul]
      _ = ∑ y : Fin n, erTargetDist n ω s y * c ^ (n - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ y : Fin n, erTargetDist n ω s y *
            inhomogTransition (dynamicERWalkSeq ω) s ((t - 1 : ℕ) : ℤ) y x :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (htrans_ge y) ((hΩ s).1.nonneg y)
  have hcur_ge : c ^ (n - 1) * (1 / 2) ≤ erTargetDist n ω (t : ℤ) x := by
    have hinv := hasRankOneLimitAt_vecMul_inhomogTransition
      (by omega : ((t - 1 : ℕ) : ℤ) ≤ (t : ℤ)) (hΩ ((t - 1 : ℕ) : ℤ)) (hΩ (t : ℤ))
    rw [← ht_step] at hinv; rw [inhomogTransition_add_one, dynamicERWalkSeq_def, ht_step] at hinv
    have hx_eq : erTargetDist n ω (t : ℤ) x = ∑ y : Fin n,
        erTargetDist n ω ((t - 1 : ℕ) : ℤ) y * lazyGraphWalkMatrix (ω (t : ℤ)) y x := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hinv x
    rw [hx_eq]
    have hsingle : erTargetDist n ω ((t - 1 : ℕ) : ℤ) x * lazyGraphWalkMatrix (ω (t : ℤ)) x x ≤
        ∑ y : Fin n, erTargetDist n ω ((t - 1 : ℕ) : ℤ) y * lazyGraphWalkMatrix (ω (t : ℤ)) y x :=
      Finset.single_le_sum (fun y _ ↦ mul_nonneg ((hΩ ((t - 1 : ℕ) : ℤ)).1.nonneg y)
        ((hP_raw (t : ℤ)).nonneg y x)) (Finset.mem_univ x)
    calc c ^ (n - 1) * (1 / 2) ≤
          erTargetDist n ω ((t - 1 : ℕ) : ℤ) x * lazyGraphWalkMatrix (ω (t : ℤ)) x x :=
        mul_le_mul hprev_ge (lazyGraphWalkMatrix_self_ge_half (ω (t : ℤ)) x) (by norm_num)
          ((hΩ ((t - 1 : ℕ) : ℤ)).1.nonneg x)
      _ ≤ _ := hsingle
  have hbase_le : alpha1Seq η n t / (n : ℝ) ≤ c ^ (n - 1) * (1 / 2) := by
    rw [alpha1Seq_eq_base_of_mem η n t ht11 ht12,
      show ((n : ℝ) / (16 * η * Real.log (n : ℝ)) ^ (n - 1)) / (n : ℝ) =
        (1 / (16 * η * Real.log (n : ℝ))) ^ (n - 1) by rw [one_div_pow]; field_simp [hn_pos.ne']]
    have hhalf_pow : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n - 1)).trans_eq (pow_one _)
    calc (1 / (16 * η * Real.log (n : ℝ))) ^ (n - 1)
        = (c * (1 / 2)) ^ (n - 1) := by dsimp only [c]; congr 1; ring
      _ = c ^ (n - 1) * (1 / 2 : ℝ) ^ (n - 1) := mul_pow _ _ _
      _ ≤ c ^ (n - 1) * (1 / 2) := mul_le_mul_of_nonneg_left hhalf_pow (pow_nonneg hc_nn _)
  exact hbase_le.trans hcur_ge

private lemma ascentLemmaHelper_small_t {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) →
      (dynamicERMeasure η n).real ((eventFl η n t)ᶜ ∩ eventC n t) ≤
        (n : ℝ) ^ (-(235 / 100 : ℝ)) := by
  have hη_pos : 0 < η := by linarith
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ae_exists_hasRankOneLimitAt_dynamicER hη_pos,
    degreeUpperEvent_compl_le hη_pos (by linarith : η < 4 * η),
    eventually_ge_atTop (4 : ℕ), (tendsto_atTop.mp hlog_nat) (1 / (4 * η))] with
      n hae_lim hdeg_up hn4 hlog_ge t ht12
  set μ := dynamicERMeasure η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases ht11 : (t : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)
  · have hzero_seq : alpha1Seq η n t = 0 := alpha1Seq_eq_zero_of_le η n t ht11
    have hzero_compl : μ.real (eventFl η n t)ᶜ = 0 := by
      have hae_fl : ∀ᵐ ω ∂μ, ω ∈ eventFl η n t := by
        filter_upwards [hae_lim] with ω hω
        rw [mem_eventFl_iff]; intro x; rw [hzero_seq, zero_div]; exact (hω (t : ℤ)).1.nonneg x
      have h0 : μ (eventFl η n t)ᶜ = 0 := ae_iff.mp hae_fl
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hle0 : μ.real ((eventFl η n t)ᶜ ∩ eventC n t) ≤ 0 :=
      (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans_eq hzero_compl
    exact hle0.trans (Real.rpow_nonneg hn_pos.le _)
  · push Not at ht11
    have ht_le_sq : t ≤ n ^ 2 := by
      have h1 : (n : ℝ) ^ (12 / 10 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      exact Nat.cast_le.mp (ht12.trans h1)
    let O : Set (ℤ → SimpleGraph (Fin n)) :=
      ⋂ k ∈ Finset.range t, degreeUpperEvent (4 * η) n (k : ℤ)
    have hO_compl : μ.real Oᶜ ≤ (n : ℝ) ^ (-(235 / 100 : ℝ)) := by
      have hcompl_eq : Oᶜ = ⋃ k ∈ Finset.range t, (degreeUpperEvent (4 * η) n (k : ℤ))ᶜ := by
        ext ω; simp [O]
      have hbr : (9 / 4 : ℝ) ≤ bennettRate (4 * η / η - 1) := by
        rw [show 4 * η / η - 1 = 3 by field_simp [hη_pos.ne']; norm_num]
        have h := bernstein_rate_le_bennettRate (by norm_num : (0 : ℝ) ≤ 3); linarith
      have hexp_le : 1 - η * bennettRate (4 * η / η - 1) ≤ -111 := by nlinarith
      calc μ.real Oᶜ ≤ ∑ k ∈ Finset.range t, μ.real (degreeUpperEvent (4 * η) n (k : ℤ))ᶜ := by
            rw [hcompl_eq]; exact measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range t, (n : ℝ) ^ (1 - η * bennettRate (4 * η / η - 1)) :=
            Finset.sum_le_sum fun k _ ↦ hdeg_up (k : ℤ)
        _ = (t : ℝ) * (n : ℝ) ^ (1 - η * bennettRate (4 * η / η - 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((n ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (-111 : ℝ) :=
            mul_le_mul (by exact_mod_cast ht_le_sq) (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le)
              (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ = (n : ℝ) ^ (-109 : ℝ) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (-(235 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    let Ω₁ : Set (ℤ → SimpleGraph (Fin n)) :=
      {ω | ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)}
    have hcov : (eventFl η n t)ᶜ ∩ eventC n t ∩ Ω₁ ⊆ Oᶜ := by
      rintro ω ⟨⟨hFl_c, hC⟩, hΩ⟩ hO
      exact hFl_c (ascent_small_t_mem_eventFl hη hn4 hlog_ge ht11 ht12 hC hO hΩ)
    calc μ.real ((eventFl η n t)ᶜ ∩ eventC n t)
        ≤ μ.real ((eventFl η n t)ᶜ ∩ eventC n t ∩ Ω₁) := measureReal_le_of_ae μ hae_lim
      _ ≤ μ.real Oᶜ := measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ (n : ℝ) ^ (-(235 / 100 : ℝ)) := hO_compl

/-- **Lower-envelope ascent lemma**: for $\eta > 50$, there exists $\rho > 2 + \beta$ such that
for all sufficiently large $n$, $\mathbf{P}(F_{l, t}^c \cap F_{t - 1}) \le n^{-\rho}$ for
$n^{1.2} < t \le n^2$ and $\mathbf{P}(F_{l, t}^c \cap C_t) \le n^{-\rho}$ for $t \le n^{1.2}$. -/
theorem ascentLemmaHelper {η : ℝ} (hη : 50 < η) :
    ∃ ρ > 2 + erBeta, ∀ᶠ n : ℕ in Filter.atTop,
      (∀ t : ℕ, (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ) → t ≤ n ^ 2 →
        (dynamicERMeasure η n).real ((eventFl η n t)ᶜ ∩ eventF η n (t - 1)) ≤ (n : ℝ) ^ (-ρ)) ∧
      (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) →
        (dynamicERMeasure η n).real ((eventFl η n t)ᶜ ∩ eventC n t) ≤ (n : ℝ) ^ (-ρ)) := by
  obtain ⟨ρ₁, hρ₁, hlarge_ev⟩ := ascentLemmaHelper_large_t hη
  refine ⟨min ρ₁ (235 / 100), lt_min hρ₁ (by rw [erBeta_def]; norm_num), ?_⟩
  filter_upwards [hlarge_ev, ascentLemmaHelper_small_t hη, eventually_ge_atTop (1 : ℕ)] with
    n hlarge hsmall hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  refine ⟨fun t ht12 htsq ↦ (hlarge t ht12 htsq).trans ?_, fun t ht12 ↦ (hsmall t ht12).trans ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg (min_le_left _ _))
  · exact Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg (min_le_right _ _))

end AscentLemma
/-! ### 5. Target Distribution Concentration and Stationary Window Corollary -/
section TargetDistConcentration
private lemma measureReal_biUnion_compl_le_telescoping {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : ℕ → Set α) (T : ℕ) :
    μ.real (⋃ t ∈ Finset.Icc 0 T, (E t)ᶜ) ≤
      μ.real (E 0)ᶜ + ∑ t ∈ Finset.Icc 1 T, μ.real (E (t - 1) ∩ (E t)ᶜ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hIcc_succ : Finset.Icc 0 (T + 1) = insert (T + 1) (Finset.Icc 0 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub : (⋃ t ∈ Finset.Icc 0 (T + 1), (E t)ᶜ) ⊆
        (⋃ t ∈ Finset.Icc 0 T, (E t)ᶜ) ∪ (E T ∩ (E (T + 1))ᶜ) := by
      rw [hIcc_succ]; intro ω hω
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hω
      rcases hω with ⟨t, rfl | ht, hEt⟩
      · by_cases hET : ω ∈ E T
        · exact Or.inr ⟨hET, hEt⟩
        · exact Or.inl (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le T, le_rfl⟩) hET)
      · exact Or.inl (Set.mem_biUnion ht hEt)
    have hIcc1_succ : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc μ.real (⋃ t ∈ Finset.Icc 0 (T + 1), (E t)ᶜ)
        ≤ μ.real ((⋃ t ∈ Finset.Icc 0 T, (E t)ᶜ) ∪ (E T ∩ (E (T + 1))ᶜ)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real (⋃ t ∈ Finset.Icc 0 T, (E t)ᶜ) + μ.real (E T ∩ (E (T + 1))ᶜ) :=
          measureReal_union_le _ _
      _ ≤ μ.real (E 0)ᶜ + ∑ t ∈ Finset.Icc 1 T, μ.real (E (t - 1) ∩ (E t)ᶜ) +
            μ.real (E T ∩ (E (T + 1))ᶜ) := add_le_add_left ih _
      _ = μ.real (E 0)ᶜ + ∑ t ∈ Finset.Icc 1 (T + 1), μ.real (E (t - 1) ∩ (E t)ᶜ) := by
          rw [hIcc1_succ, Finset.sum_insert (by simp : T + 1 ∉ Finset.Icc 1 T),
            Nat.add_sub_cancel]; ring

/-- **Target distribution concentration with explicit envelope sequences**: for $\eta > 50$
and all sufficiently large $n$, with probability at least $1 - n^{-\beta}$, every
$t \in \{0, \dots, n^2\}$ and $x \in \mathrm{Fin}\,n$ satisfy
$\alpha_1^{(t)} / n \le \pi_t(x) \le \alpha_2^{(t)} / n$. -/
theorem PiConcProp_explicit {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - (n : ℝ) ^ (-erBeta) ≤
        (dynamicERMeasure η n).real
          {ω | ∀ t ∈ Finset.Icc 0 (n ^ 2), ∀ x : Fin n,
            alpha1Seq η n t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
            erTargetDist n ω (t : ℤ) x ≤ alpha2Seq n t / (n : ℝ)} := by
  classical
  have hη_pos : 0 < η := by linarith
  obtain ⟨ρ₁, hρ₁, hdesc⟩ := descentLemma_joint hη
  obtain ⟨ρ₂, hρ₂, hdeg⟩ := degreeLemma hη
  obtain ⟨ρ₃, hρ₃, hasc⟩ := ascentLemmaHelper hη
  let ρ₀ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ (η / 2 - 4))
  have hρ₀_gt : 2 + erBeta < ρ₀ := by
    have hη_exp : 2 + erBeta < η / 2 - 4 := by rw [erBeta_def]; linarith
    exact lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ hη_exp)
  have hgap : 0 < ρ₀ - 2 - erBeta := by linarith
  have hrpow_four : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ρ₀ - 2 - erBeta)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [ae_exists_hasRankOneLimitAt_dynamicER hη_pos,
    ae_erTargetDist_le_half hη_pos, hdesc, hdeg, hasc, connectedGraphLemma hη,
    eventually_ge_atTop (2 : ℕ), (tendsto_atTop.mp hrpow_four) 4] with
      n hae_lim hae_half hdesc_n hdeg_n hasc_n hconn_n hn2 hrpow4
  set μ := dynamicERMeasure η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let GoodAll : Set (ℤ → SimpleGraph (Fin n)) := ⋂ t ∈ Finset.Icc 0 (n ^ 2), eventF η n t
  have hGood_eq : {ω | ∀ t ∈ Finset.Icc 0 (n ^ 2), ∀ x : Fin n,
      alpha1Seq η n t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
      erTargetDist n ω (t : ℤ) x ≤ alpha2Seq n t / (n : ℝ)} = GoodAll := by
    ext ω; simp only [GoodAll, Set.mem_ofPred_eq, Set.mem_iInter, eventF_def, eventFu_def,
      eventFl_def, Set.mem_inter_iff]; aesop
  have hGood_meas : MeasurableSet GoodAll :=
    Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_eventF η n t
  have h0_compl : μ.real (eventF η n 0)ᶜ = 0 := by
    have hae0 : ∀ᵐ ω ∂μ, ω ∈ eventF η n 0 := by
      filter_upwards [hae_lim, hae_half] with ω hlim hhalf
      rw [mem_eventF_iff]; refine ⟨?_, ?_⟩
      · rw [mem_eventFu_iff]; intro x
        rw [alpha2Seq_zero, show ((n : ℝ) / 2) / (n : ℝ) = 1 / 2 by field_simp [hn_pos.ne']]
        exact hhalf 0 x
      · rw [mem_eventFl_iff]; intro x
        rw [alpha1Seq_zero, zero_div]; exact (hlim 0).1.nonneg x
    have h0 : μ (eventF η n 0)ᶜ = 0 := ae_iff.mp hae0
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hstep_bd : ∀ t ∈ Finset.Icc 1 (n ^ 2),
      μ.real (eventF η n (t - 1) ∩ (eventF η n t)ᶜ) ≤ 4 * (n : ℝ) ^ (-ρ₀) := by
    intro t ht; obtain ⟨ht1, htsq⟩ := Finset.mem_Icc.mp ht
    have ht_Icc0 : t ∈ Finset.Icc 0 (n ^ 2) := Finset.mem_Icc.mpr ⟨Nat.zero_le t, htsq⟩
    have hsplit : eventF η n (t - 1) ∩ (eventF η n t)ᶜ ⊆
        (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ∪ (eventD η n t)ᶜ ∪
        (eventF η n (t - 1) ∩ (eventFl η n t)ᶜ) := by
      rintro ω ⟨hF_prev, hF_c⟩
      obtain ⟨hFu_prev, hFl_prev⟩ := mem_eventF_iff.mp hF_prev
      by_cases hFu_c : ω ∈ (eventFu n t)ᶜ
      · by_cases hD : ω ∈ eventD η n t
        · left; left; exact ⟨hFu_prev, hFu_c, hD⟩
        · left; right; exact hD
      · right
        exact ⟨mem_eventF_iff.mpr ⟨hFu_prev, hFl_prev⟩,
          fun hFl ↦ hF_c (mem_eventF_iff.mpr ⟨not_not.mp hFu_c, hFl⟩)⟩
    have hup_bd : μ.real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ≤
        (n : ℝ) ^ (-ρ₀) := by
      have h1 : μ.real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ≤
          μ.real (eventFu n (t - 1)) * (n : ℝ) ^ (-ρ₁) := hdesc_n t ht_Icc0
      have h2 : μ.real (eventFu n (t - 1)) ≤ 1 := dynamicERMeasure_real_le_one _
      have h3 : (n : ℝ) ^ (-ρ₁) ≤ (n : ℝ) ^ (-ρ₀) := Real.rpow_le_rpow_of_exponent_le hn1
        (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
      nlinarith [Real.rpow_nonneg hn_pos.le (-ρ₁)]
    have hdeg_bd : μ.real (eventD η n t)ᶜ ≤ (n : ℝ) ^ (-ρ₀) :=
      (hdeg_n (t : ℤ)).trans (Real.rpow_le_rpow_of_exponent_le hn1
        (neg_le_neg ((min_le_left (min ρ₁ ρ₂) _).trans (min_le_right ρ₁ ρ₂))))
    have hlo_bd : μ.real (eventF η n (t - 1) ∩ (eventFl η n t)ᶜ) ≤ 2 * (n : ℝ) ^ (-ρ₀) := by
      have hρ3_le : (n : ℝ) ^ (-ρ₃) ≤ (n : ℝ) ^ (-ρ₀) := Real.rpow_le_rpow_of_exponent_le hn1
        (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
      by_cases ht12 : (n : ℝ) ^ (12 / 10 : ℝ) < (t : ℝ)
      · rw [Set.inter_comm]; have h1 := hasc_n.1 t ht12 htsq
        have h3 : 0 ≤ (n : ℝ) ^ (-ρ₀) := Real.rpow_nonneg hn_pos.le _; linarith
      · push Not at ht12
        have hsub_c : eventF η n (t - 1) ∩ (eventFl η n t)ᶜ ⊆
            ((eventFl η n t)ᶜ ∩ eventC n t) ∪ (eventC n t)ᶜ := by
          rintro ω ⟨_, hFl_c⟩
          exact if hC : ω ∈ eventC n t then Or.inl ⟨hFl_c, hC⟩ else Or.inr hC
        have h1 := hasc_n.2 t ht12
        have h2 := (hconn_n t (by omega) htsq).1.trans (hconn_n t (by omega) htsq).2
        have h4 : (n : ℝ) ^ (-η / 2 + 4) ≤ (n : ℝ) ^ (-ρ₀) := by
          have hexp : -η / 2 + 4 ≤ -ρ₀ := by
            have := (min_le_right (min ρ₁ ρ₂) _).trans (min_le_right ρ₃ (η / 2 - 4)); linarith
          exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
        calc μ.real (eventF η n (t - 1) ∩ (eventFl η n t)ᶜ)
            ≤ μ.real (((eventFl η n t)ᶜ ∩ eventC n t) ∪ (eventC n t)ᶜ) :=
              measureReal_mono hsub_c (measure_ne_top _ _)
          _ ≤ μ.real ((eventFl η n t)ᶜ ∩ eventC n t) + μ.real (eventC n t)ᶜ :=
              measureReal_union_le _ _
          _ ≤ 2 * (n : ℝ) ^ (-ρ₀) := by linarith
    calc μ.real (eventF η n (t - 1) ∩ (eventF η n t)ᶜ)
        ≤ μ.real ((eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ∪ (eventD η n t)ᶜ ∪
            (eventF η n (t - 1) ∩ (eventFl η n t)ᶜ)) := measureReal_mono hsplit (measure_ne_top _ _)
      _ ≤ μ.real ((eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) ∪ (eventD η n t)ᶜ) +
            μ.real (eventF η n (t - 1) ∩ (eventFl η n t)ᶜ) := measureReal_union_le _ _
      _ ≤ μ.real (eventFu n (t - 1) ∩ ((eventFu n t)ᶜ ∩ eventD η n t)) +
            μ.real (eventD η n t)ᶜ + μ.real (eventF η n (t - 1) ∩ (eventFl η n t)ᶜ) := by
            gcongr; exact measureReal_union_le _ _
      _ ≤ 4 * (n : ℝ) ^ (-ρ₀) := by linarith
  have hcompl_eq : GoodAllᶜ = ⋃ t ∈ Finset.Icc 0 (n ^ 2), (eventF η n t)ᶜ := by
    ext ω; simp [GoodAll]
  have hcompl_le : μ.real GoodAllᶜ ≤ (n : ℝ) ^ (-erBeta) := by
    rw [hcompl_eq]
    calc μ.real (⋃ t ∈ Finset.Icc 0 (n ^ 2), (eventF η n t)ᶜ)
        ≤ μ.real (eventF η n 0)ᶜ +
            ∑ t ∈ Finset.Icc 1 (n ^ 2), μ.real (eventF η n (t - 1) ∩ (eventF η n t)ᶜ) :=
          measureReal_biUnion_compl_le_telescoping μ (eventF η n) (n ^ 2)
      _ ≤ 0 + ∑ _t ∈ Finset.Icc 1 (n ^ 2), 4 * (n : ℝ) ^ (-ρ₀) := by
          rw [h0_compl]; exact add_le_add_right (Finset.sum_le_sum hstep_bd) 0
      _ = ((n ^ 2 : ℕ) : ℝ) * (4 * (n : ℝ) ^ (-ρ₀)) := by
          rw [zero_add, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ = 4 * (n : ℝ) ^ (2 - ρ₀) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat,
            show (n : ℝ) ^ (2 : ℝ) * (4 * (n : ℝ) ^ (-ρ₀)) =
              4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-ρ₀)) by ring, ← Real.rpow_add hn_pos]; congr 2
      _ ≤ (n : ℝ) ^ (ρ₀ - 2 - erBeta) * (n : ℝ) ^ (2 - ρ₀) :=
          mul_le_mul_of_nonneg_right hrpow4 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-erBeta) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [hGood_eq]
  have hcompl_sub : μ.real GoodAllᶜ = 1 - μ.real GoodAll := by
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hGood_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

/-- **Target distribution concentration**: for $\eta > 50$, there exist constants
$\alpha_1^* \in (0, 1)$, $\alpha_2^* > 1$, and $\beta > 0$ independent of $n$ such that for all
sufficiently large $n$, there exist a monotone sequence $(\alpha_1^{(t)})$ and an antitone
sequence $(\alpha_2^{(t)})$ stabilizing at $\alpha_1^*, \alpha_2^*$ on $[n^2 - n, n^2]$ with
$\mathbf{P}(\forall t \in \{0, \dots, n^2\}, \forall x,\; \alpha_1^{(t)} / n \le \pi_t(x) \le
\alpha_2^{(t)} / n) \ge 1 - n^{-\beta}$. -/
theorem PiConcProp {η : ℝ} (hη : 50 < η) :
    ∃ (α₁Star α₂Star β : ℝ), 0 < α₁Star ∧ α₁Star < 1 ∧ 1 < α₂Star ∧ 0 < β ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∃ (α₁ α₂ : ℕ → ℝ),
          Monotone α₁ ∧ Antitone α₂ ∧
          (∀ t ∈ Finset.Icc (n ^ 2 - n) (n ^ 2), α₁ t = α₁Star ∧ α₂ t = α₂Star) ∧
          1 - (n : ℝ) ^ (-β) ≤
            (dynamicERMeasure η n).real
              {ω | ∀ t ∈ Finset.Icc 0 (n ^ 2), ∀ x : Fin n,
                α₁ t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
                erTargetDist n ω (t : ℤ) x ≤ α₂ t / (n : ℝ)} := by
  refine ⟨erAlpha1Star, erAlpha2Star, erBeta, by rw [erAlpha1Star_def]; norm_num,
    by rw [erAlpha1Star_def]; norm_num, by rw [erAlpha2Star_def]; norm_num,
    by rw [erBeta_def]; norm_num, ?_⟩
  have hrpow8 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (8 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [PiConcProp_explicit hη, alpha1Seq_monotone (by linarith),
    alpha1Seq_eq_star_of_ge (by linarith), alpha2Seq_eq_star_of_gt,
    eventually_ge_atTop (14 : ℕ), (tendsto_atTop.mp hrpow8) 4] with
      n hconc hmono1 ha1_star ha2_star hn14 hn4
  refine ⟨alpha1Seq η n, alpha2Seq n, hmono1, alpha2Seq_antitone hn14, ?_, hconc⟩
  intro t ht; obtain ⟨ht_lo, _⟩ := Finset.mem_Icc.mp ht
  exact ⟨(ha1_star t ht_lo).1,
    (ha2_star t (rpow_twelve_tenths_lt_of_sub_le (by omega : 2 ≤ n) hn4 ht_lo)).1⟩

/-- **Stationary-window target distribution concentration**: for $\eta > 50$ and all
sufficiently large $n$, with probability at least $1 - n^{-\beta}$, every $t \in \{0, \dots, n\}$
and $x \in \mathrm{Fin}\,n$ satisfy
$\alpha_1^* / n \le \pi_t(x) \le \alpha_2^* / n$. -/
theorem piconcequation2 {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - (n : ℝ) ^ (-erBeta) ≤
        (dynamicERMeasure η n).real
          {ω | ∀ t ∈ Finset.Icc 0 n, ∀ x : Fin n,
            erAlpha1Star / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
            erTargetDist n ω (t : ℤ) x ≤ erAlpha2Star / (n : ℝ)} := by
  have hrpow8 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (8 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [PiConcProp_explicit hη, alpha1Seq_eq_star_of_ge (by linarith),
    alpha2Seq_eq_star_of_gt, eventually_ge_atTop (14 : ℕ), (tendsto_atTop.mp hrpow8) 4] with
      n hconc ha1_star ha2_star hn14 hn4
  set μ := dynamicERMeasure η n
  let r : ℤ := -((n ^ 2 - n : ℕ) : ℤ)
  let shift : (ℤ → SimpleGraph (Fin n)) → (ℤ → SimpleGraph (Fin n)) := fun ω s ↦ ω (s + r)
  let E_big : Set (ℤ → SimpleGraph (Fin n)) :=
    {ω | ∀ t ∈ Finset.Icc 0 (n ^ 2), ∀ x : Fin n,
      alpha1Seq η n t / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
      erTargetDist n ω (t : ℤ) x ≤ alpha2Seq n t / (n : ℝ)}
  let E_small : Set (ℤ → SimpleGraph (Fin n)) :=
    {ω | ∀ t ∈ Finset.Icc 0 n, ∀ x : Fin n,
      erAlpha1Star / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
      erTargetDist n ω (t : ℤ) x ≤ erAlpha2Star / (n : ℝ)}
  have hE_big_meas : MeasurableSet E_big := by
    rw [show E_big = ⋂ t ∈ Finset.Icc 0 (n ^ 2), eventF η n t by
      ext ω; simp only [E_big, Set.mem_ofPred_eq, Set.mem_iInter, eventF_def, eventFu_def,
        eventFl_def, Set.mem_inter_iff]; aesop]
    exact Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_eventF η n t
  have hsub : shift ⁻¹' E_big ⊆ E_small := by
    intro ω hω t ht x
    have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
    have hnsq : n ≤ n ^ 2 := (Nat.le_mul_self n).trans_eq (sq n).symm
    let u : ℕ := n ^ 2 - n + t
    have hu_Icc : u ∈ Finset.Icc 0 (n ^ 2) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le u, by dsimp only [u]; omega⟩
    have hu_ge : n ^ 2 - n ≤ u := Nat.le_add_right _ _
    have h12_lt := rpow_twelve_tenths_lt_of_sub_le (by omega : 2 ≤ n) hn4 hu_ge
    have hu_shift : (u : ℤ) + r = (t : ℤ) := by dsimp only [u, r]; omega
    have hmem := hω u hu_Icc x
    rw [erTargetDist_shift, hu_shift, (ha1_star u hu_ge).1, (ha2_star u h12_lt).1] at hmem
    exact hmem
  have hshift_eq : μ.real E_big = μ.real (shift ⁻¹' E_big) := by
    change (μ E_big).toReal = (μ (shift ⁻¹' E_big)).toReal
    rw [(measurePreserving_shift_dynamicERMeasure η n r).measure_preimage
      hE_big_meas.nullMeasurableSet]
  exact hconc.trans (hshift_eq.trans_le (measureReal_mono hsub (measure_ne_top _ _)))
end TargetDistConcentration
end
end Papers.arxiv_2309_14790
