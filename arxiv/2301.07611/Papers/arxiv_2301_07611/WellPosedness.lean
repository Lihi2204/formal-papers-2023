module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07611.CampanatoCaccioppoli
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.Energy
public import Papers.arxiv_2301_07611.FiniteDiff
public import Papers.arxiv_2301_07611.PeriodicLift
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Well-Posedness, $H^2$ Regularity, and Gradient PDE for $PV_e$-and-$M$ Inversion

This module formalizes Section 5 part 1 (`sec:wp`, lines 814–948) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`) under standard Lean
axioms:

1. **Existence and uniqueness (`thm:exist_and_unique`)**:
   `exists_weak_subseq_of_bounded`, `thm_exist_and_unique`, and `uniqueWeakSolution`.
2. **$H^2$ regularity (`lemma:H_2_reg`)**:
   `sum_norm_sq_partialDeriv_partialDeriv_eq_norm_sq_laplacian` and `lemma_H_2_reg`.
3. **Equation satisfied by the gradient (`lemma:eqtn_satisfied_by_gradient`)**:
   `partialDeriv_comm`, `min0_sub_partialDeriv_memH1`, `partialDerivHMinus1`,
   `lemma_eqtn_satisfied_by_gradient`, `A_gradSol`, `F_gradSol`, and
   `eqtn_satisfied_by_gradient_matrix`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set TopologicalSpace Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma twoPi_pos_wp : 0 < 2 * Real.pi := Real.two_pi_pos

private lemma inner_L2_eq_integral_wp (a b : L2Torus) :
    ⟪a, b⟫_ℝ = ∫ x : T3, a x * b x ∂torusMeasure := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma integral_sq_L2_wp (a : L2Torus) :
    ∫ x : T3, (a x) ^ 2 ∂torusMeasure = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2_eq_integral_wp]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-! ### 1. Existence and Uniqueness (`thm:exist_and_unique`) -/

/-- Every norm-bounded sequence in `ZeroMeanH1Dot` admits a weakly convergent subsequence. -/
theorem exists_weak_subseq_of_bounded (p : ℕ → ZeroMeanH1Dot) {R : ℝ}
    (hp : ∀ n : ℕ, ‖p n‖ ≤ R) :
    ∃ (pInf : ZeroMeanH1Dot) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ w : ZeroMeanH1Dot, Tendsto (fun k ↦ ⟪p (σ k), w⟫_ℝ) atTop (𝓝 ⟪pInf, w⟫_ℝ) := by
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ZeroMeanH1Dot) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hsurj (0 : ZeroMeanH1Dot) R)
  obtain ⟨_, ⟨pInf, _, rfl⟩, σ, hσ_mono, hlim⟩ := hseq
    (x := fun n ↦ toWeakSpace ℝ ZeroMeanH1Dot (p n))
    fun n ↦ ⟨p n, _root_.mem_closedBall_zero_iff.2 (hp n), rfl⟩
  refine ⟨pInf, σ, hσ_mono, fun w ↦ ?_⟩
  have hev : Tendsto (fun k ↦ ⟪w, p (σ k)⟫_ℝ) atTop (𝓝 ⟪w, pInf⟫_ℝ) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ ZeroMeanH1Dot).flip
      (innerSL ℝ w)).tendsto (toWeakSpace ℝ ZeroMeanH1Dot pInf)).comp hlim
  rw [show ⟪pInf, w⟫_ℝ = ⟪w, pInf⟫_ℝ from real_inner_comm _ _]
  exact hev.congr fun k ↦ real_inner_comm _ _

/-- The variational energy `energy M PV_e` is bounded below on `ZeroMeanH1Dot`. -/
theorem energy_bddBelow (M : L2Torus) (PV_e : HMinus1) :
    BddBelow (Set.range (energy M PV_e)) := by
  refine ⟨-(3 / 4 : ℝ) * ‖M‖ ^ 2 - 4 * ‖PV_e‖ ^ 2, ?_⟩
  rintro _ ⟨q, rfl⟩
  linarith [energy_coercive M PV_e q, sq_nonneg ‖q‖]

/-- **Existence and uniqueness** (`thm:exist_and_unique`): `energy M PV_e` has a unique global
minimizer in `mathring{H}¹`, which is also the unique weak solution. -/
theorem thm_exist_and_unique (M : L2Torus) (PV_e : HMinus1) :
    ∃! p : ZeroMeanH1Dot,
      (∀ q : ZeroMeanH1Dot, energy M PV_e p ≤ energy M PV_e q) ∧ weakSolution M PV_e p := by
  let E₀ : ℝ := sInf (Set.range (energy M PV_e))
  have hbdd : BddBelow (Set.range (energy M PV_e)) := energy_bddBelow M PV_e
  have hmin_seq : ∀ n : ℕ, ∃ q : ZeroMeanH1Dot,
      E₀ ≤ energy M PV_e q ∧ energy M PV_e q < E₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (lt_add_of_pos_right E₀ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨q, csInf_le hbdd ⟨q, rfl⟩, hq⟩
  choose p hp_ge hp_lt using hmin_seq
  let C : ℝ := max (E₀ + 1 + (3 / 4 : ℝ) * ‖M‖ ^ 2 + 4 * ‖PV_e‖ ^ 2) 0
  have hp_bdd : ∀ n : ℕ, ‖p n‖ ≤ Real.sqrt (16 * C) := fun n ↦ by
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h16 : (1 / 16 : ℝ) * ‖p n‖ ^ 2 ≤ C := by
      linarith [energy_coercive M PV_e (p n), hp_lt n,
        le_max_left (E₀ + 1 + (3 / 4 : ℝ) * ‖M‖ ^ 2 + 4 * ‖PV_e‖ ^ 2) 0]
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨pInf, σ, hσ_mono, hweak⟩ := exists_weak_subseq_of_bounded p hp_bdd
  have hlsc := energy_weak_lsc M PV_e (fun k ↦ p (σ k)) pInf hweak
  have h_up : Tendsto (fun k ↦ E₀ + 1 / (((σ k : ℕ) : ℝ) + 1)) atTop (𝓝 E₀) := by
    simpa using (tendsto_const_nhds (x := E₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop)
  have hlim : Tendsto (fun k ↦ energy M PV_e (p (σ k))) atTop (𝓝 E₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up
      (fun k ↦ hp_ge (σ k)) (fun k ↦ (hp_lt (σ k)).le)
  rw [hlim.liminf_eq] at hlsc
  have hpInf_min : ∀ q : ZeroMeanH1Dot, energy M PV_e pInf ≤ energy M PV_e q := fun q ↦
    hlsc.trans (csInf_le hbdd ⟨q, rfl⟩)
  refine ⟨pInf, ⟨hpInf_min, (isGlobalMin_energy_iff_weakSolution M PV_e pInf).1 hpInf_min⟩,
    fun q ⟨hq_min, _⟩ ↦ ?_⟩
  have heq : energy M PV_e q = energy M PV_e pInf := le_antisymm (hq_min pInf) (hpInf_min q)
  have hsq : ‖q - pInf‖ ^ 2 ≤ 0 := by
    linarith [norm_sub_sq_le_four_mul_energy_sub M PV_e hpInf_min q]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (q - pInf)]))

/-- The unique weak solution / energy minimizer `p ∈ mathring{H}¹` for `(M, PV_e)`. -/
def uniqueWeakSolution (M : L2Torus) (PV_e : HMinus1) : ZeroMeanH1Dot :=
  (thm_exist_and_unique M PV_e).choose

/-- Characterization of `uniqueWeakSolution`. -/
theorem uniqueWeakSolution_def (M : L2Torus) (PV_e : HMinus1) :
    (∀ q : ZeroMeanH1Dot, energy M PV_e (uniqueWeakSolution M PV_e) ≤ energy M PV_e q) ∧
      weakSolution M PV_e (uniqueWeakSolution M PV_e) :=
  (thm_exist_and_unique M PV_e).choose_spec.1

/-- `uniqueWeakSolution M PV_e` is a global minimizer of `energy M PV_e`. -/
theorem isGlobalMin_uniqueWeakSolution (M : L2Torus) (PV_e : HMinus1) :
    ∀ q : ZeroMeanH1Dot, energy M PV_e (uniqueWeakSolution M PV_e) ≤ energy M PV_e q :=
  (uniqueWeakSolution_def M PV_e).1

/-- `uniqueWeakSolution M PV_e` is a weak solution of `PV_e`-and-`M` inversion. -/
theorem weakSolution_uniqueWeakSolution (M : L2Torus) (PV_e : HMinus1) :
    weakSolution M PV_e (uniqueWeakSolution M PV_e) :=
  (uniqueWeakSolution_def M PV_e).2

/-- Any weak solution of `weakSolution M PV_e` equals `uniqueWeakSolution M PV_e`. -/
theorem eq_uniqueWeakSolution_of_weakSolution {M : L2Torus} {PV_e : HMinus1} {p : ZeroMeanH1Dot}
    (hp : weakSolution M PV_e p) : p = uniqueWeakSolution M PV_e :=
  (thm_exist_and_unique M PV_e).choose_spec.2 p
    ⟨(isGlobalMin_energy_iff_weakSolution M PV_e p).2 hp, hp⟩

/-! ### 2. $H^2$ Regularity (`lemma:H_2_reg`) -/

private lemma periodicFreqSq_twoPi_wp (k : Fin 3 → ℤ) :
    periodicFreqSq (2 * Real.pi) k = ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
  rw [periodicFreqSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [twoPi_pos_wp.ne']

private lemma four_mul_sin_sq_half_le_wp (θ : ℝ) : 4 * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma abs_min0_le_wp (s : ℝ) : |min0 s| ≤ |s| := by
  rw [min0_apply]; rcases le_total s 0 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, abs_zero]; exact abs_nonneg s

private lemma memLp_min0_sub_l2_wp (M f : L2Torus) :
    MemLp (fun x : T3 ↦ min0 (M x - f x)) 2 torusMeasure := by
  have hdiff : MemLp (fun x : T3 ↦ M x - f x) 2 torusMeasure := (Lp.memLp M).sub (Lp.memLp f)
  refine MemLp.of_le_mul (c := 1) hdiff
    (lipschitzWith_min0.continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]; exact abs_min0_le_wp _)

private lemma min0DiffL2_eq_integral_inner (M : L2Torus) (p : ZeroMeanH1Dot)
    (g : L2Torus) (hg : (g : T3 → ℝ) =ᵐ[torusMeasure]
      fun x ↦ min0 (M x - (partialDeriv 2 p.toH1).val x)) (v : L2Torus) :
    ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) * v x ∂torusMeasure = ⟪g, v⟫_ℝ := by
  rw [inner_L2_eq_integral_wp]
  exact integral_congr_ae (hg.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma norm_finDiffL2_partialDeriv_sq_le (i j : Fin 3) (h : ℝ) (p : ZeroMeanH1Dot) :
    ‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2 ≤
      ‖finDiffZeroMean i h p‖ ^ 2 := by
  rw [ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
    ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy, finDiffZeroMean_toH1]
  exact (Finset.single_le_sum (f := fun j' : Fin 3 ↦
    ‖PeriodicSobolev.toL2 (partialDeriv j' (finDiffH1 i h p.toH1))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq' (by rw [partialDeriv_finDiffH1])

private lemma integral_abs_mul_le_wp (a b : L2Torus) :
    ∫ x : T3, |a x| * |b x| ∂torusMeasure ≤ ‖a‖ * ‖b‖ := by
  let am := (Lp.memLp a).norm.toLp fun x ↦ ‖a x‖
  let bm := (Lp.memLp b).norm.toLp fun x ↦ ‖b x‖
  have hae : ∫ x : T3, |a x| * |b x| ∂torusMeasure = ⟪am, bm⟫_ℝ := by
    rw [inner_L2_eq_integral_wp]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with x ha hb
    dsimp only [am, bm]; rw [ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
  have hna : ‖am‖ = ‖a‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp a).aestronglyMeasurable, ← Lp.norm_def a]
  have hnb : ‖bm‖ = ‖b‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp b).aestronglyMeasurable, ← Lp.norm_def b]
  rw [hae, ← hna, ← hnb]
  exact (le_abs_self _).trans (abs_real_inner_le_norm am bm)

/-- Parseval identity for the squared $H^2$ seminorm:
$\sum_{i,j} \|\partial_i \partial_j u\|_{L^2}^2 = \|\Delta u\|_{L^2}^2$ for `u : H2Torus`. -/
theorem sum_norm_sq_partialDeriv_partialDeriv_eq_norm_sq_laplacian (pH2 : H2Torus) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖PeriodicSobolev.toL2 (partialDeriv i (partialDeriv j pH2))‖ ^ 2 =
      ‖PeriodicSobolev.toL2 (periodicLaplacianL 3 (2 * Real.pi) 0 pH2)‖ ^ 2 := by
  have hij (i j : Fin 3) : HasSum (fun k : Fin 3 → ℤ ↦
      (2 * Real.pi) ^ 3 * ((k i : ℝ) ^ 2 * (k j : ℝ) ^ 2 *
        (torusCosCoeff pH2.val k ^ 2 + torusSinCoeff pH2.val k ^ 2)))
      (‖PeriodicSobolev.toL2 (partialDeriv i (partialDeriv j pH2))‖ ^ 2) := by
    simp only [PeriodicSobolev.toL2_apply]
    refine (hasSum_norm_sq_periodicBoxMeasure twoPi_pos_wp
      (partialDeriv i (partialDeriv j pH2)).val).congr_fun fun k ↦ ?_
    rw [torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv,
      torusSinCoeff_partialDeriv, torusCosCoeff_partialDeriv]; ring
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ ↦
    hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ ↦ hij i j
  have hlap : HasSum (fun k : Fin 3 → ℤ ↦
      (2 * Real.pi) ^ 3 * (periodicFreqSq (2 * Real.pi) k ^ 2 *
        (torusCosCoeff pH2.val k ^ 2 + torusSinCoeff pH2.val k ^ 2)))
      (‖PeriodicSobolev.toL2 (periodicLaplacianL 3 (2 * Real.pi) 0 pH2)‖ ^ 2) := by
    simp only [PeriodicSobolev.toL2_apply]
    refine (hasSum_norm_sq_periodicBoxMeasure twoPi_pos_wp
      (periodicLaplacianL 3 (2 * Real.pi) 0 pH2).val).congr_fun fun k ↦ ?_
    rw [torusCosCoeff_periodicLaplacianL, torusSinCoeff_periodicLaplacianL]; ring
  refine (hsum.congr_fun fun k ↦ ?_).unique hlap
  rw [periodicFreqSq_twoPi_wp]; simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma torusCoeff_finDiffL2_neg_self (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusCosCoeff (finDiffL2 i (-h) (finDiffL2 i h f)) k =
        4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 * torusCosCoeff f k ∧
      torusSinCoeff (finDiffL2 i (-h) (finDiffL2 i h f)) k =
        4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 * torusSinCoeff f k := by
  have hc := Real.cos_two_mul ((k i : ℝ) * h / 2)
  have hs := Real.sin_two_mul ((k i : ℝ) * h / 2)
  have hcs := Real.cos_sq_add_sin_sq ((k i : ℝ) * h / 2)
  rw [show 2 * ((k i : ℝ) * h / 2) = (k i : ℝ) * h by ring] at hc hs
  have htr : (Real.cos ((k i : ℝ) * h) - 1) ^ 2 + Real.sin ((k i : ℝ) * h) ^ 2 =
      4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 := by
    rw [show Real.cos ((k i : ℝ) * h) - 1 = -2 * Real.sin ((k i : ℝ) * h / 2) ^ 2 by linarith, hs]
    calc _ = 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 *
          (Real.cos ((k i : ℝ) * h / 2) ^ 2 + Real.sin ((k i : ℝ) * h / 2) ^ 2) := by ring
      _ = _ := by rw [hcs, mul_one]
  simp only [torusCosCoeff_finDiffL2, torusSinCoeff_finDiffL2, mul_neg, Real.cos_neg,
    Real.sin_neg]
  exact ⟨by rw [← htr]; ring, by rw [← htr]; ring⟩

private lemma norm_sum_finDiffL2_neg_finDiffL2_le (h : ℝ) (p : ZeroMeanH1Dot) :
    ‖∑ i : Fin 3, finDiffL2 i (-h) (finDiffL2 i h (PeriodicSobolev.toL2 p.toH1))‖ ≤
      |h| * Real.sqrt (∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2) := by
  let u := PeriodicSobolev.toL2 p.toH1
  let D : L2Torus := ∑ i : Fin 3, finDiffL2 i (-h) (finDiffL2 i h u)
  let S2 : ℝ := ∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2
  have hD_sum : HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
      ((∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) ^ 2 *
        (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2))) (‖D‖ ^ 2) := by
    refine (hasSum_norm_sq_periodicBoxMeasure twoPi_pos_wp D).congr_fun fun k ↦ ?_
    simp only [D, Fin.sum_univ_three, torusCosCoeff_add_periodic twoPi_pos_wp,
      torusSinCoeff_add_periodic twoPi_pos_wp, (torusCoeff_finDiffL2_neg_self _ h u k).1,
      (torusCoeff_finDiffL2_neg_self _ h u k).2]; ring
  have hS_term (i j : Fin 3) : HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
      (4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 * (k j : ℝ) ^ 2 *
        (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)))
      (‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2) := by
    refine (hasSum_norm_sq_periodicBoxMeasure twoPi_pos_wp _).congr_fun fun k ↦ ?_
    rw [torusCoeff_sq_finDiffL2, PeriodicSobolev.toL2_apply, torusCosCoeff_partialDeriv,
      torusSinCoeff_partialDeriv]
    simp only [u, PeriodicSobolev.toL2_apply]; ring
  have hS_sum : HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
      ((∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) * (∑ j : Fin 3, (k j : ℝ) ^ 2) *
        (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2))) S2 := by
    have h1 : HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
        ((∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) * (∑ j : Fin 3, (k j : ℝ) ^ 2) *
          (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)))
        (∑ i : Fin 3, ∑ j : Fin 3,
          ‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2) :=
      (hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ ↦
        hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ ↦ hS_term i j).congr_fun
        fun k ↦ by simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rwa [show ∑ i : Fin 3, ∑ j : Fin 3,
        ‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2 = S2 from by
      simp only [S2, ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
        ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy, finDiffZeroMean_toH1,
        partialDeriv_finDiffH1]] at h1
  have hsq : ‖D‖ ^ 2 ≤ h ^ 2 * S2 := by
    refine hasSum_le (fun k ↦ ?_) hD_sum (hS_sum.mul_left (h ^ 2))
    have hsin_le : ∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 ≤
        h ^ 2 * ∑ j : Fin 3, (k j : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (four_mul_sin_sq_half_le_wp ((k i : ℝ) * h)).trans_eq (by ring)
    have hw : 0 ≤ ∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hcs : 0 ≤ torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2 := by positivity
    have hpi : 0 ≤ (2 * Real.pi) ^ 3 := pow_nonneg twoPi_pos_wp.le 3
    calc (2 * Real.pi) ^ 3 * ((∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) ^ 2 *
          (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2))
        = (2 * Real.pi) ^ 3 * (∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) *
            (∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) *
            (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := by ring
      _ ≤ (2 * Real.pi) ^ 3 * (∑ i : Fin 3, 4 * Real.sin ((k i : ℝ) * h / 2) ^ 2) *
            (h ^ 2 * ∑ j : Fin 3, (k j : ℝ) ^ 2) *
            (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := by gcongr
      _ = _ := by ring
  rw [← Real.sqrt_sq (norm_nonneg D)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq_eq_abs])

private lemma finDiff_min0_inner_le (M : H1Torus) (p : ZeroMeanH1Dot) (i : Fin 3) (h : ℝ)
    (g : L2Torus) (hg : (g : T3 → ℝ) =ᵐ[torusMeasure]
      fun x ↦ min0 (M.val x - (partialDeriv 2 p.toH1).val x)) :
    -(1 / 2 : ℝ) * ⟪g, finDiffL2 i (-h)
        (finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1)))⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1))‖ ^ 2 +
        (1 / 2 : ℝ) * (‖finDiffL2 i h (PeriodicSobolev.toL2 M)‖ *
          ‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1))‖) := by
  let d3p := finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1))
  let dM := finDiffL2 i h (PeriodicSobolev.toL2 M)
  rw [← inner_finDiffL2_left i h g d3p, L2.inner_def]
  let ζ : T3 → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1,
    (if (M.val x - (partialDeriv 2 p.toH1).val x) + θ * (dM x - d3p x) < 0 then 1 else 0)
  have hint_lhs : Integrable (fun x : T3 ↦ -(1 / 2 : ℝ) * ⟪d3p x, (finDiffL2 i h g) x⟫_ℝ)
      torusMeasure :=
    (((Lp.memLp d3p).integrable_mul (Lp.memLp (finDiffL2 i h g))).const_mul (-(1 / 2 : ℝ))).congr
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [RCLike.inner_apply, conj_trivial]; ring)
  have h1 : Integrable (fun x : T3 ↦ (d3p x) ^ 2) torusMeasure :=
    ((Lp.memLp d3p).integrable_mul (Lp.memLp d3p)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; rw [sq])
  have h2 : Integrable (fun x : T3 ↦ |dM x| * |d3p x|) torusMeasure :=
    ((Lp.memLp dM).norm.integrable_mul (Lp.memLp d3p).norm).congr
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs])
  have hae_le : (fun x : T3 ↦ -(1 / 2 : ℝ) * ⟪d3p x, (finDiffL2 i h g) x⟫_ℝ) ≤ᵐ[torusMeasure]
      fun x : T3 ↦ (1 / 2 : ℝ) * (d3p x) ^ 2 + (1 / 2 : ℝ) * (|dM x| * |d3p x|) := by
    have hshift := (measurePreserving_add_right_torusMeasure
      (shiftVecTorus i h)).quasiMeasurePreserving.ae_eq_comp hg
    filter_upwards [finDiffL2_apply_ae i h g, finDiffL2_apply_ae i h (PeriodicSobolev.toL2 M),
      finDiffL2_apply_ae i h (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1)), hg, hshift] with
      x hfg hfm hfd hg0 hgs
    dsimp only [Function.comp_apply] at hgs
    have hdiff_g : (finDiffL2 i h g) x =
        finDiffFun i h (min0 ∘ (fun z ↦ M.val z - (partialDeriv 2 p.toH1).val z)) x := by
      rw [hfg, finDiffFun_apply, finDiffFun_apply, hgs, hg0]; rfl
    have hdiff_w : finDiffFun i h (fun z ↦ M.val z - (partialDeriv 2 p.toH1).val z) x =
        dM x - d3p x := by
      rw [hfm, hfd, finDiffFun_apply, finDiffFun_apply, finDiffFun_apply]
      simp only [PeriodicSobolev.toL2_apply]; ring
    have hchain := finDiff_min0_eq i h (fun z ↦ M.val z - (partialDeriv 2 p.toH1).val z) x
    rw [hdiff_w] at hchain
    have hζ_eq : (∫ θ in (0 : ℝ)..1,
        if M.val x - (partialDeriv 2 p.toH1).val x + θ * (dM x - d3p x) < 0 then (1 : ℝ) else 0) =
        ζ x := rfl
    have heq_pt : -(1 / 2 : ℝ) * ⟪d3p x, (finDiffL2 i h g) x⟫_ℝ =
        (1 / 2 : ℝ) * (ζ x * (d3p x) ^ 2) - (1 / 2 : ℝ) * (ζ x * (dM x * d3p x)) := by
      rw [RCLike.inner_apply, conj_trivial, hdiff_g, hchain, hζ_eq]; ring
    have hζ_nn : 0 ≤ ζ x := by
      simpa only [ζ, add_sub_cancel_left] using
        integral_heavisideUnsat_nonneg (M.val x - (partialDeriv 2 p.toH1).val x)
          ((M.val x - (partialDeriv 2 p.toH1).val x) + (dM x - d3p x))
    have hζ_le : ζ x ≤ 1 := by
      simpa only [ζ, add_sub_cancel_left] using
        integral_heavisideUnsat_le_one (M.val x - (partialDeriv 2 p.toH1).val x)
          ((M.val x - (partialDeriv 2 p.toH1).val x) + (dM x - d3p x))
    have ha : ζ x * (d3p x) ^ 2 ≤ (d3p x) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hζ_le
    have hb : -(ζ x * (dM x * d3p x)) ≤ |dM x| * |d3p x| := (neg_le_abs _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hζ_nn]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hζ_le)
    linarith
  have hint_m := integral_mono_ae hint_lhs ((h1.const_mul _).add (h2.const_mul _)) hae_le
  rw [integral_const_mul, show (∫ a : T3, ⟪d3p a, (finDiffL2 i h g) a⟫_ℝ ∂torusMeasure) =
      ∫ a : T3, ⟪(finDiffL2 i h g) a, d3p a⟫_ℝ ∂torusMeasure from
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)] at hint_m
  dsimp only [Pi.add_apply] at hint_m
  refine hint_m.trans ?_
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_L2_wp d3p]
  have hcs := integral_abs_mul_le_wp dM d3p
  gcongr

private lemma finDiff_step_bound_H2 (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p) (h : ℝ) :
    Real.sqrt (∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2) ≤
      |h| * (Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) + 2 * ‖PV_e‖) := by
  let S : ℝ := Real.sqrt (∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let φ : ZeroMeanH1Dot := ∑ i : Fin 3, finDiffZeroMean i (-h) (finDiffZeroMean i h p)
  have hweak := (weakSolution_iff M.val (l2ToHMinus1 PV_e) p).1 hp φ
  have hinner_lhs : ⟪p, φ⟫_ℝ = S ^ 2 := by
    rw [hS_sq, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_finDiffZeroMean_left i h p (finDiffZeroMean i h p), real_inner_self_eq_norm_sq]
  have hg_mem := memLp_min0_sub_l2_wp M.val (partialDeriv 2 p.toH1).val
  let g : L2Torus := hg_mem.toLp _
  let d3p : Fin 3 → L2Torus := fun i ↦ finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1))
  let dM : Fin 3 → L2Torus := fun i ↦ finDiffL2 i h (PeriodicSobolev.toL2 M)
  have hd3p_sq : ∑ i : Fin 3, ‖d3p i‖ ^ 2 ≤ S ^ 2 := by
    rw [hS_sq]; exact Finset.sum_le_sum fun i _ ↦ norm_finDiffL2_partialDeriv_sq_le i 2 h p
  have hd2_phi : PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1) =
      ∑ i : Fin 3, finDiffL2 i (-h) (d3p i) := by
    have htoH1 : φ.toH1 = ∑ i : Fin 3, finDiffH1 i (-h) (finDiffH1 i h p.toH1) := by
      simp only [φ, Fin.sum_univ_three, ZeroMeanH1Dot.toH1_add, finDiffZeroMean_toH1]
    rw [htoH1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [partialDeriv_finDiffH1, partialDeriv_finDiffH1]
  have hmin0_term : -(1 / 2 : ℝ) * ∫ x : T3, min0 (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure ≤
      (1 / 2 : ℝ) * S ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin 3, ‖dM i‖ * ‖d3p i‖ := by
    rw [← PeriodicSobolev.toL2_apply (partialDeriv 2 φ.toH1),
      min0DiffL2_eq_integral_inner M.val p g hg_mem.coeFn_toLp _, hd2_phi, inner_sum,
      Finset.mul_sum]
    calc ∑ i : Fin 3, -(1 / 2 : ℝ) * ⟪g, finDiffL2 i (-h) (d3p i)⟫_ℝ
        ≤ ∑ i : Fin 3, ((1 / 2 : ℝ) * ‖d3p i‖ ^ 2 + (1 / 2 : ℝ) * (‖dM i‖ * ‖d3p i‖)) :=
          Finset.sum_le_sum fun i _ ↦ finDiff_min0_inner_le M p i h g hg_mem.coeFn_toLp
      _ = (1 / 2 : ℝ) * ∑ i : Fin 3, ‖d3p i‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ i : Fin 3, ‖dM i‖ * ‖d3p i‖ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * S ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin 3, ‖dM i‖ * ‖d3p i‖ := by gcongr
  have hcs_M : ∑ i : Fin 3, ‖dM i‖ * ‖d3p i‖ ≤
      |h| * Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) * S := by
    have hdM_sq : ∑ i : Fin 3, ‖dM i‖ ^ 2 ≤ h ^ 2 * periodicGradEnergy 3 (2 * Real.pi) M := by
      rw [← sum_norm_sq_partialDeriv_eq_periodicGradEnergy, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_finDiffL2_le_of_H1 i h M) 2
      rwa [mul_pow, sq_abs] at h1
    have hprod_sq : (∑ i : Fin 3, ‖dM i‖ * ‖d3p i‖) ^ 2 ≤
        (|h| * Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) * S) ^ 2 :=
      calc (∑ i : Fin 3, ‖dM i‖ * ‖d3p i‖) ^ 2
          ≤ (∑ i : Fin 3, ‖dM i‖ ^ 2) * (∑ i : Fin 3, ‖d3p i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖dM i‖) (fun i ↦ ‖d3p i‖)
        _ ≤ (h ^ 2 * periodicGradEnergy 3 (2 * Real.pi) M) * S ^ 2 :=
            mul_le_mul hdM_sq hd3p_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (mul_nonneg (sq_nonneg h) (periodicGradEnergy_nonneg M))
        _ = _ := by rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (periodicGradEnergy_nonneg M)]
    exact le_of_sq_le_sq hprod_sq (by positivity)
  have hpv_term : -l2ToHMinus1 PV_e φ ≤ |h| * ‖PV_e‖ * S := by
    rw [l2ToHMinus1_apply, show PeriodicSobolev.toL2 φ.toH1 =
        ∑ i : Fin 3, finDiffL2 i (-h) (finDiffL2 i h (PeriodicSobolev.toL2 p.toH1)) from by
      simp only [φ, Fin.sum_univ_three, ZeroMeanH1Dot.toH1_add, map_add,
        finDiffZeroMean_toH1, toL2_finDiffH1]]
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (norm_sum_finDiffL2_neg_finDiffL2_le h p)
      (norm_nonneg _)).trans_eq (by ring)
  have hS_quad : (1 / 2 : ℝ) * S ^ 2 ≤
      (|h| * ((1 / 2 : ℝ) * Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) + ‖PV_e‖)) * S := by
    linarith [hweak, hinner_lhs, hmin0_term, hcs_M, hpv_term]
  rcases hS_nonneg.eq_or_lt with h0 | hS_pos
  · change S ≤ _; rw [← h0]; positivity
  · rw [sq, ← mul_assoc] at hS_quad; linarith [le_of_mul_le_mul_right hS_quad hS_pos]

/-- **$H^2$ regularity** (`lemma:H_2_reg`): if `M ∈ H¹(𝕋³)`, `PV_e ∈ L²(𝕋³)`, and `p ∈ mathring{H}¹`
is a weak solution, then `p` lifts to `pH2 : H2Torus` with
`‖p‖_{\dot{H}^2} = ‖Δp‖_{L²} ≤ ‖M‖_{\dot{H}^1} + 2 ‖PV_e‖_{L²}`. -/
theorem lemma_H_2_reg (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p) :
    ∃ pH2 : H2Torus,
      PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1 ∧
      Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3,
          ‖PeriodicSobolev.toL2 (partialDeriv i (partialDeriv j pH2))‖ ^ 2) ≤
        Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) + 2 * ‖PV_e‖ ∧
      ‖PeriodicSobolev.toL2 (periodicLaplacianL 3 (2 * Real.pi) 0 pH2)‖ ≤
        Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) + 2 * ‖PV_e‖ := by
  let C : ℝ := Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) M) + 2 * ‖PV_e‖
  have hC_nonneg : 0 ≤ C := by positivity
  have hstep := finDiff_step_bound_H2 M PV_e p hp
  have hdir (j i : Fin 3) (h : ℝ) :
      ‖finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ≤ C * |h| := by
    have hsq := (norm_finDiffL2_partialDeriv_sq_le i j h p).trans (Finset.single_le_sum
      (f := fun i' : Fin 3 ↦ ‖finDiffZeroMean i' h p‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (Real.le_sqrt_of_sq_le hsq).trans ((hstep h).trans_eq (mul_comm _ _))
  choose U hU _ using fun j ↦
    memH1_of_forall_norm_finDiffL2_le (PeriodicSobolev.toL2 (partialDeriv j p.toH1))
      (fun _ ↦ C) (hdir j)
  have hp_mem2 : MemPeriodicSobolev (2 * Real.pi) 2 p.toH1.val := by
    rw [memPeriodicSobolev_iff]
    have h1 := (memPeriodicSobolev_iff _ _ _).1 p.toH1.mem
    have h2 (j : Fin 3) : Summable fun k : Fin 3 → ℤ ↦
        (1 + periodicFreqSq (2 * Real.pi) k) * (k j : ℝ) ^ 2 *
          (torusCosCoeff p.toH1.val k ^ 2 + torusSinCoeff p.toH1.val k ^ 2) := by
      refine ((memPeriodicSobolev_iff _ _ _).1 (U j).mem).congr fun k ↦ ?_
      have hval : (U j).val = (partialDeriv j p.toH1).val := by
        simpa only [PeriodicSobolev.toL2_apply] using hU j
      rw [pow_one, hval, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]; ring
    refine (h1.add ((h2 0).add ((h2 1).add (h2 2)))).congr fun k ↦ ?_
    rw [periodicFreqSq_twoPi_wp, Fin.sum_univ_three]; ring
  let pH2 : H2Torus := ⟨p.toH1.val, hp_mem2⟩
  have hpH2_eq : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1 :=
    PeriodicSobolev.ext (PeriodicSobolev.val_toLower _ pH2)
  have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ ↦
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ ↦ show Tendsto (fun h : ℝ ↦
        ‖h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2) (𝓝[≠] 0)
        (𝓝 (‖PeriodicSobolev.toL2 (partialDeriv i (partialDeriv j pH2))‖ ^ 2)) from by
      rw [show PeriodicSobolev.toL2 (partialDeriv j p.toH1) =
          PeriodicSobolev.toL2 (partialDeriv j pH2) by
        rw [← hpH2_eq, ← toLower_partialDeriv (by decide : 0 ≤ 1) j pH2,
          PeriodicSobolev.toL2_toLower]]
      exact (tendsto_finDiffL2_strong i (partialDeriv j pH2)).norm.pow 2
  have hbd_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∑ i : Fin 3, ∑ j : Fin 3,
      ‖h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2 ≤ C ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hsum_eq : ∑ i : Fin 3, ∑ j : Fin 3,
        ‖h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j p.toH1))‖ ^ 2 =
        h⁻¹ ^ 2 * (Real.sqrt (∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
        ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [finDiffZeroMean_toH1, partialDeriv_finDiffH1, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hstep h) 2
    rw [mul_pow, sq_abs] at hs
    calc _ = h⁻¹ ^ 2 * (Real.sqrt (∑ i : Fin 3, ‖finDiffZeroMean i h p‖ ^ 2)) ^ 2 := hsum_eq
      _ ≤ h⁻¹ ^ 2 * (h ^ 2 * C ^ 2) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = C ^ 2 := by field_simp [hh]
  have hsqrt_le : Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3,
      ‖PeriodicSobolev.toL2 (partialDeriv i (partialDeriv j pH2))‖ ^ 2) ≤ C :=
    (Real.sqrt_le_sqrt (le_of_tendsto hsum_lim hbd_ev)).trans_eq (Real.sqrt_sq hC_nonneg)
  refine ⟨pH2, hpH2_eq, hsqrt_le, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← sum_norm_sq_partialDeriv_partialDeriv_eq_norm_sq_laplacian pH2]
  exact hsqrt_le

/-! ### 3. Equation Satisfied by the Gradient (`lemma:eqtn_satisfied_by_gradient`) -/

private lemma measurable_heavisideUnsat_wp : Measurable heavisideUnsat := by
  rw [heavisideUnsat_def]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private lemma measurable_heavisideSat_wp : Measurable heavisideSat := by
  rw [heavisideSat_def]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

private lemma aestronglyMeasurable_comp_sub_wp {g : ℝ → ℝ} (hg : Measurable g) (a b : L2Torus) :
    AEStronglyMeasurable (fun x : T3 ↦ g (a x - b x)) torusMeasure :=
  (hg.comp_aemeasurable
    ((Lp.memLp a).aestronglyMeasurable.sub (Lp.memLp b).aestronglyMeasurable).aemeasurable
    ).aestronglyMeasurable

private lemma abs_heavisideUnsat_le_one_wp (q : ℝ) : |heavisideUnsat q| ≤ 1 := by
  rw [heavisideUnsat_apply]; split_ifs <;> norm_num

private lemma abs_heavisideSat_le_one_wp (q : ℝ) : |heavisideSat q| ≤ 1 := by
  rw [heavisideSat_apply]; split_ifs <;> norm_num

private lemma integrable_bounded_mul_wp {φ : T3 → ℝ} (hφ : AEStronglyMeasurable φ torusMeasure)
    {C : ℝ} (hC : ∀ x : T3, |φ x| ≤ C) (a b : L2Torus) :
    Integrable (fun x : T3 ↦ φ x * a x * b x) torusMeasure := by
  refine ((((Lp.memLp a).integrable_mul (Lp.memLp b)).norm).const_mul (max C 0)).mono'
    ((hφ.mul (Lp.memLp a).aestronglyMeasurable).mul (Lp.memLp b).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  calc |φ x| * |a x| * |b x|
      ≤ max C 0 * |a x| * |b x| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (abs_nonneg _)) (abs_nonneg _)
    _ = max C 0 * (|a x| * |b x|) := by ring

private lemma integrable_unsat_coeff_mul_wp (M : H1Torus) (p : ZeroMeanH1Dot) (c : ℝ)
    (a b : L2Torus) :
    Integrable (fun x : T3 ↦ (c * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x)) *
      a x * b x) torusMeasure :=
  integrable_bounded_mul_wp
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_comp_sub_wp measurable_heavisideUnsat_wp
      M.val (partialDeriv 2 p.toH1).val))
    (fun x ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_heavisideUnsat_le_one_wp _))
    a b

private lemma integrable_sat_coeff_mul_wp (M : H1Torus) (p : ZeroMeanH1Dot) (a b : L2Torus) :
    Integrable (fun x : T3 ↦ ((1 / 2 : ℝ) *
      (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))) * a x * b x) torusMeasure :=
  integrable_bounded_mul_wp (C := 1)
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add
      (aestronglyMeasurable_comp_sub_wp measurable_heavisideSat_wp M.val
        (partialDeriv 2 p.toH1).val)))
    (fun x ↦ by
      have h1 := abs_heavisideSat_le_one_wp (M.val x - (partialDeriv 2 p.toH1).val x)
      dsimp only [Pi.mul_apply, Pi.add_apply]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [abs_add_le (1 : ℝ) (heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x)),
        (abs_one : |(1 : ℝ)| = 1)])
    a b

/-- Spectral partial derivatives commute on `HmTorus (m + 2)`. -/
theorem partialDeriv_comm (i j : Fin 3) {m : ℕ} (u : HmTorus (m + 2)) :
    partialDeriv i (partialDeriv j u) = partialDeriv j (partialDeriv i u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic twoPi_pos_wp (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]; ring

/-- Composition of `min0` with `M - ∂₃p` belongs to `H^1(𝕋³)` whenever `M ∈ H^1` and `p ∈ H^2`,
with weak derivatives `∂_i(min(M - ∂₃p, 0)) = 1_{M < ∂₃p} (∂_i M - ∂_i ∂₃p)`. -/
theorem min0_sub_partialDeriv_memH1 (M : H1Torus) (pH2 : H2Torus) :
    ∃ G : H1Torus,
      (G.val : T3 → ℝ) =ᵐ[torusMeasure]
        (fun x ↦ min0 (M.val x - (partialDeriv 2 pH2).val x)) ∧
      ∀ i : Fin 3,
        ((partialDeriv i G).val : T3 → ℝ) =ᵐ[torusMeasure]
          fun x ↦ heavisideUnsat (M.val x - (partialDeriv 2 pH2).val x) *
            ((partialDeriv i M).val x - (partialDeriv i (partialDeriv 2 pH2)).val x) := by
  let W : H1Torus := M - partialDeriv 2 pH2
  have hg_mem : MemLp (fun x : T3 ↦ min0 (W.val x)) 2 torusMeasure := by
    refine (memLp_min0_sub_l2_wp M.val (partialDeriv 2 pH2).val).ae_eq ?_
    filter_upwards [Lp.coeFn_sub M.val (partialDeriv 2 pH2).val] with x hx
    change min0 (M.val x - (partialDeriv 2 pH2).val x) = min0 (W.val x)
    rw [show W.val = M.val - (partialDeriv 2 pH2).val from rfl, hx, Pi.sub_apply]
  let g : L2Torus := hg_mem.toLp (fun x : T3 ↦ min0 (W.val x))
  have hfin_bd (i : Fin 3) (h : ℝ) :
      ‖finDiffL2 i h g‖ ≤ ‖PeriodicSobolev.toL2 (partialDeriv i W)‖ * |h| := by
    have hsq : ‖finDiffL2 i h g‖ ^ 2 ≤ ‖finDiffL2 i h (PeriodicSobolev.toL2 W)‖ ^ 2 := by
      rw [← integral_sq_L2_wp, ← integral_sq_L2_wp]
      refine integral_mono_ae
        (((Lp.memLp (finDiffL2 i h g)).integrable_mul (Lp.memLp (finDiffL2 i h g))).congr
          (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; rw [sq]))
        (((Lp.memLp (finDiffL2 i h (PeriodicSobolev.toL2 W))).integrable_mul
          (Lp.memLp (finDiffL2 i h (PeriodicSobolev.toL2 W)))).congr
          (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; rw [sq])) ?_
      have hshift_g := (measurePreserving_add_right_torusMeasure
        (shiftVecTorus i h)).quasiMeasurePreserving.ae_eq_comp hg_mem.coeFn_toLp
      filter_upwards [finDiffL2_apply_ae i h g, finDiffL2_apply_ae i h (PeriodicSobolev.toL2 W),
        hg_mem.coeFn_toLp, hshift_g] with x h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h4
      rw [h1, h2, finDiffFun_apply, finDiffFun_apply, h4, h3, PeriodicSobolev.toL2_apply,
        ← sq_abs (_ - _), ← sq_abs (_ - _)]
      have hlip := lipschitzWith_min0.dist_le_mul (W.val (x + shiftVecTorus i h)) (W.val x)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans
      ((norm_finDiffL2_le_of_H1 i h W).trans_eq (mul_comm _ _))
  obtain ⟨G, hG_l2, _⟩ := memH1_of_forall_norm_finDiffL2_le g
    (fun i ↦ ‖PeriodicSobolev.toL2 (partialDeriv i W)‖) hfin_bd
  have hG_ae : (G.val : T3 → ℝ) =ᵐ[torusMeasure]
      fun x ↦ min0 (M.val x - (partialDeriv 2 pH2).val x) := by
    have hval : (G.val : T3 → ℝ) =ᵐ[torusMeasure] (g : T3 → ℝ) := by
      rw [← PeriodicSobolev.toL2_apply, hG_l2]
    filter_upwards [hval, hg_mem.coeFn_toLp,
      Lp.coeFn_sub M.val (partialDeriv 2 pH2).val] with x hx1 hx2 hx3
    rw [hx1, hx2, show W.val = M.val - (partialDeriv 2 pH2).val from rfl, hx3, Pi.sub_apply]
  have hball_ae (x₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
      liftTorus (partialDeriv i G).val =ᵐ[volume.restrict (Metric.ball x₀ 1)]
        liftTorus (fun z ↦ heavisideUnsat (M.val z - (partialDeriv 2 pH2).val z) *
          ((partialDeriv i M).val z - (partialDeriv i (partialDeriv 2 pH2)).val z)) := by
    let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ 1, Metric.isOpen_ball⟩
    change liftTorus (partialDeriv i G).val =ᵐ[volume.restrict (B : Set _)] _
    let uB := liftW1p (Omega := B) Metric.isBounded_ball G
    let wB := liftW1p (Omega := B) Metric.isBounded_ball W
    have hp2 : (2 : ℝ≥0∞) ≠ ∞ := by simp
    let negPos := -TauCeti.W1p.posPart hp2 (-wB)
    have hval_eq : TauCeti.W1p.value uB =ᵐ[volume.restrict (B : Set _)]
        TauCeti.W1p.value negPos := by
      have hm_sub := ae_restrict_of_ae (μ := volume) (s := (B : Set _))
        (ae_liftTorus (Lp.coeFn_sub M.val (partialDeriv 2 pH2).val))
      filter_upwards [liftW1p_value_ae (Omega := B) Metric.isBounded_ball G,
        ae_restrict_of_ae (μ := volume) (s := (B : Set _)) (ae_liftTorus hG_ae),
        TauCeti.W1p.value_neg_ae (TauCeti.W1p.posPart hp2 (-wB)),
        TauCeti.W1p.value_posPart hp2 (-wB) ▸ Lp.coeFn_posPart (TauCeti.W1p.value (-wB)),
        TauCeti.W1p.value_neg_ae wB, liftW1p_value_ae (Omega := B) Metric.isBounded_ball W,
        hm_sub] with x h1 h2 h3 h4 h5 h6 h7
      dsimp only [negPos] at h3 ⊢
      rw [h1, liftTorus_apply, h2, h3, Pi.neg_apply, h4, h5, Pi.neg_apply, h6]
      simp only [liftTorus_apply, W, PeriodicSobolev.val_sub] at h7 ⊢
      rw [h7, Pi.sub_apply, min0_apply]
      rcases le_total (M.val (toTorus x) - (partialDeriv 2 pH2).val (toTorus x)) 0 with h | h
      · rw [min_eq_left h, max_eq_left (neg_nonneg.2 h), neg_neg]
      · rw [min_eq_right h, max_eq_right (neg_nonpos.2 h), neg_zero]
    have hgrad_neg : TauCeti.W1p.gradient uB =ᵐ[volume.restrict (B : Set _)]
        fun x ↦ -(TauCeti.W1p.gradient (TauCeti.W1p.posPart hp2 (-wB)) x) := by
      rw [show uB = negPos from TauCeti.W1p.ext_value (u := uB) (v := negPos) (Lp.ext hval_eq),
        show negPos = -TauCeti.W1p.posPart hp2 (-wB) from rfl,
        TauCeti.W1p.gradient_neg (TauCeti.W1p.posPart hp2 (-wB))]
      exact Lp.coeFn_neg (TauCeti.W1p.gradient (TauCeti.W1p.posPart hp2 (-wB)))
    have hW_deriv_ae : (partialDeriv i W).val =ᵐ[torusMeasure]
        fun z ↦ (partialDeriv i M).val z - (partialDeriv i (partialDeriv 2 pH2)).val z := by
      rw [show W = M - partialDeriv 2 pH2 from rfl, map_sub]
      exact Lp.coeFn_sub (partialDeriv i M).val (partialDeriv i (partialDeriv 2 pH2)).val
    filter_upwards [liftW1p_gradient_coord_ae (Omega := B) Metric.isBounded_ball G i,
      liftW1p_gradient_coord_ae (Omega := B) Metric.isBounded_ball W i,
      liftW1p_value_ae (Omega := B) Metric.isBounded_ball W, hgrad_neg,
      TauCeti.W1p.gradient_posPart_ae hp2 (-wB), TauCeti.W1p.value_neg_ae wB,
      TauCeti.W1p.gradient_neg wB ▸ Lp.coeFn_neg (TauCeti.W1p.gradient wB),
      ae_restrict_of_ae (μ := volume) (s := (B : Set _))
        (ae_liftTorus (Lp.coeFn_sub M.val (partialDeriv 2 pH2).val)),
      ae_restrict_of_ae (μ := volume) (s := (B : Set _))
        (ae_liftTorus hW_deriv_ae)] with x hG_grad hW_grad hW_val hgn hpos hvneg hgneg hm hw
    dsimp only [Set.indicator] at hpos
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
      (hgn.trans (congrArg Neg.neg hpos))
    simp only [Set.mem_ofPred_eq] at hcomp
    change TauCeti.W1p.value wB x = liftTorus W.val x at hW_val
    change (TauCeti.W1p.gradient wB x).ofLp i = liftTorus (partialDeriv i W).val x at hW_grad
    rw [hG_grad] at hcomp; rw [hcomp]
    simp only [hvneg, hgneg, hW_val, Pi.neg_apply, liftTorus_apply, W, PeriodicSobolev.val_sub,
      hm, Pi.sub_apply, neg_pos, heavisideUnsat_apply]
    split_ifs with hlt
    · rw [PiLp.neg_apply, PiLp.neg_apply, neg_neg, one_mul]
      simpa only [liftTorus_apply, W, PeriodicSobolev.val_sub, hw] using hW_grad
    · simp only [neg_zero, PiLp.zero_apply, zero_mul]
  refine ⟨G, hG_ae, fun i ↦ ?_⟩
  let rhs : T3 → ℝ := fun z ↦ heavisideUnsat (M.val z - (partialDeriv 2 pH2).val z) *
    ((partialDeriv i M).val z - (partialDeriv i (partialDeriv 2 pH2)).val z)
  have hrhs_meas : AEStronglyMeasurable rhs torusMeasure :=
    (aestronglyMeasurable_comp_sub_wp measurable_heavisideUnsat_wp M.val
      (partialDeriv 2 pH2).val).mul ((Lp.memLp (partialDeriv i M).val).aestronglyMeasurable.sub
        (Lp.memLp (partialDeriv i (partialDeriv 2 pH2)).val).aestronglyMeasurable)
  let lhs' := (Lp.memLp (partialDeriv i G).val).aestronglyMeasurable.mk
    ((partialDeriv i G).val : T3 → ℝ)
  let rhs' := hrhs_meas.mk rhs
  have hlhs_ae := (Lp.memLp (partialDeriv i G).val).aestronglyMeasurable.ae_eq_mk
  have hrhs_ae := hrhs_meas.ae_eq_mk
  have hQ_sub : periodicCube (fun _ ↦ 0) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 13 := by
    intro x hx
    rw [periodicCube_def, Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.norm_sq_eq]
    have hcoord (j : Fin 3) : ‖x j‖ ^ 2 ≤ 49 := by
      have hx1 := (hx j).1
      have hx2 := (hx j).2
      have hpi := Real.pi_lt_d2
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [twoPi_pos_wp]
    exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans (by norm_num)
  obtain ⟨S, hS_cov⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 13).elim_finite_subcover
      (fun c ↦ Metric.ball c 1) (fun _ ↦ Metric.isOpen_ball)
      fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self zero_lt_one⟩
  have hQ_ae : liftTorus lhs' =ᵐ[volume.restrict (periodicCube (fun _ ↦ 0))] liftTorus rhs' := by
    have hnull_c (c : EuclideanSpace ℝ (Fin 3)) :
        volume ({x | liftTorus lhs' x ≠ liftTorus rhs' x} ∩ Metric.ball c 1) = 0 := by
      have hae_c : liftTorus lhs' =ᵐ[volume.restrict (Metric.ball c 1)] liftTorus rhs' := by
        filter_upwards [ae_restrict_of_ae (ae_liftTorus hlhs_ae.symm), hball_ae c i,
          ae_restrict_of_ae (ae_liftTorus hrhs_ae)] with x h1 h2 h3
        simp only [liftTorus_apply] at h2 ⊢
        exact h1.trans (h2.trans h3)
      rwa [← Measure.restrict_apply' Metric.isOpen_ball.measurableSet, ← ae_iff]
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' (periodicCube_measurableSet (fun _ ↦ 0))]
    refine measure_mono_null (Set.inter_subset_inter_right _ (hQ_sub.trans hS_cov)) ?_
    rw [Set.inter_iUnion₂]
    exact (measure_biUnion_null_iff S.countable_toSet).2 fun c _ ↦ hnull_c c
  have hT3_ae : lhs' =ᵐ[torusMeasure] rhs' := by
    have hmeas : MeasurableSet {z : T3 | lhs' z ≠ rhs' z} :=
      (measurableSet_eq_fun
        (Lp.memLp (partialDeriv i G).val).aestronglyMeasurable.stronglyMeasurable_mk.measurable
        hrhs_meas.stronglyMeasurable_mk.measurable).compl
    rw [EventuallyEq, ae_iff, ← map_toTorus_restrict_cube (fun _ ↦ 0),
      Measure.map_apply measurable_toTorus hmeas,
      Measure.restrict_apply (measurable_toTorus hmeas)]
    have hq0 : volume ({x | liftTorus lhs' x ≠ liftTorus rhs' x} ∩
        periodicCube (fun _ ↦ 0)) = 0 := by
      rw [← Measure.restrict_apply' (periodicCube_measurableSet (fun _ ↦ 0))]
      exact ae_iff.1 hQ_ae
    simpa only [Set.preimage_ofPred_eq, ← liftTorus_apply] using hq0
  exact hlhs_ae.trans (hT3_ae.trans hrhs_ae.symm)

private lemma tendsto_neg_nhdsWithin_zero :
    Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
    (by filter_upwards [self_mem_nhdsWithin] with _ hh; exact neg_ne_zero.2 hh)

/-- Weak derivative `∂_i f ∈ H⁻¹(𝕋³)` of `f ∈ L²(𝕋³)`, acting on `φ ∈ mathring{H}¹` by
`⟨∂_i f, φ⟩ = -∫_{𝕋³} f ∂_i φ`. -/
def partialDerivHMinus1 (i : Fin 3) (f : L2Torus) : HMinus1 :=
  -(innerSL ℝ f).comp (LinearMap.mkContinuous
    { toFun := fun φ ↦ PeriodicSobolev.toL2 (partialDeriv i φ.toH1)
      map_add' := fun φ ψ ↦ by rw [ZeroMeanH1Dot.toH1_add, map_add, map_add]
      map_smul' := fun c φ ↦ by
        rw [ZeroMeanH1Dot.toH1_smul, map_smul, map_smul, RingHom.id_apply] }
    1 fun φ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
        ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy]
      exact Finset.single_le_sum (f := fun j : Fin 3 ↦
        ‖PeriodicSobolev.toL2 (partialDeriv j φ.toH1)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Definitional unfolding of `partialDerivHMinus1`. -/
theorem partialDerivHMinus1_def (i : Fin 3) (f : L2Torus) (φ : ZeroMeanH1Dot) :
    partialDerivHMinus1 i f φ = -⟪f, PeriodicSobolev.toL2 (partialDeriv i φ.toH1)⟫_ℝ := by
  rw [partialDerivHMinus1]; rfl

/-- Evaluation of `partialDerivHMinus1 i f` as an integral. -/
@[simp]
theorem partialDerivHMinus1_apply (i : Fin 3) (f : L2Torus) (φ : ZeroMeanH1Dot) :
    partialDerivHMinus1 i f φ = -∫ x : T3, f x * (partialDeriv i φ.toH1).val x ∂torusMeasure := by
  rw [partialDerivHMinus1_def, inner_L2_eq_integral_wp, PeriodicSobolev.toL2_apply]

/-- **Equation satisfied by the gradient** (`lemma:eqtn_satisfied_by_gradient`, integral form):
if `M ∈ H¹`, `PV_e ∈ L²`, and `p` is a weak solution lifted to `pH2 : H2Torus`, then
`u_i := ∂_i p ∈ mathring{H}¹` satisfies \eqref{eq:eqtn_satisfied_grad} weakly for all
`φ ∈ mathring{H}¹`. -/
theorem lemma_eqtn_satisfied_by_gradient (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p) (pH2 : H2Torus)
    (hpH2 : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1) (i : Fin 3) :
    let u_i : ZeroMeanH1Dot := ⟨partialDeriv i pH2, isPeriodicZeroMean_partialDeriv i pH2⟩
    ∀ φ : ZeroMeanH1Dot,
      (∫ x : T3,
        (partialDeriv 0 u_i.toH1).val x * (partialDeriv 0 φ.toH1).val x +
        (partialDeriv 1 u_i.toH1).val x * (partialDeriv 1 φ.toH1).val x +
        (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure) =
        (∫ x : T3, PV_e x * (partialDeriv i φ.toH1).val x ∂torusMeasure) -
        (1 / 2 : ℝ) * ∫ x : T3,
          heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
  intro u_i φ
  obtain ⟨G, hG_ae, hG_deriv⟩ := min0_sub_partialDeriv_memH1 M pH2
  have hp2_val : (partialDeriv 2 pH2).val = (partialDeriv 2 p.toH1).val := by
    rw [← hpH2, ← toLower_partialDeriv (by decide : 0 ≤ 1) 2 pH2, PeriodicSobolev.val_toLower]
  have hp_comm (j : Fin 3) : PeriodicSobolev.toL2 (partialDeriv j u_i.toH1) =
      PeriodicSobolev.toL2 (partialDeriv i (partialDeriv j pH2)) := by
    change PeriodicSobolev.toL2 (partialDeriv j (partialDeriv i pH2)) = _; rw [partialDeriv_comm]
  have h1_lim : Tendsto (fun h : ℝ ↦ ⟪p, (-h)⁻¹ • finDiffZeroMean i (-h) φ⟫_ℝ) (𝓝[≠] 0)
      (𝓝 (-∑ j : Fin 3, ⟪PeriodicSobolev.toL2 (partialDeriv j u_i.toH1),
        PeriodicSobolev.toL2 (partialDeriv j φ.toH1)⟫_ℝ)) := by
    have heq (h : ℝ) : ⟪p, (-h)⁻¹ • finDiffZeroMean i (-h) φ⟫_ℝ =
        -∑ j : Fin 3, ⟪h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j pH2)),
          PeriodicSobolev.toL2 (partialDeriv j φ.toH1)⟫_ℝ := by
      rw [inner_smul_right, ← inner_finDiffZeroMean_left i h p φ,
        ZeroMeanH1Dot.inner_eq_periodicGradInner, ← sum_inner_partialDeriv_eq_periodicGradInner,
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [finDiffZeroMean_toH1, partialDeriv_finDiffH1, inv_neg, neg_mul,
        ← real_inner_smul_left, ← hpH2, ← toLower_partialDeriv (by decide : 0 ≤ 1) j pH2,
        PeriodicSobolev.toL2_toLower]
    simp_rw [heq]; refine (tendsto_finsetSum _ fun j _ ↦ ?_).neg
    rw [hp_comm j]; exact (tendsto_finDiffL2_strong i (partialDeriv j pH2)).inner tendsto_const_nhds
  have h2_lim : Tendsto (fun h : ℝ ↦
      (1 / 2 : ℝ) * ∫ x : T3, min0 (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 ((-h)⁻¹ • finDiffZeroMean i (-h) φ).toH1).val x ∂torusMeasure)
      (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * ⟪PeriodicSobolev.toL2 (partialDeriv i G),
        PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1)⟫_ℝ)) := by
    have hG_eq : (PeriodicSobolev.toL2 G : T3 → ℝ) =ᵐ[torusMeasure]
        fun x ↦ min0 (M.val x - (partialDeriv 2 p.toH1).val x) :=
      hG_ae.mono fun x hx ↦ by simpa only [PeriodicSobolev.toL2_apply, hp2_val] using hx
    have heq (h : ℝ) : (1 / 2 : ℝ) * ∫ x : T3, min0 (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ((-h)⁻¹ • finDiffZeroMean i (-h) φ).toH1).val x ∂torusMeasure =
        -(1 / 2 : ℝ) * ⟪h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 G),
          PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1)⟫_ℝ := by
      rw [min0DiffL2_eq_integral_inner M.val p (PeriodicSobolev.toL2 G) hG_eq _,
        ZeroMeanH1Dot.toH1_smul, map_smul, ← PeriodicSobolev.toL2_apply,
        map_smul PeriodicSobolev.toL2, finDiffZeroMean_toH1, partialDeriv_finDiffH1,
        inner_smul_right, ← inner_finDiffL2_left i h, real_inner_smul_left, inv_neg]; ring
    simp_rw [heq]
    exact tendsto_const_nhds.mul ((tendsto_finDiffL2_strong i G).inner tendsto_const_nhds)
  have h3_lim : Tendsto (fun h : ℝ ↦
      -(l2ToHMinus1 PV_e ((-h)⁻¹ • finDiffZeroMean i (-h) φ))) (𝓝[≠] 0)
      (𝓝 (-⟪PV_e, PeriodicSobolev.toL2 (partialDeriv i φ.toH1)⟫_ℝ)) := by
    simp_rw [l2ToHMinus1_apply, ZeroMeanH1Dot.toH1_smul, map_smul, finDiffZeroMean_toH1,
      toL2_finDiffH1]
    exact (tendsto_const_nhds.inner
      ((tendsto_finDiffL2_strong i φ.toH1).comp tendsto_neg_nhdsWithin_zero)).neg
  have hlim_eq := tendsto_nhds_unique ((h1_lim.add h2_lim).congr' (Eventually.of_forall fun h ↦
    (weakSolution_iff M.val (l2ToHMinus1 PV_e) p).1 hp
      ((-h)⁻¹ • finDiffZeroMean i (-h) φ))) h3_lim
  have hint_m : Integrable (fun x : T3 ↦
      heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x) torusMeasure :=
    (integrable_unsat_coeff_mul_wp M p 1 (partialDeriv i M).val
      (partialDeriv 2 φ.toH1).val).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint_u : Integrable (fun x : T3 ↦
      heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x) torusMeasure :=
    (integrable_unsat_coeff_mul_wp M p 1 (partialDeriv 2 u_i.toH1).val
      (partialDeriv 2 φ.toH1).val).congr (Eventually.of_forall fun _ ↦ by ring)
  have hG_int : ⟪PeriodicSobolev.toL2 (partialDeriv i G),
        PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1)⟫_ℝ =
      ∫ x : T3, heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure -
        ∫ x : T3, heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
    rw [inner_L2_eq_integral_wp, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
    have hp_ui : (partialDeriv i (partialDeriv 2 pH2)).val = (partialDeriv 2 u_i.toH1).val :=
      congrArg PeriodicSobolev.val (partialDeriv_comm i 2 pH2)
    refine (integral_congr_ae ((hG_deriv i).mono fun x hx ↦ ?_)).trans
      (integral_sub hint_m hint_u)
    rw [hx, hp2_val, hp_ui]; ring
  have hint_prod (j : Fin 3) : Integrable (fun x : T3 ↦
      (partialDeriv j u_i.toH1).val x * (partialDeriv j φ.toH1).val x) torusMeasure :=
    (Lp.memLp (partialDeriv j u_i.toH1).val).integrable_mul (Lp.memLp (partialDeriv j φ.toH1).val)
  have hhu_int := integrable_unsat_coeff_mul_wp M p (1 / 2)
    (partialDeriv 2 u_i.toH1).val (partialDeriv 2 φ.toH1).val
  have hint_sat := integrable_sat_coeff_mul_wp M p
    (partialDeriv 2 u_i.toH1).val (partialDeriv 2 φ.toH1).val
  have hpt : (fun x : T3 ↦ ((1 / 2 : ℝ) *
        (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x) =
      fun x : T3 ↦ (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x -
        ((1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x := by
    ext x
    rw [eq_sub_of_add_eq'
      (heavisideUnsat_add_heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))]
    ring
  have hlhs_split : (∫ x : T3,
      (partialDeriv 0 u_i.toH1).val x * (partialDeriv 0 φ.toH1).val x +
      (partialDeriv 1 u_i.toH1).val x * (partialDeriv 1 φ.toH1).val x +
      (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x)) *
        (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure) =
      (∫ x : T3, (partialDeriv 0 u_i.toH1).val x * (partialDeriv 0 φ.toH1).val x ∂torusMeasure) +
      (∫ x : T3, (partialDeriv 1 u_i.toH1).val x * (partialDeriv 1 φ.toH1).val x ∂torusMeasure) +
      (∫ x : T3, (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure) -
      (1 / 2 : ℝ) * ∫ x : T3, heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
    have hint01 : Integrable (fun x : T3 ↦
        (partialDeriv 0 u_i.toH1).val x * (partialDeriv 0 φ.toH1).val x +
        (partialDeriv 1 u_i.toH1).val x * (partialDeriv 1 φ.toH1).val x) torusMeasure := by
      simpa only [Pi.add_def] using (hint_prod 0).add (hint_prod 1)
    rw [integral_add hint01 hint_sat,
      integral_add (hint_prod 0) (hint_prod 1), hpt, integral_sub (hint_prod 2) hhu_int,
      show ∫ x : T3, ((1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure =
        (1 / 2 : ℝ) * ∫ x : T3, heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
    ring
  rw [hG_int] at hlim_eq
  simp only [Fin.sum_univ_three, inner_L2_eq_integral_wp, PeriodicSobolev.toL2_apply] at hlim_eq
  linarith [hlhs_split, hlim_eq]

/-- Weak form of `lemma:eqtn_satisfied_by_gradient` using `-⟨∂_i PV_e, φ⟩`. -/
theorem lemma_eqtn_satisfied_by_gradient_dual (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p) (pH2 : H2Torus)
    (hpH2 : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1) (i : Fin 3) :
    let u_i : ZeroMeanH1Dot := ⟨partialDeriv i pH2, isPeriodicZeroMean_partialDeriv i pH2⟩
    ∀ φ : ZeroMeanH1Dot,
      (∫ x : T3,
        (partialDeriv 0 u_i.toH1).val x * (partialDeriv 0 φ.toH1).val x +
        (partialDeriv 1 u_i.toH1).val x * (partialDeriv 1 φ.toH1).val x +
        (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure) =
        -partialDerivHMinus1 i PV_e φ -
        (1 / 2 : ℝ) * ∫ x : T3,
          heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
  intro u_i φ
  have h := lemma_eqtn_satisfied_by_gradient M PV_e p hp pH2 hpH2 i φ
  rwa [partialDerivHMinus1_apply, neg_neg]

/-- Uniformly elliptic coefficient matrix field `A(x) = diag(1, 1, ½(1 + H_s(M - ∂₃p)))` for the
gradient equation \eqref{eq:Holder_cty_grad_eq}. -/
def A_gradSol (p : ZeroMeanH1Dot) (M : H1Torus) (x : T3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun j : Fin 3 ↦
    if j = 2 then (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))
    else 1

/-- Definitional unfolding of `A_gradSol`. -/
theorem A_gradSol_def (p : ZeroMeanH1Dot) (M : H1Torus) (x : T3) :
    A_gradSol p M x = Matrix.diagonal fun j : Fin 3 ↦
      if j = 2 then (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))
      else 1 := by
  rw [A_gradSol]

/-- Entry evaluation of `A_gradSol`. -/
@[simp]
theorem A_gradSol_apply (p : ZeroMeanH1Dot) (M : H1Torus) (x : T3) (j k : Fin 3) :
    A_gradSol p M x j k = if j = k then
      (if j = 2 then (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))
       else 1)
    else 0 := by
  rw [A_gradSol_def, Matrix.diagonal_apply]

/-- `A_gradSol p M` is uniformly elliptic on `T3` with constants `θ = 1 / 2` and `Λ = 1`. -/
theorem isUniformlyElliptic_A_gradSol (p : ZeroMeanH1Dot) (M : H1Torus) :
    IsUniformlyElliptic Set.univ (A_gradSol p M) (1 / 2) 1 := by
  rw [isUniformlyElliptic_iff]
  let d : T3 → Fin 3 → ℝ := fun x j ↦
    if j = 2 then (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))
    else 1
  have hd_lo (x : T3) (j : Fin 3) : (1 / 2 : ℝ) ≤ d x j := by
    dsimp only [d]; by_cases hj : j = 2
    · simp only [hj, ↓reduceIte, heavisideSat_apply]; split_ifs <;> norm_num
    · simp only [hj, ↓reduceIte]; norm_num
  have hd_hi (x : T3) (j : Fin 3) : d x j ≤ 1 := by
    dsimp only [d]; by_cases hj : j = 2
    · simp only [hj, ↓reduceIte, heavisideSat_apply]; split_ifs <;> norm_num
    · simp only [hj, ↓reduceIte]; norm_num
  refine ⟨by norm_num, by norm_num, fun x _ ↦ ⟨?_, fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
  · exact Matrix.isSymm_diagonal _
  · rw [A_gradSol_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; simp only [Real.norm_eq_abs, sq_abs]
    calc (1 / 2 : ℝ) * ξ j ^ 2 ≤ d x j * ξ j ^ 2 :=
        mul_le_mul_of_nonneg_right (hd_lo x j) (sq_nonneg _)
      _ = ξ j * (d x j * ξ j) := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.toEuclideanCLM_apply_apply, A_gradSol_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    by_cases hj : j = 2
    · have hdj : d x 2 ≤ 1 := hd_hi x 2
      have hdl : 0 ≤ d x 2 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hd_lo x 2)
      dsimp only [d] at hdj hdl
      simp only [hj, ↓reduceIte] at hdj hdl ⊢
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hdl hdj)
    · simp [hj]

/-- `A_gradSol p M` is `torusMeasure`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_A_gradSol (p : ZeroMeanH1Dot) (M : H1Torus) :
    AEStronglyMeasurable (A_gradSol p M) torusMeasure := by
  have hm_hs : Measurable fun x : ℝ ↦ (1 / 2 : ℝ) * (1 + heavisideSat x) :=
    measurable_const.mul (measurable_const.add measurable_heavisideSat_wp)
  have hdiff : AEMeasurable (fun x : T3 ↦ M.val x - (partialDeriv 2 p.toH1).val x) torusMeasure :=
    ((Lp.memLp M.val).aestronglyMeasurable.sub
      (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable).aemeasurable
  have hdiag : Continuous (Matrix.diagonal : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.diagonal_apply]
      split_ifs <;> [exact continuous_apply i; exact continuous_const]
  have hae_vec : AEMeasurable (fun x : T3 ↦ fun j : Fin 3 ↦
      if j = 2 then (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x))
      else 1) torusMeasure := by
    rw [aemeasurable_pi_iff]; intro j
    by_cases hj : j = 2
    · simp only [hj, ↓reduceIte]; exact hm_hs.comp_aemeasurable hdiff
    · simp only [hj, ↓reduceIte]; exact aemeasurable_const
  exact hdiag.comp_aestronglyMeasurable hae_vec.aestronglyMeasurable

/-- Divergence-form forcing vector field
`F_i(x) = -PV_e(x) e_i + ½ H_u(M - ∂₃p) (∂_i M) e_3` for \eqref{eq:Holder_cty_grad_eq}. -/
def F_gradSol (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot) (i : Fin 3) (x : T3) :
    EuclideanSpace ℝ (Fin 3) :=
  (-PV_e x) • EuclideanSpace.single i (1 : ℝ) +
    ((1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
      (partialDeriv i M).val x) • EuclideanSpace.single 2 (1 : ℝ)

/-- Definitional unfolding of `F_gradSol`. -/
theorem F_gradSol_def (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot) (i : Fin 3) :
    F_gradSol M PV_e p i = fun x : T3 ↦
      (-PV_e x) • EuclideanSpace.single i (1 : ℝ) +
        ((1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv i M).val x) • EuclideanSpace.single 2 (1 : ℝ) := by
  ext x j; rw [F_gradSol]

/-- Component evaluation of `F_gradSol`. -/
@[simp]
theorem F_gradSol_apply (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot) (i : Fin 3)
    (x : T3) (j : Fin 3) :
    F_gradSol M PV_e p i x j =
      (if j = i then -PV_e x else 0) +
      (if j = 2 then (1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv i M).val x else 0) := by
  rw [F_gradSol_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, eq_comm]

/-- `F_gradSol M PV_e p i` belongs to `L²(𝕋³, ℝ³)`. -/
theorem memLp_F_gradSol (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot) (i : Fin 3) :
    MemLp (F_gradSol M PV_e p i) 2 torusMeasure := by
  have h1 : MemLp (fun x : T3 ↦ (-PV_e x) • EuclideanSpace.single i (1 : ℝ)) 2 torusMeasure := by
    let clm := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single i (1 : ℝ))
    let negPV : L2Torus := -PV_e
    have heq : (clm ∘ (negPV : T3 → ℝ)) =ᵐ[torusMeasure]
        fun x : T3 ↦ (-PV_e x) • EuclideanSpace.single i (1 : ℝ) := by
      filter_upwards [Lp.coeFn_neg PV_e] with x hx
      change clm (negPV x) = _; rw [hx, Pi.neg_apply]; simp [clm]
    exact (clm.comp_memLp' (Lp.memLp negPV)).ae_eq heq
  have h2 : MemLp (fun x : T3 ↦ ((1 / 2 : ℝ) *
      heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) * (partialDeriv i M).val x) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 torusMeasure := by
    have hm : AEStronglyMeasurable (fun x : T3 ↦ (1 / 2 : ℝ) *
        heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x)) torusMeasure :=
      aestronglyMeasurable_const.mul (aestronglyMeasurable_comp_sub_wp
        measurable_heavisideUnsat_wp M.val (partialDeriv 2 p.toH1).val)
    refine MemLp.of_le_mul (c := 1) (Lp.memLp (partialDeriv i M).val)
      ((hm.mul (Lp.memLp (partialDeriv i M).val).aestronglyMeasurable).smul_const _)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hu := abs_heavisideUnsat_le_one_wp (M.val x - (partialDeriv 2 p.toH1).val x)
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact h1.add h2

/-- Divergence-form matrix rewrite of `lemma:eqtn_satisfied_by_gradient`, stated in both the
`Matrix.toEuclideanCLM` and `TauCeti.PDE.matrixBilinearForm` forms. -/
theorem eqtn_satisfied_by_gradient_matrix (M : H1Torus) (PV_e : L2Torus) (p : ZeroMeanH1Dot)
    (hp : weakSolution M.val (l2ToHMinus1 PV_e) p) (pH2 : H2Torus)
    (hpH2 : PeriodicSobolev.toLower (by decide : 1 ≤ 2) pH2 = p.toH1) (i : Fin 3) :
    let u_i : ZeroMeanH1Dot := ⟨partialDeriv i pH2, isPeriodicZeroMean_partialDeriv i pH2⟩
    ∀ φ : ZeroMeanH1Dot,
      (∫ x : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M x) (gradH1 u_i.toH1 x),
          gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure =
        -∫ x : T3, ⟪F_gradSol M PV_e p i x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) ∧
      (∫ x : T3, TauCeti.PDE.matrixBilinearForm (A_gradSol p M x)
          (gradH1 φ.toH1 x) (gradH1 u_i.toH1 x) ∂torusMeasure =
        -∫ x : T3, ⟪F_gradSol M PV_e p i x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) := by
  intro u_i φ
  have heq := lemma_eqtn_satisfied_by_gradient M PV_e p hp pH2 hpH2 i φ
  have hlhs : ∫ x : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M x) (gradH1 u_i.toH1 x),
        gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure =
      ∫ x : T3,
        (partialDeriv 0 u_i.toH1).val x * (partialDeriv 0 φ.toH1).val x +
        (partialDeriv 1 u_i.toH1).val x * (partialDeriv 1 φ.toH1).val x +
        (1 / 2 : ℝ) * (1 + heavisideSat (M.val x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 u_i.toH1).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Matrix.toEuclideanCLM_apply_apply, A_gradSol_apply, gradH1_apply,
      RCLike.inner_apply, conj_trivial, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Fin.reduceEq]
    ring
  have hrhs : -∫ x : T3, ⟪F_gradSol M PV_e p i x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure =
      (∫ x : T3, PV_e x * (partialDeriv i φ.toH1).val x ∂torusMeasure) -
      (1 / 2 : ℝ) * ∫ x : T3,
        heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
    have hpt : (fun x : T3 ↦ ⟪F_gradSol M PV_e p i x, gradH1 φ.toH1 x⟫_ℝ) =
        fun x : T3 ↦ (-PV_e x) * (partialDeriv i φ.toH1).val x +
          ((1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x)) *
            (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x := by
      ext x
      rw [F_gradSol, inner_add_left, inner_smul_left, inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp [gradH1_apply]
    have hi1 : Integrable (fun x : T3 ↦ PV_e x * (partialDeriv i φ.toH1).val x) torusMeasure :=
      (Lp.memLp PV_e).integrable_mul (Lp.memLp (partialDeriv i φ.toH1).val)
    have hi1' : Integrable (fun x : T3 ↦ (-PV_e x) * (partialDeriv i φ.toH1).val x) torusMeasure :=
      hi1.neg.congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.neg_apply]; ring)
    have hi2 := integrable_unsat_coeff_mul_wp M p (1 / 2)
      (partialDeriv i M).val (partialDeriv 2 φ.toH1).val
    have hint_neg : ∫ x : T3, (-PV_e x) * (partialDeriv i φ.toH1).val x ∂torusMeasure =
        -∫ x : T3, PV_e x * (partialDeriv i φ.toH1).val x ∂torusMeasure := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [hpt, integral_add hi1' hi2, hint_neg,
      show ∫ x : T3, ((1 / 2 : ℝ) * heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure =
        (1 / 2 : ℝ) * ∫ x : T3, heavisideUnsat (M.val x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv i M).val x * (partialDeriv 2 φ.toH1).val x ∂torusMeasure by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
    ring
  have hmain : ∫ x : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A_gradSol p M x) (gradH1 u_i.toH1 x),
        gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure =
      -∫ x : T3, ⟪F_gradSol M PV_e p i x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure :=
    hlhs.trans (heq.trans hrhs.symm)
  refine ⟨hmain, (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hmain⟩
  rw [TauCeti.PDE.matrixBilinearForm_apply, real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.toEuclideanCLM_apply_apply]; rfl

end Papers.arxiv_2301_07611
