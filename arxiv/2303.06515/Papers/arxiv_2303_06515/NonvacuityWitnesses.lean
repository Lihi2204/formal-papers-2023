module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.Convergence
public import Papers.arxiv_2303_06515.Complexity
public import PaperLib.NumericalAnalysis.Approximation.Kernel
import PaperLib.Analysis.PositiveDefinite.Universal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Two-Stage Compact Gaussian RKHS Non-Vacuity Witnesses

Formalizes genuine, zero-`sorry`, standard-Lean-axioms 2-stage compact Gaussian RKHS
non-vacuity witnesses verifying simultaneous satisfiability of all unconstrained and constrained
convergence, constraint-violation, and complexity-covering hypotheses in `arXiv:2303.06515v1`.

## Main declarations

* `intended_domain_nonvacuity_unconstrained`: joint non-vacuity of `Assumption1`, `Assumption2`,
  `Assumption3`, `theorem1_convergence_rate_bddBelow`, `corollary1_l1_convergence`,
  `isCompact_kernelFeatureRange`, and `coveringNumber_pruningCoverRadius_ne_top`.
* `intended_domain_nonvacuity_constrained`: joint non-vacuity of
  `lemma7_tendsto_constraintViolation_zero` and `corollary2a_constraintViolation_eventually_lt`
  under a nontrivial Huber-squared-hinge constraint.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal ENNReal Matrix

namespace Papers.arxiv_2303_06515

section TwoStageGaussianWitness

private abbrev unitIcc : Type := Set.Icc (0 : ℝ) 1
private abbrev witnessW : Fin 2 → Type := fun _ ↦ unitIcc
private abbrev witnessR : Fin 2 → ℕ := fun _ ↦ 1

private def witnessZero : unitIcc := ⟨0, le_rfl, zero_le_one⟩
private def witnessOne : unitIcc := ⟨1, zero_le_one, le_rfl⟩
private def witnessZ0 : FullData unitIcc witnessW := (witnessZero, fun _ ↦ witnessZero)
private def witnessZ1 : FullData unitIcc witnessW := (witnessOne, fun _ ↦ witnessOne)

private abbrev witnessGauss1D (x y : unitIcc) : ℝ :=
  Real.exp (-1 * ‖(x : ℝ) - (y : ℝ)‖ ^ 2)

private abbrev witnessStageK (t : Fin 2) (p q : PrefixData unitIcc witnessW t) : ℝ :=
  witnessGauss1D p.1 q.1 * ∏ s : Fin t.1, witnessGauss1D (p.2 s) (q.2 s)

private lemma witnessStageK_posSemidef (t : Fin 2) :
    Matrix.PosSemidef (witnessStageK t) := by
  let emb : PrefixData unitIcc witnessW t → EuclideanSpace ℝ (Fin (t.1 + 1)) :=
    fun p ↦ WithLp.toLp 2 (Fin.cons (p.1 : ℝ) fun s ↦ (p.2 s : ℝ))
  have hpsd := (TauCeti.posSemidef_exp_neg_mul_sq_dist
    (E := EuclideanSpace ℝ (Fin (t.1 + 1))) (by norm_num : (0 : ℝ) ≤ 1)).submatrix emb
  have heq : (fun p q : PrefixData unitIcc witnessW t ↦
      Real.exp (-1 * ‖emb p - emb q‖ ^ 2)) = witnessStageK t := by
    funext p q
    have hnorm : ‖emb p - emb q‖ ^ 2 =
        ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2 + ∑ s : Fin t.1, ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [emb, Real.norm_eq_abs, sq_abs]
    rw [hnorm, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  change Matrix.PosSemidef (fun p q ↦ Real.exp (-1 * ‖emb p - emb q‖ ^ 2)) at hpsd
  rwa [heq] at hpsd

private lemma assumption1_witness :
    let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
    let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
      fun t ↦ (witnessStageK_posSemidef t).rkhs
    Assumption1 (X := unitIcc) (W := witnessW) H 1 := by
  let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
    fun t ↦ (witnessStageK_posSemidef t).rkhs
  rw [assumption1_iff]
  refine ⟨zero_le_one, fun t ↦ ?_, fun t ↦ ?_, fun t z ↦ ?_⟩
  · have h : (fun p : PrefixData unitIcc witnessW t × PrefixData unitIcc witnessW t ↦
        stageKernel H t p.1 p.2) = fun p ↦ witnessStageK t p.1 p.2 :=
      funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    rw [h]; fun_prop
  · have h : stageKernel H t = witnessStageK t :=
      funext fun _ ↦ funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    rw [h]
    have hk1 : TauCeti.IsUniversalKernel witnessGauss1D :=
      TauCeti.isUniversalKernel_exp_neg_mul_sq_dist (K := Set.Icc (0 : ℝ) 1) zero_lt_one
    exact hk1.prod (TauCeti.IsUniversalKernel.finPi (fun _ ↦ hk1))
  · rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    simp [witnessStageK, witnessGauss1D]

private def witnessMeasure : Measure (FullData unitIcc witnessW) :=
  (1 / 2 : ENNReal) • Measure.dirac witnessZ0 + (1 / 2 : ENNReal) • Measure.dirac witnessZ1

private lemma isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  simp only [witnessMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma integrable_witnessMeasure {f : FullData unitIcc witnessW → ℝ} :
    Integrable f witnessMeasure := by
  have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  exact ((integrable_dirac (a := witnessZ0) (by simp)).smul_measure hhalf).add_measure
    ((integrable_dirac (a := witnessZ1) (by simp)).smul_measure hhalf)

private abbrev smoothAbs (s : ℝ) : ℝ := √(1 + s ^ 2)

private lemma one_le_smoothAbs (s : ℝ) : 1 ≤ smoothAbs s :=
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

private lemma smoothAbs_lip (s₁ s₂ : ℝ) : |smoothAbs s₁ - smoothAbs s₂| ≤ |s₁ - s₂| := by
  have h1 : 0 < smoothAbs s₁ := lt_of_lt_of_le zero_lt_one (one_le_smoothAbs s₁)
  have h2 : 0 < smoothAbs s₂ := lt_of_lt_of_le zero_lt_one (one_le_smoothAbs s₂)
  have hsum_pos : 0 < smoothAbs s₁ + smoothAbs s₂ := add_pos h1 h2
  have hdiff : (smoothAbs s₁ - smoothAbs s₂) * (smoothAbs s₁ + smoothAbs s₂) =
      (s₁ - s₂) * (s₁ + s₂) := by
    have hs1 : smoothAbs s₁ ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : smoothAbs s₂ ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have habs : ∀ s : ℝ, |s| ≤ smoothAbs s := fun s ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsum_le : |s₁ + s₂| ≤ smoothAbs s₁ + smoothAbs s₂ :=
    (abs_add_le s₁ s₂).trans (add_le_add (habs s₁) (habs s₂))
  have hmul : |smoothAbs s₁ - smoothAbs s₂| * (smoothAbs s₁ + smoothAbs s₂) ≤
      |s₁ - s₂| * (smoothAbs s₁ + smoothAbs s₂) := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff, abs_mul, abs_of_pos hsum_pos]
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  exact le_of_mul_le_mul_right hmul hsum_pos

private lemma convexOn_smoothAbs : ConvexOn ℝ Set.univ smoothAbs := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, smoothAbs]
  have hrhs_nn : 0 ≤ a * √(1 + s₁ ^ 2) + b * √(1 + s₂ ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 1 + s₁ * s₂ ≤ √(1 + s₁ ^ 2) * √(1 + s₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    rcases le_or_gt (1 + s₁ * s₂) 0 with hle | hgt
    · exact hle.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hgt.le]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s₁ - s₂)])
  have hs1 : √(1 + s₁ ^ 2) ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : √(1 + s₂ ^ 2) ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : 0 ≤ 2 * a * b * (√(1 + s₁ ^ 2) * √(1 + s₂ ^ 2) - (1 + s₁ * s₂)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hprod)
  have hsub : (a * √(1 + s₁ ^ 2) + b * √(1 + s₂ ^ 2)) ^ 2 - (1 + (a * s₁ + b * s₂) ^ 2) =
      2 * a * b * (√(1 + s₁ ^ 2) * √(1 + s₂ ^ 2) - (1 + s₁ * s₂)) := by
    linear_combination a ^ 2 * hs1 + b ^ 2 * hs2 + (a + b + 1) * hab
  linarith

private lemma differentiable_smoothAbs : Differentiable ℝ smoothAbs := fun s ↦ by
  have hpos : 1 + s ^ 2 ≠ 0 := by positivity
  have heq : smoothAbs = fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun x ↦ Real.sqrt_eq_rpow _
  rw [heq]
  exact ((differentiableAt_const (1 : ℝ)).add (differentiableAt_id.pow 2)).rpow_const (Or.inl hpos)

private abbrev witnessCost (v : DecisionVec 2 witnessR) (z : FullData unitIcc witnessW) : ℝ :=
  smoothAbs (v 0 0 - (z.1 : ℝ)) + smoothAbs (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))

private lemma two_le_witnessCost (v : DecisionVec 2 witnessR) (z : FullData unitIcc witnessW) :
    2 ≤ witnessCost v z := by
  linarith [one_le_smoothAbs (v 0 0 - (z.1 : ℝ)),
    one_le_smoothAbs (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))]

private lemma witnessCost_zero_le_four (z : FullData unitIcc witnessW) :
    witnessCost 0 z ≤ 4 := by
  have hx0 : (0 : ℝ) ≤ (z.1 : ℝ) := z.1.2.1
  have hx1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
  have hw0 : (0 : ℝ) ≤ (z.2 0 : ℝ) := (z.2 0).2.1
  have hw1 : (z.2 0 : ℝ) ≤ 1 := (z.2 0).2.2
  have h1 : smoothAbs (0 - (z.1 : ℝ)) ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : smoothAbs (0 + 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ≤ 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc witnessCost 0 z
      = smoothAbs (0 - (z.1 : ℝ)) + smoothAbs (0 + 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) := rfl
    _ ≤ 3 / 2 + 5 / 2 := add_le_add h1 h2
    _ = 4 := by norm_num

private lemma abs_coord_le_norm_decisionVec2 (v : DecisionVec 2 witnessR) (t : Fin 2) :
    |v t 0| ≤ ‖v‖ := by
  have hsq : (v t 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [decisionVec_norm_sq, Fin.sum_univ_two]
    fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_one] <;>
      nlinarith [sq_nonneg (v 0 0), sq_nonneg (v 1 0)]
  nlinarith [norm_nonneg v, abs_nonneg (v t 0), sq_abs (v t 0)]

private lemma assumption2_witnessCost : Assumption2 witnessCost 3 := by
  rw [assumption2_iff]
  refine ⟨by norm_num, fun z v₁ v₂ ↦ ?_⟩
  have hd0 : |v₁ 0 0 - v₂ 0 0| ≤ ‖v₁ - v₂‖ := abs_coord_le_norm_decisionVec2 (v₁ - v₂) 0
  have hd1 : |v₁ 1 0 - v₂ 1 0| ≤ ‖v₁ - v₂‖ := abs_coord_le_norm_decisionVec2 (v₁ - v₂) 1
  have h1 := smoothAbs_lip (v₁ 0 0 - (z.1 : ℝ)) (v₂ 0 0 - (z.1 : ℝ))
  have h2 := smoothAbs_lip (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))
    (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))
  rw [show (v₁ 0 0 - (z.1 : ℝ)) - (v₂ 0 0 - (z.1 : ℝ)) = v₁ 0 0 - v₂ 0 0 by ring] at h1
  rw [show (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) -
      (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) =
      (v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0) by ring] at h2
  have htri := abs_add_le (smoothAbs (v₁ 0 0 - (z.1 : ℝ)) - smoothAbs (v₂ 0 0 - (z.1 : ℝ)))
    (smoothAbs (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) -
      smoothAbs (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)))
  have hadd := abs_add_le (v₁ 0 0 - v₂ 0 0) (v₁ 1 0 - v₂ 1 0)
  have heq : witnessCost v₁ z - witnessCost v₂ z =
      (smoothAbs (v₁ 0 0 - (z.1 : ℝ)) - smoothAbs (v₂ 0 0 - (z.1 : ℝ))) +
      (smoothAbs (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) -
        smoothAbs (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))) := by ring
  rw [heq]; linarith

private lemma differentiable_coord_decisionVec2 (t : Fin 2) :
    Differentiable ℝ (fun v : DecisionVec 2 witnessR ↦ v t 0) := by
  let L : DecisionVec 2 witnessR →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun s : Fin 2 ↦ EuclideanSpace ℝ (Fin (witnessR s))) t)
  exact L.differentiable

private lemma assumption3_witnessCost : Assumption3 witnessCost := by
  rw [assumption3_iff]
  intro z
  refine ⟨⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · simp only [witnessCost, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply]
    have hc1 := convexOn_smoothAbs.2 (Set.mem_univ (v₁ 0 0 - (z.1 : ℝ)))
      (Set.mem_univ (v₂ 0 0 - (z.1 : ℝ))) ha hb hab
    have hc2 := convexOn_smoothAbs.2
      (Set.mem_univ (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)))
      (Set.mem_univ (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))) ha hb hab
    simp only [smul_eq_mul] at hc1 hc2
    have he1 : a * v₁ 0 0 + b * v₂ 0 0 - (z.1 : ℝ) =
        a * (v₁ 0 0 - (z.1 : ℝ)) + b * (v₂ 0 0 - (z.1 : ℝ)) := by
      linear_combination (z.1 : ℝ) * hab
    have he2 : a * v₁ 0 0 + b * v₂ 0 0 + (a * v₁ 1 0 + b * v₂ 1 0) - (z.1 : ℝ) - (z.2 0 : ℝ) =
        a * (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) +
          b * (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) := by
      have hz0 : (z.2 0 : ℝ) = (z.2 0).1 := rfl
      rw [hz0]
      linear_combination ((z.1 : ℝ) + (z.2 0).1) * hab
    rw [he1, he2]; linarith
  · have h0 := differentiable_coord_decisionVec2 0
    have h1 := differentiable_coord_decisionVec2 1
    exact (differentiable_smoothAbs.comp (h0.sub (differentiable_const _))).add
      (differentiable_smoothAbs.comp
        (((h0.add h1).sub (differentiable_const _)).sub (differentiable_const _)))

private lemma measurable_witnessCost (v : DecisionVec 2 witnessR) :
    Measurable (fun z : FullData unitIcc witnessW ↦ witnessCost v z) := by
  have hcont : Continuous (fun z : FullData unitIcc witnessW ↦ witnessCost v z) := by fun_prop
  exact hcont.measurable

private def witnessUStar : AugmentedRule unitIcc witnessW witnessR := fun t ↦
  match t with
  | ⟨0, _⟩ =>
      ⟨fun p ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (p.1 : ℝ),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          continuous_subtype_val.comp continuous_fst)⟩
  | ⟨1, _⟩ =>
      ⟨fun p ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (p.2 (0 : Fin 1) : ℝ),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd))⟩

private lemma isMinOn_witnessUStar :
    IsMinOn (uncondExpectedCost witnessCost witnessMeasure) Set.univ witnessUStar := by
  intro u _
  change uncondExpectedCost witnessCost witnessMeasure witnessUStar ≤
    uncondExpectedCost witnessCost witnessMeasure u
  rw [uncondExpectedCost_def, uncondExpectedCost_def]
  have huStar_eq : ∀ z : FullData unitIcc witnessW,
      witnessCost (evalAugmentedRule witnessUStar z) z = 2 := fun z ↦ by
    have h0 : evalAugmentedRule witnessUStar z 0 0 = (z.1 : ℝ) := by
      simp [evalAugmentedRule_apply, witnessUStar, prefixDataProj_def]
    have h1 : evalAugmentedRule witnessUStar z 1 0 = (z.2 0 : ℝ) := by
      simp [evalAugmentedRule_apply, witnessUStar, prefixDataProj_def]
    rw [witnessCost, h0, h1]
    norm_num [smoothAbs]
  refine integral_mono integrable_witnessMeasure integrable_witnessMeasure fun z ↦ ?_
  rw [huStar_eq z]; exact two_le_witnessCost _ z

private def huberPos (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then s ^ 2 / 2 else s - 1 / 2

private lemma huberPos_nonneg (s : ℝ) : 0 ≤ huberPos s := by
  unfold huberPos
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · linarith

private lemma huberPos_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < huberPos s := by
  unfold huberPos
  split_ifs with h1 h2
  · linarith
  · positivity
  · linarith

private lemma hasDerivAt_huberPos (s : ℝ) :
    HasDerivAt huberPos (max 0 (min 1 s)) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hloc : huberPos =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with x hx
      simp [huberPos, le_of_lt hx]
    rw [max_eq_left ((min_le_right 1 s).trans hs0.le)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hloc
  · rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num, hasDerivAt_iff_tendsto_slope_zero]
    have hloc : (fun t : ℝ ↦ t⁻¹ • (huberPos (0 + t) - huberPos 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ if t ≤ 0 then 0 else t / 2 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with t ht1 ht0
      have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
      simp only [zero_add, smul_eq_mul, huberPos, le_refl, ↓reduceIte, sub_zero]
      split_ifs with h1 h2
      · simp
      · field_simp [htne]
      · exfalso; linarith [Set.mem_Iio.mp ht1]
    refine Filter.Tendsto.congr' hloc.symm ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε))]
      with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero]
    split_ifs
    · simpa using hε
    · rw [abs_div, abs_two]; linarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hloc : huberPos =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ 2 / 2 := by
        filter_upwards [Ioo_mem_nhds hs0 hs1] with x hx
        simp [huberPos, not_le.mpr hx.1, hx.2.le]
      rw [min_eq_right hs1.le, max_eq_right hs0.le]
      exact (by simpa using (hasDerivAt_pow 2 s).div_const 2 :
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s).congr_of_eventuallyEq hloc
    · rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num, hasDerivAt_iff_tendsto_slope_zero]
      have hloc : (fun t : ℝ ↦ t⁻¹ • (huberPos (1 + t) - huberPos 1)) =ᶠ[𝓝[≠] 0]
          fun t : ℝ ↦ if t ≤ 0 then 1 + t / 2 else 1 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
          self_mem_nhdsWithin] with t ht1 ht0
        have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
        have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht1]
        simp only [smul_eq_mul, huberPos, not_le.mpr zero_lt_one, le_refl, ↓reduceIte, one_pow,
          not_le.mpr hpos]
        split_ifs with h1 h2
        · field_simp [htne]; ring
        · exfalso; linarith
        · exfalso; linarith
        · field_simp [htne]; ring
      refine Filter.Tendsto.congr' hloc.symm ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε))]
        with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [Real.dist_eq]
      split_ifs
      · simp only [add_sub_cancel_left, abs_div, abs_two]; linarith
      · simpa using hε
    · have hloc : huberPos =ᶠ[𝓝 s] fun x : ℝ ↦ x - 1 / 2 := by
        filter_upwards [Ioi_mem_nhds hs1] with x hx
        simp [huberPos, not_le.mpr (lt_trans zero_lt_one hx), not_le.mpr hx]
      rw [min_eq_left hs1.le, max_eq_right zero_le_one]
      exact (by simpa using (hasDerivAt_id s).sub_const (1 / 2 : ℝ) :
        HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 s).congr_of_eventuallyEq hloc

private lemma convexOn_huberPos : ConvexOn ℝ Set.univ huberPos := by
  refine Monotone.convexOn_univ_of_deriv (fun s ↦ (hasDerivAt_huberPos s).differentiableAt) ?_
  intro a b hab
  rw [(hasDerivAt_huberPos a).deriv, (hasDerivAt_huberPos b).deriv]
  exact max_le_max_left 0 (min_le_min_left 1 hab)

private lemma huberPos_lip (s₁ s₂ : ℝ) : |huberPos s₁ - huberPos s₂| ≤ |s₁ - s₂| := by
  have hbound : ∀ x : ℝ, ‖deriv huberPos x‖ ≤ (1 : ℝ) := fun x ↦ by
    rw [(hasDerivAt_huberPos x).deriv, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (C := 1)
    (fun x _ ↦ (hasDerivAt_huberPos x).differentiableAt)
    (fun x _ ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact hbound x)
    convex_univ
  simpa [Real.dist_eq] using hlip.dist_le_mul s₁ (Set.mem_univ s₁) s₂ (Set.mem_univ s₂)

private def witnessConstraint (_ : Fin 1) (v : DecisionVec 2 witnessR) : ℝ :=
  let s := v 0 0 + v 1 0 - 1
  if s ≤ 0 then s else √(huberPos s)

private lemma constraintViolation_witnessConstraint (v : DecisionVec 2 witnessR) :
    constraintViolation witnessConstraint v = huberPos (v 0 0 + v 1 0 - 1) := by
  rw [constraintViolation_def, Fin.sum_univ_one]
  dsimp only [witnessConstraint]
  split_ifs with hs
  · rw [max_eq_left hs, zero_pow two_ne_zero]; simp [huberPos, hs]
  · rw [max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt (huberPos_nonneg _)]

private lemma witnessConstraint_feasible_iff (v : DecisionVec 2 witnessR) :
    IsVecFeasible witnessConstraint v ↔ v 0 0 + v 1 0 ≤ 1 := by
  rw [isVecFeasible_iff, Fin.forall_fin_one]
  dsimp only [witnessConstraint]
  split_ifs with hs
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ hs⟩
  · push Not at hs
    have hpos : 0 < √(huberPos (v 0 0 + v 1 0 - 1)) :=
      Real.sqrt_pos.mpr (huberPos_pos_of_pos hs)
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma assumption2_penalized_witness {ψ : ℝ} (hψ : 0 < ψ) :
    Assumption2 (penalizedLoss witnessCost witnessConstraint ψ) (3 + √2 * ψ) := by
  rw [assumption2_iff]
  refine ⟨by positivity, fun z v₁ v₂ ↦ ?_⟩
  have hc := ((assumption2_iff witnessCost 3).mp assumption2_witnessCost).2 z v₁ v₂
  have hv12 : |huberPos (v₁ 0 0 + v₁ 1 0 - 1) - huberPos (v₂ 0 0 + v₂ 1 0 - 1)| ≤
      √2 * ‖v₁ - v₂‖ := by
    refine (huberPos_lip _ _).trans ?_
    rw [show (v₁ 0 0 + v₁ 1 0 - 1) - (v₂ 0 0 + v₂ 1 0 - 1) =
      (v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0) by ring]
    have hsq : ((v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0)) ^ 2 ≤ (√2 * ‖v₁ - v₂‖) ^ 2 := by
      have hnsq : ‖v₁ - v₂‖ ^ 2 = (v₁ 0 0 - v₂ 0 0) ^ 2 + (v₁ 1 0 - v₂ 1 0) ^ 2 := by
        rw [decisionVec_norm_sq, Fin.sum_univ_two]; simp
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnsq]
      nlinarith [sq_nonneg ((v₁ 0 0 - v₂ 0 0) - (v₁ 1 0 - v₂ 1 0))]
    nlinarith [abs_nonneg ((v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0)),
      sq_abs ((v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0)),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (v₁ - v₂))]
  simp only [penalizedLoss_def, constraintViolation_witnessConstraint]
  have htri : |(witnessCost v₁ z + ψ * huberPos (v₁ 0 0 + v₁ 1 0 - 1)) -
      (witnessCost v₂ z + ψ * huberPos (v₂ 0 0 + v₂ 1 0 - 1))| ≤
      |witnessCost v₁ z - witnessCost v₂ z| +
        ψ * |huberPos (v₁ 0 0 + v₁ 1 0 - 1) - huberPos (v₂ 0 0 + v₂ 1 0 - 1)| := by
    rw [show (witnessCost v₁ z + ψ * huberPos (v₁ 0 0 + v₁ 1 0 - 1)) -
        (witnessCost v₂ z + ψ * huberPos (v₂ 0 0 + v₂ 1 0 - 1)) =
        (witnessCost v₁ z - witnessCost v₂ z) +
          ψ * (huberPos (v₁ 0 0 + v₁ 1 0 - 1) - huberPos (v₂ 0 0 + v₂ 1 0 - 1)) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hψ]
  linarith [mul_le_mul_of_nonneg_left hv12 hψ.le]

private def witnessLam (N : ℕ) : ℝ :=
  if N = 0 then 1 else 1 / √(√(N : ℝ))

private lemma witnessLam_pos (N : ℕ) : 0 < witnessLam N := by
  unfold witnessLam; split_ifs with h
  · exact zero_lt_one
  · have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h); positivity

private lemma tendsto_sqrt_atTop : Tendsto (fun x : ℝ ↦ √x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx ↦ (le_max_right 0 b).trans ?_⟩
  rw [← Real.sqrt_sq (le_max_left 0 b)]; exact Real.sqrt_le_sqrt hx

private lemma tendsto_witnessLam_zero : Tendsto witnessLam atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 / √(√(N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h0 : N ≠ 0 := by omega
  simp [witnessLam, h0]

private lemma tendsto_witnessLam_mul_sqrt :
    Tendsto (fun N : ℕ ↦ witnessLam (N + 1) * √(N + 1 : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ ↦ √(√(N + 1 : ℝ))) atTop atTop := by
    have hnat : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hnat)
  refine h1.congr fun N ↦ ?_
  simp only [witnessLam, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hpos : 0 < √(N + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < √(√(N + 1 : ℝ)) := Real.sqrt_pos.mpr hpos
  field_simp [hspos.ne']
  exact Real.sq_sqrt hpos.le

/-- **Intended-domain non-vacuity (unconstrained 2-stage compact Gaussian RKHS)**:
on compact intervals $X = W_0 = W_1 = [0, 1]$ with universal product Gaussian stage kernels, a
non-degenerate two-point probability mixture $\mu = \frac{1}{2}\delta_{(0,(0,0))} +
\frac{1}{2}\delta_{(1,(1,1))}$, and the smooth convex 3-Lipschitz 2-stage cost
$c(v, z) = \sqrt{1 + (v_0 - x)^2} + \sqrt{1 + (v_0 + v_1 - x - w_0)^2}$, ALL hypotheses and
conclusions of `Assumption1 H 1`, `Assumption2 c 3`, `Assumption3 c`,
`theorem1_convergence_rate_bddBelow`, `corollary1_l1_convergence`, `isCompact_kernelFeatureRange`,
and `coveringNumber_pruningCoverRadius_ne_top` hold simultaneously. -/
theorem intended_domain_nonvacuity_unconstrained :
    let X : Type := Set.Icc (0 : ℝ) 1
    let W : Fin 2 → Type := fun _ ↦ X
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let K : (t : Fin 2) → PrefixData X W t → PrefixData X W t → ℝ :=
      fun t p q ↦
        Real.exp (-1 * ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2) *
          ∏ s : Fin t.1, Real.exp (-1 * ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2)
    let c : DecisionVec 2 r → FullData X W → ℝ :=
      fun v z ↦ √(1 + (v 0 0 - (z.1 : ℝ)) ^ 2) +
        √(1 + (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ^ 2)
    ∃ (hk : ∀ t : Fin 2, Matrix.PosSemidef (K t))
      (μ : Measure (FullData X W))
      (_ : IsProbabilityMeasure μ)
      (uStar : AugmentedRule X W r)
      (lam : ℕ → ℝ),
      let H : Fin 2 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData X W t) ℝ := fun t ↦ (hk t).rkhs
      (∃ z₀ z₁ : FullData X W, z₀ ≠ z₁ ∧ μ {z₀} = 1 / 2 ∧ μ {z₁} = 1 / 2) ∧
      Assumption1 (X := X) (W := W) H 1 ∧
      Assumption2 c 3 ∧
      Assumption3 c ∧
      (∀ v, Measurable (fun z ↦ c v z)) ∧
      Integrable (fun z ↦ c 0 z) μ ∧
      IsMinOn (uncondExpectedCost c μ) Set.univ uStar ∧
      IsCompact (kernelFeatureRange (X := X) (W := W) H) ∧
      Metric.coveringNumber (pruningCoverRadius 1 1 3)
        (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ ∧
      (∀ (M : ℕ) (u_lam : ProductRKHS H r),
        IsMinOn (regExpectedLoss H c μ (1 / 2)) Set.univ u_lam →
        let η : ℝ := 1 / √(M + 1 : ℝ)
        (∫ S, (regExpectedLoss H c μ (1 / 2)
              (smokEmpiricalMin H c (1 / 2) (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2) (smokZeroInit H) S) -
            regExpectedLoss H c μ (1 / 2) u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
          ((expectedLoss H c μ 0 - 2) / 1 ^ 2 + 2 * 1 * 1 * 3 + 8 * 1 ^ 2 * 3 ^ 2 +
            2 * 1 * 1 * 3 + 1 ^ 2 + 2 * rademacherConst 2 r * 1 ^ 2 * 3 ^ 2 / 1) *
            (η / (1 / 2))) ∧
      Tendsto (fun M : ℕ ↦
          let η : ℝ := 1 / √(M + 1 : ℝ)
          ∫ S, |expectedLoss H c μ
              (smokEmpiricalMin H c (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
                (smokZeroInit H) S) - uncondExpectedCost c μ uStar|
            ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ))
        atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  refine ⟨witnessStageK_posSemidef, witnessMeasure, isProbabilityMeasure_witnessMeasure,
    witnessUStar, witnessLam, ?_⟩
  let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
    fun t ↦ (witnessStageK_posSemidef t).rkhs
  have hA1 : Assumption1 (X := unitIcc) (W := witnessW) H 1 := assumption1_witness
  have hnondeg : ∃ z₀ z₁ : FullData unitIcc witnessW,
      z₀ ≠ z₁ ∧ witnessMeasure {z₀} = 1 / 2 ∧ witnessMeasure {z₁} = 1 / 2 := by
    have hne : witnessZ0 ≠ witnessZ1 := fun h ↦ by
      have := congrArg (fun z : FullData unitIcc witnessW ↦ (z.1 : ℝ)) h
      simp [witnessZ0, witnessZ1, witnessZero, witnessOne] at this
    refine ⟨witnessZ0, witnessZ1, hne, ?_, ?_⟩
    · simp [witnessMeasure, Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm]
    · simp [witnessMeasure, Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  have hlow : ∀ u : ProductRKHS H witnessR, 2 ≤ expectedLoss H witnessCost witnessMeasure u := by
    intro u
    rw [expectedLoss_def, show (2 : ℝ) = ∫ _z, (2 : ℝ) ∂witnessMeasure by simp [Measure.real_def]]
    exact integral_mono (integrable_const 2) integrable_witnessMeasure fun z ↦
      two_le_witnessCost _ z
  have hthm1 : ∀ (M : ℕ) (u_lam : ProductRKHS H witnessR),
      IsMinOn (regExpectedLoss H witnessCost witnessMeasure (1 / 2)) Set.univ u_lam →
      let η : ℝ := 1 / √(M + 1 : ℝ)
      (∫ S, (regExpectedLoss H witnessCost witnessMeasure (1 / 2)
            (smokEmpiricalMin H witnessCost (1 / 2) (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
              (smokZeroInit H) S) -
          regExpectedLoss H witnessCost witnessMeasure (1 / 2) u_lam)
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ witnessMeasure)) ≤
        ((expectedLoss H witnessCost witnessMeasure 0 - 2) / 1 ^ 2 + 2 * 1 * 1 * 3 +
          8 * 1 ^ 2 * 3 ^ 2 + 2 * 1 * 1 * 3 + 1 ^ 2 +
          2 * rademacherConst 2 witnessR * 1 ^ 2 * 3 ^ 2 / 1) * (η / (1 / 2)) := by
    intro M u_lam hmin
    have hsqrt1 : (1 : ℝ) ≤ √(M + 1 : ℝ) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(M + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hη_lam : (1 / √(M + 1 : ℝ)) * (1 / 2) ≤ 1 := by
      have := div_le_one_of_le₀ hsqrt1 (Real.sqrt_nonneg _)
      nlinarith
    refine (theorem1_convergence_rate_bddBelow (M := M) H hA1 assumption2_witnessCost
      assumption3_witnessCost measurable_witnessCost integrable_witnessMeasure
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      zero_lt_one zero_le_one hη_lam hlow hmin).trans_eq (by ring)
  have hcor1 := corollary1_l1_convergence H hA1 assumption2_witnessCost assumption3_witnessCost
    measurable_witnessCost integrable_witnessMeasure zero_lt_one zero_le_one witnessUStar
    isMinOn_witnessUStar witnessLam witnessLam_pos tendsto_witnessLam_zero
    tendsto_witnessLam_mul_sqrt
  exact ⟨hnondeg, hA1, assumption2_witnessCost, assumption3_witnessCost, measurable_witnessCost,
    integrable_witnessMeasure, isMinOn_witnessUStar, isCompact_kernelFeatureRange H hA1,
    coveringNumber_pruningCoverRadius_ne_top H hA1 zero_lt_one zero_lt_one (by norm_num),
    hthm1, hcor1⟩

/-- **Intended-domain non-vacuity (constrained 2-stage compact Gaussian RKHS)**:
on the same 2-stage compact Gaussian RKHS problem with nontrivial Huber-squared-hinge constraint
$g_0(v)$ whose feasible region is $\{v_0 + v_1 \le 1\}$ (satisfied by $\hat{\mathbf{u}} = 0$ with
$c(0, z) \le 4$, and violated by the unconstrained minimizer at $z_1 = (1, (1, 1))$), ALL
hypotheses and conclusions of `lemma7_tendsto_constraintViolation_zero` and
`corollary2a_constraintViolation_eventually_lt` hold simultaneously. -/
theorem intended_domain_nonvacuity_constrained :
    let X : Type := Set.Icc (0 : ℝ) 1
    let W : Fin 2 → Type := fun _ ↦ X
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let K : (t : Fin 2) → PrefixData X W t → PrefixData X W t → ℝ :=
      fun t p q ↦
        Real.exp (-1 * ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2) *
          ∏ s : Fin t.1, Real.exp (-1 * ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2)
    let c : DecisionVec 2 r → FullData X W → ℝ :=
      fun v z ↦ √(1 + (v 0 0 - (z.1 : ℝ)) ^ 2) +
        √(1 + (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ^ 2)
    ∃ (hk : ∀ t : Fin 2, Matrix.PosSemidef (K t))
      (μ : Measure (FullData X W))
      (_ : IsProbabilityMeasure μ)
      (g : Fin 1 → DecisionVec 2 r → ℝ)
      (lam : ℕ → ℝ)
      (u_lam_psi : ℝ → ProductRKHS (fun t ↦ (hk t).KolmogorovSpace) r),
      let H : Fin 2 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData X W t) ℝ := fun t ↦ (hk t).rkhs
      (∀ v, IsVecFeasible g v ↔ v 0 0 + v 1 0 ≤ 1) ∧
      (∀ z, IsVecFeasible g (evalDecision H (0 : ProductRKHS H r) z)) ∧
      (∃ v : DecisionVec 2 r, ¬ IsVecFeasible g v) ∧
      (∀ z, c (evalDecision H (0 : ProductRKHS H r) z) z ≤ 4) ∧
      (∀ ψ > 0, Assumption2 (penalizedLoss c g ψ) (3 + √2 * ψ)) ∧
      (∀ ψ > 0, Assumption3 (penalizedLoss c g ψ)) ∧
      (∀ ψ > 0, IsMinOn (regExpectedLoss H (penalizedLoss c g ψ) μ 1) Set.univ (u_lam_psi ψ)) ∧
      Tendsto (fun ψ : ℝ ↦ ∫ z, constraintViolation g (evalDecision H (u_lam_psi ψ) z) ∂μ)
        atTop (𝓝 0) ∧
      ∀ δ > 0, ∀ᶠ ψ : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
        let η : ℝ := 1 / √(M + 1 : ℝ)
        (∫ S, (∫ z, constraintViolation g (evalDecision H
              (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
                (fun _ ↦ 1 * η ^ 2) (smokZeroInit H) S) z) ∂μ)
            ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) < δ := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
    fun t ↦ (witnessStageK_posSemidef t).rkhs
  have hA1 : Assumption1 (X := unitIcc) (W := witnessW) H 1 := assumption1_witness
  have hp3 : ∀ ψ > 0, Assumption3 (penalizedLoss witnessCost witnessConstraint ψ) := by
    intro ψ hψ
    rw [assumption3_iff]
    intro z
    have hcv_conv : ConvexOn ℝ Set.univ (fun v : DecisionVec 2 witnessR ↦
        huberPos (v 0 0 + v 1 0 - 1)) := by
      refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply]
      have hc := convexOn_huberPos.2 (Set.mem_univ (v₁ 0 0 + v₁ 1 0 - 1))
        (Set.mem_univ (v₂ 0 0 + v₂ 1 0 - 1)) ha hb hab
      simp only [smul_eq_mul] at hc
      rw [show a * v₁ 0 0 + b * v₂ 0 0 + (a * v₁ 1 0 + b * v₂ 1 0) - 1 =
        a * (v₁ 0 0 + v₁ 1 0 - 1) + b * (v₂ 0 0 + v₂ 1 0 - 1) by
          linear_combination (1 : ℝ) * hab]
      exact hc
    have hcv_diff : Differentiable ℝ (fun v : DecisionVec 2 witnessR ↦
        huberPos (v 0 0 + v 1 0 - 1)) :=
      Differentiable.comp (fun x ↦ (hasDerivAt_huberPos x).differentiableAt)
        (((differentiable_coord_decisionVec2 0).add
          (differentiable_coord_decisionVec2 1)).sub (differentiable_const 1))
    have hpen_eq : (fun v ↦ penalizedLoss witnessCost witnessConstraint ψ v z) =
        fun v ↦ witnessCost v z + ψ * huberPos (v 0 0 + v 1 0 - 1) :=
      funext fun v ↦ by simp [penalizedLoss_def, constraintViolation_witnessConstraint]
    rw [hpen_eq]
    refine ⟨((assumption3_iff witnessCost).mp assumption3_witnessCost z).1.add
        (hcv_conv.smul hψ.le),
      ((assumption3_iff witnessCost).mp assumption3_witnessCost z).2.add
        ((differentiable_const ψ).mul hcv_diff)⟩
  have hm_p : ∀ ψ > 0, ∀ v,
      Measurable (fun z ↦ penalizedLoss witnessCost witnessConstraint ψ v z) :=
    fun ψ _ v ↦ by
      have heq : (fun z ↦ penalizedLoss witnessCost witnessConstraint ψ v z) =
          fun z ↦ witnessCost v z + ψ * constraintViolation witnessConstraint v :=
        funext fun z ↦ penalizedLoss_def _ _ _ _ _
      rw [heq]; exact (measurable_witnessCost v).add measurable_const
  have hp0 : ∀ ψ > 0, Integrable (fun z ↦ penalizedLoss witnessCost witnessConstraint ψ 0 z)
      witnessMeasure := fun _ _ ↦ integrable_witnessMeasure
  have hg_cont : ∀ q : Fin 1, Continuous (witnessConstraint q) := fun _ ↦ by
    have hhub_cont : Continuous huberPos :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_huberPos x).continuousAt
    have hs_cont : Continuous (fun v : DecisionVec 2 witnessR ↦ v 0 0 + v 1 0 - 1) :=
      ((differentiable_coord_decisionVec2 0).continuous.add
        (differentiable_coord_decisionVec2 1).continuous).sub continuous_const
    have hif_cont : Continuous (fun s : ℝ ↦ if s ≤ 0 then s else √(huberPos s)) :=
      Continuous.if (fun x hx ↦ by
        have h0 : x = 0 := by
          simpa [show {x : ℝ | x ≤ 0} = Set.Iic 0 from rfl, frontier_Iic] using hx
        simp [h0, huberPos]) continuous_id hhub_cont.sqrt
    exact hif_cont.comp hs_cont
  have hex : ∀ ψ : ℝ, 0 < ψ → ∃ u : ProductRKHS H witnessR,
      IsMinOn (regExpectedLoss H (penalizedLoss witnessCost witnessConstraint ψ)
        witnessMeasure 1) Set.univ u := fun ψ hψ ↦
    (existsUnique_isMinOn_regExpectedLoss H hA1 (assumption2_penalized_witness hψ) (hp3 ψ hψ)
      (hm_p ψ hψ) (hp0 ψ hψ) zero_lt_one).exists
  let u_lam_psi : ℝ → ProductRKHS H witnessR := fun ψ ↦
    if hψ : 0 < ψ then (hex ψ hψ).choose else 0
  have hu_min : ∀ ψ > 0,
      IsMinOn (regExpectedLoss H (penalizedLoss witnessCost witnessConstraint ψ)
        witnessMeasure 1) Set.univ (u_lam_psi ψ) := fun ψ hψ ↦ by
    dsimp only [u_lam_psi]
    rw [dite_eq_left hψ]
    exact (hex ψ hψ).choose_spec
  have hfeas0 : ∀ z, IsVecFeasible witnessConstraint
      (evalDecision H (0 : ProductRKHS H witnessR) z) := fun z ↦ by
    rw [witnessConstraint_feasible_iff]; simp
  have hC0 : ∀ z, witnessCost (evalDecision H (0 : ProductRKHS H witnessR) z) z ≤ 4 := fun z ↦ by
    rw [evalDecision_zero]; exact witnessCost_zero_le_four z
  have hinfeas : ∃ v : DecisionVec 2 witnessR, ¬ IsVecFeasible witnessConstraint v := by
    refine ⟨WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ), ?_⟩
    rw [witnessConstraint_feasible_iff]; norm_num
  have hlem7 := lemma7_tendsto_constraintViolation_zero H hA1 assumption2_witnessCost
    measurable_witnessCost integrable_witnessMeasure zero_lt_one hg_cont hfeas0 hC0 hu_min
  have hcor2a := corollary2a_constraintViolation_eventually_lt H hA1 assumption2_witnessCost
    measurable_witnessCost integrable_witnessMeasure two_le_witnessCost hfeas0 hC0
    (fun ψ hψ ↦ assumption2_penalized_witness hψ) hp3 hm_p hp0 zero_lt_one zero_le_one
    witnessLam witnessLam_pos tendsto_witnessLam_zero tendsto_witnessLam_mul_sqrt
  exact ⟨witnessStageK_posSemidef, witnessMeasure, isProbabilityMeasure_witnessMeasure,
    witnessConstraint, witnessLam, u_lam_psi,
    witnessConstraint_feasible_iff, hfeas0, hinfeas, hC0,
    fun ψ hψ ↦ assumption2_penalized_witness hψ, hp3, hu_min, hlem7, hcor2a⟩

end TwoStageGaussianWitness

end Papers.arxiv_2303_06515
