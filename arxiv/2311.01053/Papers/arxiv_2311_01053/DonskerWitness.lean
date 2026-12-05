module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v1),
   https://arxiv.org/abs/2311.01053v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01053.LaggedWalkLimit

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.BrokenLine
import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.FunctionalLimit.MaximalInequality
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bivariate Donsker Witness for Regression-Based Airborne Fraction (Remark S2)

This module builds on `Papers.arxiv_2311_01053.LaggedWalkLimit` to construct an explicit
independent stationary-ergodic non-Gaussian realization `(u, ξ)` (with Rademacher marginal laws)
together with a bivariate Brownian motion `B` on $\mathcal{D}[0, 1]^2$ jointly satisfying
cointegration (`IsCointegratedWith`), all hypotheses of Proposition S1, and all hypotheses of
Remark S1 (Remark S2).

## Main declarations

- **Remark S2 (independent stationary-ergodic Donsker realization)**:
  `exists_cointegrated_bivariate_donsker_witness`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v1`, strictly before `\end{document}`):
- Section S1, Remark S2 (lines 670–672): `exists_cointegrated_bivariate_donsker_witness`.
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

section BivariateDonskerWitness

private lemma sum_Icc_one_eq_sum_range_dw (f : ℕ → ℝ) :
    ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1)
  | 0 => by simp
  | T + 1 => by
      have hset : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), sum_Icc_one_eq_sum_range_dw f T,
        Finset.sum_range_succ, add_comm]

private noncomputable def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

private lemma isProbabilityMeasure_rademacherLaw : IsProbabilityMeasure rademacherLaw := by
  refine ⟨?_⟩
  simp only [rademacherLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

private lemma memLp_id_rademacherLaw : MemLp (id : ℝ → ℝ) 2 rademacherLaw := by
  have := isProbabilityMeasure_rademacherLaw
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
  dsimp only [rademacherLaw]
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_rademacherLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherLaw = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  dsimp only [rademacherLaw]
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma measurable_donskerWalkPath (n : ℕ) :
    Measurable (fun x : ℕ → ℝ ↦ (√(n : ℝ))⁻¹ • brokenLine n x) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  have hcomp : (fun x : ℕ → ℝ ↦ ((√(n : ℝ))⁻¹ • brokenLine n x) t) = fun x : ℕ → ℝ ↦
      (√(n : ℝ))⁻¹ * (∑ j ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, x j +
        ((n : ℝ) * (t : ℝ) - (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ)) * x ⌊(n : ℝ) * (t : ℝ)⌋₊) := by
    ext x; simp [brokenLine_apply]
  rw [hcomp]
  exact ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).add
    ((measurable_pi_apply _).const_mul _)).const_mul _

private lemma lipschitzWith_ofContinuous : LipschitzWith 1 SkorokhodD01.ofContinuous :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    rw [NNReal.coe_one, one_mul, SkorokhodD01.dist_eq]
    refine dist_le_sup_abs _ _ dist_nonneg fun t ↦ ?_
    simpa only [SkorokhodD01.ofContinuous_apply, Real.dist_eq] using
      ContinuousMap.dist_apply_le_dist (x := t) (f := f) (g := g)

private lemma dist_cadlagPartialSum_ofContinuous_donskerWalk_le {Ω : Type*} (u : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    dist (cadlagPartialSum u n ω)
      (SkorokhodD01.ofContinuous (donskerWalk n (fun k ω' ↦ u (k + 1) ω') ω)) ≤
      maxNormDivSqrt (fun k ω' ↦ u (k + 1) ω') n ω := by
  let X : ℕ → Ω → ℝ := fun k ω' ↦ u (k + 1) ω'
  refine dist_le_sup_abs _ _ (maxNormDivSqrt_nonneg X n ω) fun r ↦ ?_
  rw [SkorokhodD01.ofContinuous_apply, cadlagPartialSum_apply, donskerWalk_apply,
    smul_eq_mul, sum_Icc_one_eq_sum_range_dw (fun t ↦ u t ω),
    Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)),
    ← Real.sqrt_eq_rpow, abs_sub_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [brokenLine_zero_left, maxNormDivSqrt_zero]
  · rcases eq_or_lt_of_le (unitInterval.le_one' (t := r)) with hr1 | hr1
    · have hr1' : (r : ℝ) = 1 := congrArg Subtype.val hr1
      rw [brokenLine_sub_sum_range_eq_zero _ (Or.inl hr1'), abs_zero, mul_zero]
      exact maxNormDivSqrt_nonneg X n ω
    · have hbl := brokenLine_sub_sum_range_of_lt_one hn (fun j ↦ X j ω) (t := r) hr1
      have hmax := norm_div_sqrt_le_maxNormDivSqrt X hbl.1 ω
      rw [Real.norm_eq_abs] at hbl hmax
      calc (√(n : ℝ))⁻¹ * |brokenLine n (fun j ↦ X j ω) r -
              ∑ j ∈ Finset.range ⌊(n : ℝ) * (r : ℝ)⌋₊, X j ω|
          ≤ (√(n : ℝ))⁻¹ * |X ⌊(n : ℝ) * (r : ℝ)⌋₊ ω| :=
            mul_le_mul_of_nonneg_left hbl.2 (by positivity)
        _ = |X ⌊(n : ℝ) * (r : ℝ)⌋₊ ω| / √(n : ℝ) := by ring
        _ ≤ maxNormDivSqrt X n ω := hmax

/-- **Remark S2 (independent stationary-ergodic non-Gaussian bivariate Donsker realization)**:
for every $\alpha \neq 0$ and $z_0, b \in \mathbb{R}$ with $b \neq 0$, there exists an explicit
independent stationary-ergodic realization `(u, ξ)` (with non-Gaussian Rademacher marginal laws)
together with a bivariate Brownian motion `B` on $\mathcal{D}[0, 1]^2$ jointly satisfying
cointegration (`IsCointegratedWith`), all hypotheses of Proposition S1 (`IsErgodicProcess`,
$L^2$-integrability, zero mean, bivariate Donsker convergence in $\mathcal{D}[0, 1]^2$,
`IsBivariateBrownianD01`, positive definiteness of $\mathrm{Var}(B_1)$), and all hypotheses of
Remark S1 (`0 < Var[u 1; P]` and $\mathrm{Var}(B_1)_{0, 0} = \mathrm{Var}(u_1)$). -/
theorem exists_cointegrated_bivariate_donsker_witness {α z₀ b : ℝ} (hα : α ≠ 0) (hb : b ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u ξ : ℕ → Ω → ℝ) (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (B : Ω' → SkorokhodD01 × SkorokhodD01),
      Nontrivial Ω ∧ Nontrivial Ω' ∧
      IsCointegratedWith (fun t ω ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
        (driftEmissionLevel z₀ b ξ) α P ∧
      IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P ∧
      iIndepFun (fun k ω ↦ u (k + 1) ω) P ∧
      iIndepFun (fun k ω ↦ ξ (k + 1) ω) P ∧
      IndepFun (fun ω t ↦ u t ω) (fun ω t ↦ ξ t ω) P ∧
      MemLp (u 1) 2 P ∧ MemLp (ξ 1) 2 P ∧ 0 < Var[u 1; P] ∧
      vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0 ∧
      TendstoInDistribution (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω))
        atTop B (fun _ ↦ P) P' ∧
      IsBivariateBrownianD01 B P' ∧
      (vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])).PosDef ∧
      vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1]) 0 0 = Var[u 1; P] := by
  have := isProbabilityMeasure_rademacherLaw
  let Ω := ℕ → Bool → ℝ
  let P₀ : Measure (Bool → ℝ) := Measure.infinitePi fun _ : Bool ↦ rademacherLaw
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ P₀
  let u : ℕ → Ω → ℝ := fun t ω ↦ ω t false
  let ξ : ℕ → Ω → ℝ := fun t ω ↦ ω t true
  let Ω' := C(I, ℝ) × C(I, ℝ)
  let P' : Measure Ω' :=
    (stdWienerMeasure : Measure C(I, ℝ)).prod (stdWienerMeasure : Measure C(I, ℝ))
  let B : Ω' → SkorokhodD01 × SkorokhodD01 :=
    fun ω' ↦ (SkorokhodD01.ofContinuous ω'.1, SkorokhodD01.ofContinuous ω'.2)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  have hΩ_nontriv : Nontrivial Ω := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by
    have := congrFun (congrFun h 0) false; norm_num at this⟩⟩
  have hΩ'_nontriv : Nontrivial Ω' := inferInstance
  have hu_law : ∀ t : ℕ, HasLaw (u t) rademacherLaw P := fun t ↦ by
    refine ⟨(measurable_pi_apply false).comp (measurable_pi_apply t) |>.aemeasurable, ?_⟩
    rw [show u t = (fun f : Bool → ℝ ↦ f false) ∘ (fun ω : Ω ↦ ω t) from rfl,
      ← Measure.map_map (measurable_pi_apply false) (measurable_pi_apply t),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hξ_law : ∀ t : ℕ, HasLaw (ξ t) rademacherLaw P := fun t ↦ by
    refine ⟨(measurable_pi_apply true).comp (measurable_pi_apply t) |>.aemeasurable, ?_⟩
    rw [show ξ t = (fun f : Bool → ℝ ↦ f true) ∘ (fun ω : Ω ↦ ω t) from rfl,
      ← Measure.map_map (measurable_pi_apply true) (measurable_pi_apply t),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hr_mean : rademacherLaw[id] = 0 := by simp [integral_rademacherLaw]
  have hr_var : Var[(id : ℝ → ℝ); rademacherLaw] = 1 := by
    rw [variance_eq_sub memLp_id_rademacherLaw, hr_mean]
    simp [integral_rademacherLaw]; norm_num
  have hu_L2 : ∀ t : ℕ, MemLp (u t) 2 P := fun t ↦ (hu_law t).memLp memLp_id_rademacherLaw
  have hξ_L2 : ∀ t : ℕ, MemLp (ξ t) 2 P := fun t ↦ (hξ_law t).memLp memLp_id_rademacherLaw
  have hu_mean : ∀ t : ℕ, ∫ ω, u t ω ∂P = 0 := fun t ↦ (hu_law t).integral_eq.trans hr_mean
  have hξ_mean : ∀ t : ℕ, ∫ ω, ξ t ω ∂P = 0 := fun t ↦ (hξ_law t).integral_eq.trans hr_mean
  have hu_var : ∀ t : ℕ, Var[u t; P] = 1 := fun t ↦ (hu_law t).variance_eq.trans hr_var
  have hξ_var : ∀ t : ℕ, Var[ξ t; P] = 1 := fun t ↦ (hξ_law t).variance_eq.trans hr_var
  have hν_mean : vecMean P (fun ω ↦ ![u 1 ω, ξ 1 ω]) = 0 := by
    ext i; fin_cases i
    · simpa [vecMean_apply] using hu_mean 1
    · simpa [vecMean_apply] using hξ_mean 1
  have h_eval_indep : iIndepFun (fun (k : ℕ) (ω : Ω) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P₀)
  have h_eval_ident : ∀ k : ℕ, IdentDistrib (fun ω : Ω ↦ ω k) (fun ω : Ω ↦ ω 0) P P :=
    fun k ↦ Measure.identDistrib_eval_infinitePi P₀ k 0
  let π₀ : (Bool → ℝ) → Fin 2 → ℝ := fun f ↦ ![f false, f true]
  have hπ₀_meas : Measurable π₀ := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_pi_apply false
    · exact measurable_pi_apply true
  have hν_erg : IsErgodicProcess (fun k ω ↦ ![u (k + 1) ω, ξ (k + 1) ω]) P := by
    refine isErgodicProcess_of_iIndepFun_identDistrib ?_ fun k ↦ ?_
    · exact (h_eval_indep.precomp Nat.succ_injective).comp (fun _ ↦ π₀) (fun _ ↦ hπ₀_meas)
    · exact ((h_eval_ident (k + 1)).trans (h_eval_ident 1).symm).comp hπ₀_meas
  have h_all : iIndepFun (fun (p : ℕ × Bool) (ω : Ω) ↦ ω p.1 p.2) P :=
    iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : Bool) ↦ rademacherLaw) (fun _ _ ↦ measurable_id)
  have hu_indep : iIndepFun (fun k ω ↦ u (k + 1) ω) P :=
    h_all.precomp (g := fun k ↦ (k + 1, false)) fun a b h ↦
      Nat.succ.inj (congrArg Prod.fst h)
  have hξ_indep : iIndepFun (fun k ω ↦ ξ (k + 1) ω) P :=
    h_all.precomp (g := fun k ↦ (k + 1, true)) fun a b h ↦
      Nat.succ.inj (congrArg Prod.fst h)
  have h_sumElim_inj : Function.Injective (Sum.elim (fun t : ℕ ↦ (t, false))
      (fun t : ℕ ↦ (t, true))) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exfalso; have h2 := congrArg Prod.snd h; simp at h2
    · exfalso; have h2 := congrArg Prod.snd h; simp at h2
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  have h_uξ_all : iIndepFun (Sum.elim u ξ) P := by
    have h0 := h_all.precomp h_sumElim_inj
    rwa [show (fun i ω ↦ ω ((Sum.elim (fun t : ℕ ↦ (t, false))
        (fun t : ℕ ↦ (t, true))) i).1 ((Sum.elim (fun t : ℕ ↦ (t, false))
        (fun t : ℕ ↦ (t, true))) i).2) = Sum.elim u ξ from
      funext fun i ↦ by cases i <;> rfl] at h0
  have huξ_indep : IndepFun (fun ω t ↦ u t ω) (fun ω t ↦ ξ t ω) P :=
    h_uξ_all.indepFun_fun_sumElim
      (fun t ↦ (measurable_pi_apply false).comp (measurable_pi_apply t))
      (fun t ↦ (measurable_pi_apply true).comp (measurable_pi_apply t))
  have hcoint := isCointegratedWith_driftEmissionLevel (z₀ := z₀) hα hb
    (hν_erg.isStationaryProcess.comp_measurable (measurable_pi_apply 0))
    (hν_erg.isStationaryProcess.comp_measurable (measurable_pi_apply 1))
    ((hu_L2 1).integrable one_le_two) ((hξ_L2 1).integrable one_le_two) (hξ_mean 1)
  have hP'_indep : IndepFun (Prod.fst : Ω' → C(I, ℝ)) Prod.snd P' :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
      simp only [P', Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
      change Measure.map (id : Ω' → Ω') P' = P'
      rw [Measure.map_id])
  have hW_gp : IsGaussianProcess (fun (t : I) (γ : C(I, ℝ)) ↦ γ t) stdWienerMeasure := by
    refine ⟨fun J ↦ ?_⟩
    have hl := (hasLaw_evalFinset_wienerMeasure 1 J).hasGaussianLaw
    rwa [show ContinuousMap.evalFinset J = (fun (γ : C(I, ℝ)) (t : J) ↦ γ t) from
      funext fun γ ↦ ContinuousMap.evalFinset_def J γ] at hl
  have hB_meas : AEMeasurable B P' :=
    (lipschitzWith_ofContinuous.continuous.comp continuous_fst).prodMk
      (lipschitzWith_ofContinuous.continuous.comp continuous_snd) |>.measurable.aemeasurable
  have hB_gp : IsGaussianProcess (fun (r : I) ω' ↦ ![(B ω').1 r, (B ω').2 r]) P' := by
    refine ⟨fun J ↦ ?_⟩
    have hL1 : HasLaw (fun ω' : Ω' ↦ ContinuousMap.evalFinset J ω'.1) (wienerFDD 1 J) P' := by
      refine ⟨((ContinuousMap.measurable_evalFinset J).comp measurable_fst).aemeasurable, ?_⟩
      change P'.map ((ContinuousMap.evalFinset J) ∘ Prod.fst) = wienerFDD 1 J
      rw [← Measure.map_map (ContinuousMap.measurable_evalFinset J) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, map_evalFinset_wienerMeasure]
    have hL2 : HasLaw (fun ω' : Ω' ↦ ContinuousMap.evalFinset J ω'.2) (wienerFDD 1 J) P' := by
      refine ⟨((ContinuousMap.measurable_evalFinset J).comp measurable_snd).aemeasurable, ?_⟩
      change P'.map ((ContinuousMap.evalFinset J) ∘ Prod.snd) = wienerFDD 1 J
      rw [← Measure.map_map (ContinuousMap.measurable_evalFinset J) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, map_evalFinset_wienerMeasure]
    have hpair_gauss : HasGaussianLaw (fun ω' : Ω' ↦
        (ContinuousMap.evalFinset J ω'.1, ContinuousMap.evalFinset J ω'.2)) P' :=
      (hP'_indep.comp (ContinuousMap.measurable_evalFinset J)
        (ContinuousMap.measurable_evalFinset J)).hasGaussianLaw
        hL1.hasGaussianLaw hL2.hasGaussianLaw
    let L : (J → ℝ) × (J → ℝ) →L[ℝ] J → Fin 2 → ℝ :=
      { toFun := fun p r ↦ ![p.1 r, p.2 r]
        map_add' := fun x y ↦ by ext r i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext r i; fin_cases i <;> simp }
    have hmap := hpair_gauss.map_fun L
    have heq : (fun ω' : Ω' ↦
        L (ContinuousMap.evalFinset J ω'.1, ContinuousMap.evalFinset J ω'.2)) =
        fun ω' : Ω' ↦ fun r : J ↦ ![(B ω').1 r, (B ω').2 r] := by
      ext ω' r i
      fin_cases i <;> simp [L, B, ContinuousMap.evalFinset_apply, SkorokhodD01.ofContinuous_apply]
    rwa [heq] at hmap
  have hB_mean : ∀ r : I, vecMean P' (fun ω' ↦ ![(B ω').1 r, (B ω').2 r]) = 0 := by
    intro r
    have h1 : P'[fun ω' : Ω' ↦ ω'.1 r] = 0 := by
      have hhl : HasLaw (fun ω' : Ω' ↦ ω'.1 r)
          (gaussianReal 0 (1 * ⟨r.1, r.2.1⟩)) P' := by
        refine ⟨((continuous_eval_const r).measurable.comp measurable_fst).aemeasurable, ?_⟩
        change P'.map ((fun γ : C(I, ℝ) ↦ γ r) ∘ Prod.fst) = _
        rw [← Measure.map_map (continuous_eval_const r).measurable measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul, map_eval_wienerMeasure]
      rw [hhl.integral_eq, integral_id_gaussianReal]
    have h2 : P'[fun ω' : Ω' ↦ ω'.2 r] = 0 := by
      have hhl : HasLaw (fun ω' : Ω' ↦ ω'.2 r)
          (gaussianReal 0 (1 * ⟨r.1, r.2.1⟩)) P' := by
        refine ⟨((continuous_eval_const r).measurable.comp measurable_snd).aemeasurable, ?_⟩
        change P'.map ((fun γ : C(I, ℝ) ↦ γ r) ∘ Prod.snd) = _
        rw [← Measure.map_map (continuous_eval_const r).measurable measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul, map_eval_wienerMeasure]
      rw [hhl.integral_eq, integral_id_gaussianReal]
    ext i; fin_cases i
    · simpa [vecMean_apply, B] using h1
    · simpa [vecMean_apply, B] using h2
  have hcov_W : ∀ r s : I,
      cov[fun γ : C(I, ℝ) ↦ γ r, fun γ : C(I, ℝ) ↦ γ s; stdWienerMeasure] =
        min (r : ℝ) (s : ℝ) := by
    intro r s
    let J : Finset I := {r, s}
    have hrJ : r ∈ J := by simp [J]
    have hsJ : s ∈ J := by simp [J]
    have hcov := (hasLaw_evalFinset_wienerMeasure 1 J).covariance_fun_comp
      (f := fun v : J → ℝ ↦ v ⟨r, hrJ⟩) (g := fun v : J → ℝ ↦ v ⟨s, hsJ⟩)
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    have hcov' := covariance_eval_wienerFDD 1 J ⟨r, hrJ⟩ ⟨s, hsJ⟩
    have hres : cov[fun γ : C(I, ℝ) ↦ γ r, fun γ : C(I, ℝ) ↦ γ s;
        (wienerMeasure 1 : Measure C(I, ℝ))] = min (r : ℝ) (s : ℝ) := by
      simpa only [Function.comp_def, ContinuousMap.evalFinset_apply, NNReal.coe_one, one_mul]
        using hcov.trans hcov'
    exact hres
  have hcov_B : ∀ (r s : I) (i j : Fin 2),
      cov[fun ω' ↦ (![(B ω').1 r, (B ω').2 r] : Fin 2 → ℝ) i,
        fun ω' ↦ (![(B ω').1 s, (B ω').2 s] : Fin 2 → ℝ) j; P'] =
        if i = j then min (r : ℝ) (s : ℝ) else 0 := by
    intro r s i j
    have hL1 : HasLaw (Prod.fst : Ω' → C(I, ℝ)) stdWienerMeasure P' :=
      ⟨measurable_fst.aemeasurable, by simp [P', Measure.map_fst_prod]⟩
    have hL2 : HasLaw (Prod.snd : Ω' → C(I, ℝ)) stdWienerMeasure P' :=
      ⟨measurable_snd.aemeasurable, by simp [P', Measure.map_snd_prod]⟩
    fin_cases i <;> fin_cases j
    · simpa [B] using (hL1.covariance_fun_comp (continuous_eval_const r).measurable.aemeasurable
        (continuous_eval_const s).measurable.aemeasurable).trans (hcov_W r s)
    · have hind : IndepFun (fun ω' : Ω' ↦ ω'.1 r) (fun ω' : Ω' ↦ ω'.2 s) P' :=
        hP'_indep.comp (continuous_eval_const r).measurable (continuous_eval_const s).measurable
      simpa [B] using hind.covariance_eq_zero
        (hB_gp.hasGaussianLaw_eval r |>.eval 0 |>.memLp_two)
        (hB_gp.hasGaussianLaw_eval s |>.eval 1 |>.memLp_two)
    · have hind : IndepFun (fun ω' : Ω' ↦ ω'.2 r) (fun ω' : Ω' ↦ ω'.1 s) P' :=
        hP'_indep.symm.comp
          (continuous_eval_const r).measurable (continuous_eval_const s).measurable
      simpa [B] using hind.covariance_eq_zero
        (hB_gp.hasGaussianLaw_eval r |>.eval 1 |>.memLp_two)
        (hB_gp.hasGaussianLaw_eval s |>.eval 0 |>.memLp_two)
    · simpa [B] using (hL2.covariance_fun_comp (continuous_eval_const r).measurable.aemeasurable
        (continuous_eval_const s).measurable.aemeasurable).trans (hcov_W r s)
  have hV_eq_one : vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1]) = 1 := by
    ext i j
    rw [vecCov_apply, hcov_B 1 1 i j]
    simp [Matrix.one_apply]
  have hB_isBM : IsBivariateBrownianD01 B P' := by
    rw [isBivariateBrownianD01_def]
    refine ⟨hB_meas, hB_gp, hB_mean, fun r s i j ↦ ?_, ae_of_all _ fun ω' ↦ ?_⟩
    · rw [hcov_B r s i j, hV_eq_one]
      simp [Matrix.one_apply]
    · have hc1 : (⇑(SkorokhodD01.ofContinuous ω'.1) : I → ℝ) = ω'.1 :=
        funext (SkorokhodD01.ofContinuous_apply ω'.1)
      have hc2 : (⇑(SkorokhodD01.ofContinuous ω'.2) : I → ℝ) = ω'.2 :=
        funext (SkorokhodD01.ofContinuous_apply ω'.2)
      exact ⟨by dsimp [B]; rw [hc1]; exact ω'.1.continuous,
        by dsimp [B]; rw [hc2]; exact ω'.2.continuous⟩
  have hB_conv : TendstoInDistribution
      (fun n ω ↦ (cadlagPartialSum u n ω, cadlagPartialSum ξ n ω)) atTop B (fun _ ↦ P) P' := by
    let X : ℕ → Ω → ℝ := fun k ω ↦ u (k + 1) ω
    let Y : ℕ → Ω → ℝ := fun k ω ↦ ξ (k + 1) ω
    have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
      (hu_law (k + 1)).identDistrib (hu_law 1)
    have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦
      (hξ_law (k + 1)).identDistrib (hξ_law 1)
    have hdonsk_X := tendsto_donskerWalk_wienerMeasure hu_indep hX_ident (hu_L2 1) (hu_mean 1)
      (v := 1) (by simpa using hu_var 1)
    have hdonsk_Y := tendsto_donskerWalk_wienerMeasure hξ_indep hY_ident (hξ_L2 1) (hξ_mean 1)
      (v := 1) (by simpa using hξ_var 1)
    have hwalk_indep : ∀ n : ℕ, IndepFun (donskerWalk n X) (donskerWalk n Y) P := by
      intro n
      have hX_shift : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P :=
        huξ_indep.comp (φ := fun f k ↦ f (k + 1)) (ψ := fun f k ↦ f (k + 1))
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
      have hdwX : donskerWalk n X =
          (fun x : ℕ → ℝ ↦ (√(n : ℝ))⁻¹ • brokenLine n x) ∘ (fun ω k ↦ X k ω) :=
        funext fun ω ↦ donskerWalk_def n X ω
      have hdwY : donskerWalk n Y =
          (fun x : ℕ → ℝ ↦ (√(n : ℝ))⁻¹ • brokenLine n x) ∘ (fun ω k ↦ Y k ω) :=
        funext fun ω ↦ donskerWalk_def n Y ω
      rw [hdwX, hdwY]
      exact hX_shift.comp (measurable_donskerWalkPath n) (measurable_donskerWalkPath n)
    have hX_donsk_meas : ∀ n : ℕ, AEMeasurable (donskerWalk n X) P := fun n ↦
      aemeasurable_donskerWalk fun k ↦ (hu_L2 (k + 1)).aestronglyMeasurable.aemeasurable
    have hY_donsk_meas : ∀ n : ℕ, AEMeasurable (donskerWalk n Y) P := fun n ↦
      aemeasurable_donskerWalk fun k ↦ (hξ_L2 (k + 1)).aestronglyMeasurable.aemeasurable
    have hprod_conv : TendstoInDistribution (fun n ω ↦ (donskerWalk n X ω, donskerWalk n Y ω))
        atTop (id : Ω' → Ω') (fun _ ↦ P) P' := by
      refine ⟨fun n ↦ (hX_donsk_meas n).prodMk (hY_donsk_meas n), aemeasurable_id, ?_⟩
      have hpm := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        (hdonsk_X.prodMk_nhds hdonsk_Y)
      have hpm_lim : (wienerMeasure 1).prod (wienerMeasure 1) =
          ⟨P'.map (id : Ω' → Ω'), (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr
            inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (by
          simp [P', ProbabilityMeasure.toMeasure_prod, Measure.map_id])
      rw [hpm_lim] at hpm
      refine hpm.congr' ?_
      refine Eventually.of_forall fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
      have hmap_eq := (indepFun_iff_map_prod_eq_prod_map_map
        (hX_donsk_meas n) (hY_donsk_meas n)).mp (hwalk_indep n)
      change (P.map (donskerWalk n X)).prod (P.map (donskerWalk n Y)) =
        P.map (fun ω ↦ (donskerWalk n X ω, donskerWalk n Y ω))
      exact hmap_eq.symm
    have hcont_pair : TendstoInDistribution
        (fun n ω ↦ (SkorokhodD01.ofContinuous (donskerWalk n X ω),
          SkorokhodD01.ofContinuous (donskerWalk n Y ω)))
        atTop B (fun _ ↦ P) P' :=
      hprod_conv.continuous_comp
        ((lipschitzWith_ofContinuous.continuous.comp continuous_fst).prodMk
          (lipschitzWith_ofContinuous.continuous.comp continuous_snd))
    have hmaxX := tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_maxNormDivSqrt hX_ident (hu_L2 1))
    have hmaxY := tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_maxNormDivSqrt hY_ident (hξ_L2 1))
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hcont_pair
      (fun n ↦ (aemeasurable_cadlagPartialSum fun t _ ↦
        (hu_L2 t).aestronglyMeasurable.aemeasurable).prodMk
        (aemeasurable_cadlagPartialSum fun t _ ↦
          (hξ_L2 t).aestronglyMeasurable.aemeasurable))
      fun ε hε ↦ ?_
    have hlim_sum : Tendsto (fun n ↦ P.real {ω | ε ≤ |maxNormDivSqrt X n ω|} +
        P.real {ω | ε ≤ |maxNormDivSqrt Y n ω|}) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, Real.norm_eq_abs, sub_zero, add_zero] using
        (hmaxX ε hε).add (hmaxY ε hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim_sum
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [mem_ofPred_eq, mem_union, abs_of_nonneg (maxNormDivSqrt_nonneg _ _ _)] at ⊢
    rw [mem_ofPred_eq, Prod.dist_eq] at hω
    rcases le_max_iff.mp hω with h1 | h2
    · exact Or.inl (h1.trans (dist_cadlagPartialSum_ofContinuous_donskerWalk_le u n ω))
    · exact Or.inr (h2.trans (dist_cadlagPartialSum_ofContinuous_donskerWalk_le ξ n ω))
  refine ⟨Ω, inferInstance, P, hP_prob, u, ξ, Ω', inferInstance, P', hP'_prob, B,
    hΩ_nontriv, hΩ'_nontriv, hcoint, hν_erg, hu_indep, hξ_indep, huξ_indep,
    hu_L2 1, hξ_L2 1, ?_, hν_mean, hB_conv, hB_isBM, ?_, ?_⟩
  · rw [hu_var 1]; exact zero_lt_one
  · rw [hV_eq_one]; exact Matrix.PosDef.one
  · rw [hV_eq_one, hu_var 1]; rfl

end BivariateDonskerWitness

end Papers.arxiv_2311_01053

end
