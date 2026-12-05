module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Joachim Arts,
   "Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and
   Learning", arXiv:2308.07507, https://arxiv.org/abs/2308.07507. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07507.BayesianAndExtensions

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

Non-degenerate intended-domain instantiations and compiling counterexamples on genuine
`IsStandingSystem` instances for Drent, Drent, and Arts (`arXiv:2308.07507`).

## Main declarations

- **Non-degenerate intended-domain witnesses**:
  - `Papers.arxiv_2308_07507.canonicalSystem`,
    `Papers.arxiv_2308_07507.isStandingSystem_canonicalSystem` (`ξ = 2`, nonlinear
    $r(s) = s^2$, $f(s) = \sqrt{s}$, strictly increasing convex $c_m$),
  - `Papers.arxiv_2308_07507.canonicalSystem_joint_witness`,
  - `Papers.arxiv_2308_07507.canonicalDemandSystem` (Remark 2 demand revenue with $r(0) < 0$),
  - `Papers.arxiv_2308_07507.canonicalMultiSystem` ($N = 2$ multi-system demand witness).
- **Source discrepancy counterexamples (on genuine `IsStandingSystem` instances)**:
  - `Papers.arxiv_2308_07507.counterexample_r_zero_neg_monotone_t`: `IsStandingSystem`
    instance with `r 0 < 0` refuting `t`-monotonicity (`Lemma \ref{lemmaIncreasing}`) and
    the boundary equation $\partial_t J^*_\lambda(\xi, t) = 0$ (`Lemma \ref{lemmaHJB}`),
  - `Papers.arxiv_2308_07507.counterexample_r_zero_neg_not_concave_x`: `IsStandingSystem`
    instance with `r 0 < 0` and `lam = 1` where `0 < hjbDelta2` (`Proposition \ref{concaveInX}`),
  - `Papers.arxiv_2308_07507.counterexample_r_zero_neg_not_bangbang`: `IsStandingSystem`
    instance with `r 0 < 0` and strictly positive `f s > 0` on `(0, sBar]` where
    `r s / f s < r sBar / f sBar` strictly for every `s ∈ (0, sBar)`, yet the unique stage
    maximizer is strictly interior (`Proposition \ref{bangbangCondition}`),
  - `Papers.arxiv_2308_07507.counterexample_unweighted_submodvalue`: `IsStandingSystem`
    instance with `r 0 = 0` where unweighted `hjbValue` is NOT submodular in `(x, lam)`
    (`Proposition \ref{submodvalue}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2308_07507

section IntendedDomainWitnesses

/-- Non-degenerate canonical system with `r(s) = s^2`, `f(s) = √s`, `ξ = 2`, `sBar = 1`,
`cm(0) = 1`, `cm(1) = 2`, `cm(2) = 5`. -/
noncomputable def canonicalSystem : SystemParams where
  xi := 2
  sBar := 1
  f := fun s ↦ Real.sqrt s
  r := fun s ↦ s ^ 2
  cm := fun x ↦ if x = 0 then 1 else if x = 1 then 2 else 5

/-- Regularity assumptions `IsAssumptionOne` hold on `canonicalSystem`. -/
theorem isAssumptionOne_canonicalSystem : IsAssumptionOne canonicalSystem := by
  refine ⟨by norm_num [canonicalSystem], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.continuous_sqrt.continuousOn
  · exact (continuous_pow 2).continuousOn
  · intro a _ b _ hab
    exact Real.sqrt_le_sqrt hab
  · intro a ha b _ hab
    dsimp only [canonicalSystem]
    nlinarith [ha.1]
  · simp [canonicalSystem]
  · norm_num [canonicalSystem]

/-- Cost monotonicity and convexity `IsCostAssumptions` hold on `canonicalSystem`. -/
theorem isCostAssumptions_canonicalSystem : IsCostAssumptions canonicalSystem := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _; dsimp only [canonicalSystem]; split_ifs <;> norm_num
  · intro x y hxy hy
    dsimp only [canonicalSystem] at hy ⊢
    have hx : x ≤ 2 := hxy.trans hy
    interval_cases x <;> interval_cases y <;> norm_num at *
  · intro x hx
    dsimp only [canonicalSystem] at hx ⊢
    have hx0 : x = 0 := by omega
    subst hx0; norm_num

/-- Combined standing assumptions `IsStandingSystem` hold on `canonicalSystem`. -/
theorem isStandingSystem_canonicalSystem : IsStandingSystem canonicalSystem :=
  ⟨isAssumptionOne_canonicalSystem, isCostAssumptions_canonicalSystem⟩

/-- Joint intended-domain inhabitation of main single-unit theorems (`Model`,
`StructuralProperties`, and `BangBangAndMaintenance`) on `canonicalSystem`. -/
theorem canonicalSystem_joint_witness (lam T : ℝ) (hlam : 0 < lam) (hT : 0 ≤ T)
    (x₀ : Fin (canonicalSystem.xi + 1)) :
    hjbValue canonicalSystem isAssumptionOne_canonicalSystem lam x₀.val T =
      sSup {v : ℝ | ∃ pol : FeedbackPolicy canonicalSystem.xi,
        IsAdmissibleFeedback canonicalSystem pol ∧
        feedbackProfit canonicalSystem lam pol x₀ T = v} ∧
    Antitone (fun x ↦ optRateMin canonicalSystem isAssumptionOne_canonicalSystem lam x T) ∧
    AntitoneOn (fun t ↦ optRateMin canonicalSystem isAssumptionOne_canonicalSystem lam x₀.val t)
      (Ici 0) ∧
    AntitoneOn (fun l ↦ optRateMin canonicalSystem isAssumptionOne_canonicalSystem l x₀.val T)
      (Ici 0) ∧
    IsBangBangPolicy canonicalSystem
      (bangbangFeedbackPolicy canonicalSystem isAssumptionOne_canonicalSystem lam) ∧
    feedbackProfit canonicalSystem lam
        (bangbangFeedbackPolicy canonicalSystem isAssumptionOne_canonicalSystem lam) x₀ T =
      hjbValue canonicalSystem isAssumptionOne_canonicalSystem lam x₀.val T ∧
    switchCurve canonicalSystem isAssumptionOne_canonicalSystem lam T =
      switchCurve canonicalSystem isAssumptionOne_canonicalSystem lam 0 ∧
    IsSubmodular2On (fun (x : ℕ) (l : ℝ) ↦
      l * hjbValue canonicalSystem isAssumptionOne_canonicalSystem l x T) Set.univ (Ici 0) ∧
    ConcaveOn ℝ (Ici 0)
      (fun t : ℝ ↦ hjbValue canonicalSystem isAssumptionOne_canonicalSystem lam x₀.val t) ∧
    ∃! tStar : ℝ, 0 < tStar ∧ ∀ t ∈ Ioi (0 : ℝ), t ≠ tStar →
      seqMaintRate canonicalSystem.xi lam 1 5 tStar <
        seqMaintRate canonicalSystem.xi lam 1 5 t := by
  have hA := isAssumptionOne_canonicalSystem
  have hC := isCostAssumptions_canonicalSystem
  have hr0 : canonicalSystem.r 0 = 0 := by norm_num [canonicalSystem]
  have hf_pos : 0 < canonicalSystem.f canonicalSystem.sBar := by
    norm_num [canonicalSystem]
  have hratio : ∀ s ∈ Ioo 0 canonicalSystem.sBar,
      canonicalSystem.r s * canonicalSystem.f canonicalSystem.sBar ≤
        canonicalSystem.r canonicalSystem.sBar * canonicalSystem.f s := by
    intro s hs
    dsimp only [canonicalSystem] at hs ⊢
    have hs_pos : 0 < s := hs.1
    have hs_lt : s < 1 := hs.2
    have hsqrt_le : s ^ 2 ≤ Real.sqrt s := by
      have hs_le : s ^ 2 ≤ s := by nlinarith [hs_pos, hs_lt]
      have h2 : s ≤ Real.sqrt s := by
        calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
          _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs_le
      exact hs_le.trans h2
    simpa using hsqrt_le
  refine ⟨hjbValue_eq_sSup_feedbackProfit hA hr0 hlam.le x₀ hT,
    optRateMin_antitone_x hA hC hr0 hlam.le hT,
    optRateMin_antitoneOn_t hA hC hr0 hlam.le x₀.val,
    optRateMin_antitoneOn_lam hA hC hr0 x₀.val hT,
    isBangBangPolicy_bangbangFeedbackPolicy canonicalSystem hA lam,
    feedbackProfit_bangbangFeedbackPolicy hA hr0 hf_pos hratio hlam.le x₀ hT,
    switchCurve_eq_zero hA hC hr0 hlam.le hT,
    scaledHjbValue_submodular hA hC hr0 hT,
    hjbValue_concaveOn_t hA hC hr0 hlam.le x₀.val,
    existsUnique_min_seqMaintRate (by norm_num [canonicalSystem]) hlam
      (by norm_num) (by norm_num [canonicalSystem])⟩

/-- Demand-penalty system with `r 0 = -1 < 0` satisfying `IsStandingSystem`. -/
def canonicalDemandSystem : SystemParams where
  xi := 2
  sBar := 2
  f := fun s ↦ s
  r := demandRevenue 1 1 1
  cm := fun x ↦ if x ≤ 1 then 1 else 5

/-- Regularity assumptions `IsAssumptionOne` hold on `canonicalDemandSystem`. -/
theorem isAssumptionOne_canonicalDemandSystem : IsAssumptionOne canonicalDemandSystem := by
  refine ⟨by norm_num [canonicalDemandSystem], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.continuousOn
  · exact (continuous_demandRevenue 1 1 1).continuousOn
  · exact monotone_id.monotoneOn _
  · exact (monotone_demandRevenue zero_le_one zero_le_one 1).monotoneOn _
  · simp [canonicalDemandSystem]
  · simp [canonicalDemandSystem, demandRevenue_zero zero_le_one]

/-- Cost assumptions `IsCostAssumptions` hold on `canonicalDemandSystem`. -/
theorem isCostAssumptions_canonicalDemandSystem : IsCostAssumptions canonicalDemandSystem := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _; dsimp only [canonicalDemandSystem]; split_ifs <;> norm_num
  · intro x y hxy hy
    dsimp only [canonicalDemandSystem] at hy ⊢
    have hx : x ≤ 2 := hxy.trans hy
    interval_cases x <;> interval_cases y <;> norm_num at *
  · intro x hx
    dsimp only [canonicalDemandSystem] at hx ⊢
    have hx0 : x = 0 := by omega
    subst hx0; norm_num

/-- Combined standing assumptions `IsStandingSystem` hold on `canonicalDemandSystem`. -/
theorem isStandingSystem_canonicalDemandSystem : IsStandingSystem canonicalDemandSystem :=
  ⟨isAssumptionOne_canonicalDemandSystem, isCostAssumptions_canonicalDemandSystem⟩

/-- Non-degenerate 2-system demand parameter instance with `N = 2` and `xi = 3`. -/
def canonicalMultiSystem : MultiSystemParams where
  N := 2
  xi := 3
  sBar := 1
  f := fun _ s ↦ s ^ 2
  r := multiDemandRevenue 2 0 1 1.5
  cm := fun x ↦ if x = 3 then 5 else 1

/-- Multi-system regularity assumptions `IsMultiSystemAssumptions` hold on
`canonicalMultiSystem`. -/
theorem isMultiSystemAssumptions_canonicalMultiSystem :
    IsMultiSystemAssumptions canonicalMultiSystem :=
  ⟨by norm_num [canonicalMultiSystem],
   fun _ ↦ (continuous_pow 2).continuousOn,
   fun _ a ha b _ hab ↦ by dsimp only [canonicalMultiSystem]; nlinarith [ha.1],
   fun _ ↦ by dsimp only [canonicalMultiSystem]; norm_num,
   (continuous_multiDemandRevenue 2 0 1 1.5).continuousOn⟩

/-- Joint intended-domain witness for Bayesian conjugacy, CE bang-bang regime invariance,
multi-system HJB ODE, and finite-difference Euler convergence. -/
theorem canonicalBayesianAndMulti_joint_witness {α₀ β₀ S lamTrue T : ℝ}
    (hα : 0 < α₀) (hβ : 0 < β₀) (hS : 0 < S) (hlam : 0 ≤ lamTrue) (hT : 0 ≤ T)
    (y : ℕ) (x₀ : Fin (canonicalSystem.xi + 1))
    (lamVec : Fin canonicalMultiSystem.N → ℝ)
    (xm : Fin canonicalMultiSystem.N → Fin (canonicalMultiSystem.xi + 1)) :
    bayesPosteriorMeasure α₀ β₀ S y = ProbabilityTheory.gammaMeasure (α₀ + y) (β₀ + S) ∧
    IsBangBangPolicy canonicalSystem
      (ceBangBangPhasePolicy canonicalSystem isAssumptionOne_canonicalSystem α₀ β₀ S y) ∧
    HasDerivAt (fun u ↦ multiHjbValue canonicalMultiSystem
        isMultiSystemAssumptions_canonicalMultiSystem lamVec xm u)
      (multiHjbHam canonicalMultiSystem xm lamVec
        (fun i ↦ multiHjbValue canonicalMultiSystem
            isMultiSystemAssumptions_canonicalMultiSystem lamVec xm T -
          multiHjbValue canonicalMultiSystem
            isMultiSystemAssumptions_canonicalMultiSystem lamVec (stepState xm i) T)) T ∧
    (let K : ℝ := (lipschitzWith_hjbField canonicalSystem isAssumptionOne_canonicalSystem
        lamTrue).choose
      ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ {dt : ℝ}, 0 ≤ dt → ∀ {m : ℕ}, (m : ℝ) * dt ≤ T →
        ‖eulerHjbVec canonicalSystem lamTrue dt m -
            hjbVec canonicalSystem isAssumptionOne_canonicalSystem lamTrue (m * dt)‖ ≤
          (K * M_V * gronwallEnvelope K (m * dt)) * dt) ∧
    (0 ≤ lamTrue → IsBangBangPolicy canonicalSystem
      (bangbangFeedbackPolicy canonicalSystem isAssumptionOne_canonicalSystem lamTrue) ∧
      feedbackProfit canonicalSystem lamTrue
          (bangbangFeedbackPolicy canonicalSystem isAssumptionOne_canonicalSystem lamTrue) x₀ T =
        hjbValue canonicalSystem isAssumptionOne_canonicalSystem lamTrue x₀.val T) := by
  have hA := isAssumptionOne_canonicalSystem
  have hr0 : canonicalSystem.r 0 = 0 := by norm_num [canonicalSystem]
  have hf_pos : 0 < canonicalSystem.f canonicalSystem.sBar := by norm_num [canonicalSystem]
  have hratio : ∀ s ∈ Ioo 0 canonicalSystem.sBar,
      canonicalSystem.r s * canonicalSystem.f canonicalSystem.sBar ≤
        canonicalSystem.r canonicalSystem.sBar * canonicalSystem.f s := by
    intro s hs
    dsimp only [canonicalSystem] at hs ⊢
    have hsqrt_le : s ^ 2 ≤ Real.sqrt s := by
      have hs_le : s ^ 2 ≤ s := by nlinarith [hs.1, hs.2]
      have h2 : s ≤ Real.sqrt s := by
        calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.1.le).symm
          _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs_le
      exact hs_le.trans h2
    simpa using hsqrt_le
  have hce := bangbang_regime_independent_of_lam hA hr0 hf_pos hratio hlam hα hβ hS.le hT y x₀
  refine ⟨bayesPosteriorMeasure_eq_gammaMeasure hα hβ hS.le (Or.inl hS),
    hce.2.1,
    hasDerivAt_multiHjbValue canonicalMultiSystem isMultiSystemAssumptions_canonicalMultiSystem
      lamVec xm T,
    dist_eulerHjbVec_sub_hjbVec_gronwall hA lamTrue hT,
    fun _ ↦ ⟨hce.1, hce.2.2.1⟩⟩

end IntendedDomainWitnesses

section ErrataCounterexamples

/-- Genuine `IsStandingSystem` with `r(s) = s - 2` (`r(0) = -2 < 0`, `r(1) = -1 < 0`),
`f(s) = s`, `sBar = 1`, `xi = 1`, `cm(0) = 0`, `cm(1) = 1`. -/
def errataNegRevSystem : SystemParams where
  xi := 1
  sBar := 1
  f := fun s ↦ s
  r := fun s ↦ s - 2
  cm := fun x ↦ if x = 0 then 0 else 1

/-- Standing assumptions `IsStandingSystem` hold on `errataNegRevSystem`. -/
theorem isStandingSystem_errataNegRevSystem : IsStandingSystem errataNegRevSystem := by
  refine ⟨⟨by norm_num [errataNegRevSystem], continuous_id.continuousOn,
      (continuous_id.sub continuous_const).continuousOn, monotone_id.monotoneOn _,
      fun _ _ _ _ hab ↦ by dsimp only [errataNegRevSystem]; linarith,
      rfl, by norm_num [errataNegRevSystem]⟩,
    ⟨fun x _ ↦ by dsimp only [errataNegRevSystem]; split_ifs <;> norm_num,
     fun x y hxy hy ↦ by
       dsimp only [errataNegRevSystem] at hy ⊢
       have hx : x ≤ 1 := hxy.trans hy
       interval_cases x <;> interval_cases y <;> norm_num,
     fun x hx ↦ by dsimp only [errataNegRevSystem] at hx; omega⟩⟩

/-- Disproof of the unguarded HJB boundary equation and `t`-monotonicity under `r(0) < 0`:
on `errataNegRevSystem`, any admissible policy at `x₀ = 1 = xi` earns `-t - 1` (since
`r 0 = -2 < 0`) rather than `hjbValue ... 0 1 t = -1`, and `hjbValue ... 0 0 t = -t` strictly
decreases in `t`. -/
theorem counterexample_r_zero_neg_monotone_t :
    IsStandingSystem errataNegRevSystem ∧
      errataNegRevSystem.r 0 < 0 ∧
      feedbackProfit errataNegRevSystem 0
        (optFeedbackMax errataNegRevSystem isStandingSystem_errataNegRevSystem.1 0)
        ⟨1, by norm_num [errataNegRevSystem]⟩ 1 <
        hjbValue errataNegRevSystem isStandingSystem_errataNegRevSystem.1 0 1 1 ∧
      hjbValue errataNegRevSystem isStandingSystem_errataNegRevSystem.1 0 0 1 <
        hjbValue errataNegRevSystem isStandingSystem_errataNegRevSystem.1 0 0 0 := by
  have hS := isStandingSystem_errataNegRevSystem
  have hA := hS.1
  have hprofit_top :
      feedbackProfit errataNegRevSystem 0
        (optFeedbackMax errataNegRevSystem hA 0) ⟨1, by norm_num [errataNegRevSystem]⟩ 1 = -3 := by
    let pol := optFeedbackMax errataNegRevSystem hA 0
    have hpol : IsAdmissibleFeedback errataNegRevSystem pol :=
      isAdmissibleFeedback_optFeedbackMax errataNegRevSystem hA 0
    let xTop : Fin (errataNegRevSystem.xi + 1) := ⟨1, by norm_num [errataNegRevSystem]⟩
    have hconst_dist : ∀ s ∈ Icc (0 : ℝ) 1,
        feedbackDist errataNegRevSystem 0 pol xTop 1 s =
          pointMassVec errataNegRevSystem.xi xTop := by
      intro s hs
      have hgen_zero : feedbackGenerator errataNegRevSystem 0 pol 1 = 0 := by
        ext u i j
        simp only [feedbackGenerator_def, zero_mul, neg_zero, Pi.zero_apply, Matrix.zero_apply]
        split_ifs <;> rfl
      have hgen_li : Matrix.IsLocallyIntegrableGenerator
          (feedbackGenerator errataNegRevSystem 0 pol 1) := by
        rw [hgen_zero]
        exact Matrix.isLocallyIntegrableGenerator_const Matrix.isMarkovGenerator_zero
      have hderiv_c : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          HasDerivAt (fun _ : ℝ ↦ pointMassVec errataNegRevSystem.xi xTop)
            (WithLp.toLp 2 (fun i ↦ ∑ j, pointMassVec errataNegRevSystem.xi xTop j *
              feedbackGenerator errataNegRevSystem 0 pol 1 t j i)) t :=
        Eventually.of_forall fun t ↦ by
          refine (hasDerivAt_const t (pointMassVec errataNegRevSystem.xi xTop)).congr_deriv ?_
          ext i
          simp [hgen_zero]
      have heq := Matrix.eqOn_markovFlow_of_ac
        hgen_li zero_le_one
        ((LipschitzWith.const (pointMassVec errataNegRevSystem.xi
          xTop)).lipschitzOnWith.absolutelyContinuousOnInterval)
        rfl hderiv_c hs
      exact heq.symm
    have hint_eq :
        ∫ s in (0 : ℝ)..1, ∑ y : Fin (errataNegRevSystem.xi + 1),
          feedbackDist errataNegRevSystem 0 pol xTop 1 s y *
            errataNegRevSystem.r (pol y (1 - s)) = -2 := by
      have hfun : EqOn (fun s : ℝ ↦ ∑ y : Fin (errataNegRevSystem.xi + 1),
            feedbackDist errataNegRevSystem 0 pol xTop 1 s y *
              errataNegRevSystem.r (pol y (1 - s))) (fun _ ↦ (-2 : ℝ)) (uIcc 0 1) := by
        intro s hs
        dsimp only
        rw [uIcc_of_le zero_le_one] at hs
        rw [hconst_dist s hs]
        simp only [pointMassVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hzero : pol xTop (1 - s) = 0 := hpol.2.2 (1 - s)
        rw [hzero]
        norm_num [errataNegRevSystem]
      rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, one_mul]
    have hcost_eq :
        ∑ y : Fin (errataNegRevSystem.xi + 1),
          feedbackDist errataNegRevSystem 0 pol xTop 1 1 y * errataNegRevSystem.cm y.val = 1 := by
      rw [hconst_dist 1 ⟨zero_le_one, le_rfl⟩]
      simp only [pointMassVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, xTop]
      norm_num [errataNegRevSystem]
    rw [feedbackProfit_def, hint_eq, hcost_eq]
    norm_num
  have hval_top : hjbValue errataNegRevSystem hA 0 1 1 = -1 := by
    rw [hjbValue_top errataNegRevSystem hA 0 (by norm_num [errataNegRevSystem])]
    norm_num [errataNegRevSystem]
  refine ⟨hS, by norm_num [errataNegRevSystem], by rw [hprofit_top, hval_top]; norm_num, ?_⟩
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u ↦ hjbValue errataNegRevSystem hA 0 0 u) (-1) t := fun t ↦ by
    have h := hasDerivAt_hjbValue errataNegRevSystem hA 0 0 t
    rw [ite_eq_left (by norm_num [errataNegRevSystem])] at h
    refine h.congr_deriv ?_
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs, _, heq⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
        hA.continuousOn_f 0 (hjbDelta errataNegRevSystem hA 0 0 t)
      rw [heq]
      simp only [hjbStage_def, errataNegRevSystem, zero_mul, sub_zero]
      have hs2 : s ≤ 1 := hs.2
      linarith
    · have hs1 := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f 0
        (hjbDelta errataNegRevSystem hA 0 0 t) (s := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
      exact le_trans (by norm_num [hjbStage_def, errataNegRevSystem]) hs1
  have hline : ∀ t : ℝ, hjbValue errataNegRevSystem hA 0 0 t = -t := by
    intro t
    have hdiff : ∀ u : ℝ,
        HasDerivAt (fun s ↦ hjbValue errataNegRevSystem hA 0 0 s + s) 0 u := fun u ↦ by
      have ha := (hderiv u).add (hasDerivAt_id' u)
      refine ha.congr_deriv ?_
      ring
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hdiff u).differentiableAt)
      fun u ↦ (hdiff u).deriv
    have h0 := hconst t 0
    rw [hjbValue_zero errataNegRevSystem hA 0 (by norm_num [errataNegRevSystem])] at h0
    have hcm0 : errataNegRevSystem.cm 0 = 0 := by norm_num [errataNegRevSystem]
    rw [hcm0, neg_zero] at h0
    linarith
  rw [hline 1, hline 0]
  norm_num

/-- Genuine `IsStandingSystem` with `xi = 2`, `sBar = 1`, `f(s) = s`, `r(s) = s - 2`,
and strictly positive increasing convex maintenance costs `cm(x) = x + 1`. -/
def errataConcaveSystem : SystemParams where
  xi := 2
  sBar := 1
  f := fun s ↦ s
  r := fun s ↦ s - 2
  cm := fun x ↦ (x : ℝ) + 1

/-- Standing assumptions `IsStandingSystem` hold on `errataConcaveSystem`. -/
theorem isStandingSystem_errataConcaveSystem : IsStandingSystem errataConcaveSystem := by
  refine ⟨⟨by norm_num [errataConcaveSystem], continuous_id.continuousOn,
      (continuous_id.sub continuous_const).continuousOn, monotone_id.monotoneOn _,
      fun _ _ _ _ hab ↦ by dsimp only [errataConcaveSystem]; linarith,
      rfl, by norm_num [errataConcaveSystem]⟩,
    ⟨fun x _ ↦ by dsimp only [errataConcaveSystem]; positivity,
     fun x y hxy _ ↦ by dsimp only [errataConcaveSystem]; exact_mod_cast Nat.add_le_add_right hxy 1,
     fun x _ ↦ by
       dsimp only [errataConcaveSystem]
       push_cast
       linarith⟩⟩

/-- Disproof of discrete concavity in `x` under `r(0) < 0`: on `errataConcaveSystem` (`xi = 2`,
`r(s) = s - 2`, `f(s) = s`, `cm(x) = x + 1`, `lam = 1`), the exact HJB solution satisfies
`0 < hjbDelta2 errataConcaveSystem hA 1 0 1` (`hjbDelta2 ... 1 0 t = 2 * t * exp (-t) > 0` for
`t > 0`). -/
theorem counterexample_r_zero_neg_not_concave_x :
    IsStandingSystem errataConcaveSystem ∧
      errataConcaveSystem.r 0 < 0 ∧
      0 < hjbDelta2 errataConcaveSystem isStandingSystem_errataConcaveSystem.1 1 0 1 := by
  have hS := isStandingSystem_errataConcaveSystem
  have hA := hS.1
  let V : ℝ → Fin (errataConcaveSystem.xi + 1) → ℝ := hjbVec errataConcaveSystem hA 1
  let W : ℝ → Fin (errataConcaveSystem.xi + 1) → ℝ := fun t y ↦
    if y.val = 0 then (4 + 2 * t) * Real.exp (-t) - 5
    else if y.val = 1 then 2 * Real.exp (-t) - 4
    else -3
  have hW0 : V 0 = W 0 := by
    ext y
    change hjbVec errataConcaveSystem hA 1 0 y = W 0 y
    rw [hjbVec_zero]
    dsimp only [errataConcaveSystem, W]
    fin_cases y <;> norm_num
  have hV_deriv : ∀ t, HasDerivAt V (hjbField errataConcaveSystem 1 (V t)) t := fun t ↦
    ODE.hasDerivAt_globalSolution (hjbField errataConcaveSystem 1)
      (lipschitzWith_hjbField errataConcaveSystem hA 1).choose_spec
      (fun y ↦ -errataConcaveSystem.cm y.val) t
  have hW_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (hjbField errataConcaveSystem 1 (W t)) t := by
    intro t ht
    refine hasDerivAt_pi.mpr fun y ↦ ?_
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      refine ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv ?_
      ring
    have hstage_max : ∀ {d : ℝ}, d ≤ 1 →
        hjbHam errataConcaveSystem.r errataConcaveSystem.f errataConcaveSystem.sBar 1 d =
          -(1 + d) := by
      intro d hd
      refine le_antisymm ?_ ?_
      · obtain ⟨s, hs, _, heq⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
          hA.continuousOn_f 1 d
        rw [heq]
        simp only [hjbStage_def, errataConcaveSystem, one_mul]
        have hs1 : s ≤ 1 := hs.2
        have hmul : s * (1 - d) ≤ 1 * (1 - d) := mul_le_mul_of_nonneg_right hs1 (by linarith)
        linarith
      · have hs1 := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f 1 d
          (s := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
        rw [hjbStage_def] at hs1
        have hr1 : errataConcaveSystem.r 1 = -1 := by norm_num [errataConcaveSystem]
        have hf1 : errataConcaveSystem.f 1 = 1 := by norm_num [errataConcaveSystem]
        rw [hr1, hf1, one_mul] at hs1
        linarith
    have hfin : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by
      have hlt : y.val < 3 := by simpa [errataConcaveSystem] using y.isLt
      omega
    rcases hfin with hy0 | hy1 | hy2
    · have hfun : (fun u ↦ W u y) = fun u ↦ (4 + 2 * u) * Real.exp (-u) - 5 := by
        ext u; dsimp only [W]; simp [hy0]
      rw [hfun]
      have hd : HasDerivAt (fun u ↦ (4 + 2 * u) * Real.exp (-u) - 5)
          (-(2 + 2 * t) * Real.exp (-t)) t := by
        have hl : HasDerivAt (fun u : ℝ ↦ 4 + 2 * u) 2 t := by
          simpa using ((hasDerivAt_id' t).const_mul 2).const_add 4
        refine ((hl.mul hexp).sub_const 5).congr_deriv ?_
        ring
      refine hd.congr_deriv ?_
      have hlt : y.val < errataConcaveSystem.xi := by dsimp only [errataConcaveSystem]; omega
      rw [hjbField_def, dite_eq_left hlt]
      have hW_y : W t y = (4 + 2 * t) * Real.exp (-t) - 5 := by dsimp only [W]; simp [hy0]
      have hW_s : W t ⟨y.val + 1, by omega⟩ = 2 * Real.exp (-t) - 4 := by
        dsimp only [W]; simp [hy0]
      have hdiff_eq : W t y - W t ⟨y.val + 1, by omega⟩ = (2 + 2 * t) * Real.exp (-t) - 1 := by
        rw [hW_y, hW_s]; ring
      rw [hdiff_eq]
      have hle1 : (2 + 2 * t) * Real.exp (-t) - 1 ≤ 1 := by
        have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
        have hadd := Real.add_one_le_exp t
        have hmul := mul_le_mul_of_nonneg_right hadd hexp_pos.le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith
      rw [hstage_max hle1]
      ring
    · have hfun : (fun u ↦ W u y) = fun u ↦ 2 * Real.exp (-u) - 4 := by
        ext u; dsimp only [W]; simp [hy1]
      rw [hfun]
      have hd : HasDerivAt (fun u ↦ 2 * Real.exp (-u) - 4) (-2 * Real.exp (-t)) t := by
        refine ((hexp.const_mul 2).sub_const 4).congr_deriv ?_
        ring
      refine hd.congr_deriv ?_
      have hlt : y.val < errataConcaveSystem.xi := by dsimp only [errataConcaveSystem]; omega
      rw [hjbField_def, dite_eq_left hlt]
      have hW_y : W t y = 2 * Real.exp (-t) - 4 := by dsimp only [W]; simp [hy1]
      have hW_s : W t ⟨y.val + 1, by omega⟩ = -3 := by dsimp only [W]; simp [hy1]
      have hdiff_eq : W t y - W t ⟨y.val + 1, by omega⟩ = 2 * Real.exp (-t) - 1 := by
        rw [hW_y, hW_s]; ring
      rw [hdiff_eq]
      have hle1 : 2 * Real.exp (-t) - 1 ≤ 1 := by
        have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
        linarith
      rw [hstage_max hle1]
      ring
    · have hfun : (fun u ↦ W u y) = fun _ ↦ -3 := by
        ext u; dsimp only [W]; simp [hy2]
      have hnlt : ¬ y.val < errataConcaveSystem.xi := by dsimp only [errataConcaveSystem]; omega
      rw [hfun, hjbField_def, dite_eq_right hnlt]
      exact hasDerivAt_const t (-3)
  obtain ⟨K, hK⟩ := lipschitzWith_hjbField errataConcaveSystem hA 1
  let C : ℝ := 1 + 3 * (K : ℝ) ^ 2
  let φ : ℝ → ℝ := fun t ↦
    Real.exp (-C * t) * ∑ y : Fin (errataConcaveSystem.xi + 1), (V t y - W t y) ^ 2
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
        (Real.exp (-C * t) *
          (-C * ∑ y : Fin (errataConcaveSystem.xi + 1), (V t y - W t y) ^ 2 +
            ∑ y : Fin (errataConcaveSystem.xi + 1), 2 * (V t y - W t y) *
              (hjbField errataConcaveSystem 1 (V t) y -
                hjbField errataConcaveSystem 1 (W t) y))) t := by
      intro t ht
      have hV_y : ∀ y, HasDerivAt (fun u ↦ V u y) (hjbField errataConcaveSystem 1 (V t) y) t :=
        fun y ↦ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (errataConcaveSystem.xi + 1) ↦ ℝ) y).hasFDerivAt.comp_hasDerivAt t
          (hV_deriv t)
      have hW_y : ∀ y, HasDerivAt (fun u ↦ W u y) (hjbField errataConcaveSystem 1 (W t) y) t :=
        fun y ↦ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (errataConcaveSystem.xi + 1) ↦ ℝ) y).hasFDerivAt.comp_hasDerivAt t
          (hW_deriv t ht)
      have hsum : HasDerivAt (fun u ↦ ∑ y, (V u y - W u y) ^ 2)
          (∑ y, 2 * (V t y - W t y) *
            (hjbField errataConcaveSystem 1 (V t) y -
              hjbField errataConcaveSystem 1 (W t) y)) t := by
        refine HasDerivAt.fun_sum fun y _ ↦ ?_
        have hd := ((hV_y y).sub (hW_y y)).pow 2
        refine hd.congr_deriv ?_
        dsimp only [Pi.sub_apply]
        norm_num
      have hexp : HasDerivAt (fun u ↦ Real.exp (-C * u)) (-C * Real.exp (-C * t)) t := by
        refine ((Real.hasDerivAt_exp (-C * t)).comp t
          ((hasDerivAt_id' t).const_mul (-C))).congr_deriv ?_
        ring
      refine (hexp.mul hsum).congr_deriv ?_
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hφ_deriv t ht_mem).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    let S : ℝ := ∑ y : Fin (errataConcaveSystem.xi + 1), (V t y - W t y) ^ 2
    have hdist_sq : dist (V t) (W t) ^ 2 ≤ S := by
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hdist_le : dist (V t) (W t) ≤ Real.sqrt S := by
        rw [dist_pi_le_iff (Real.sqrt_nonneg S)]
        intro y
        rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun z ↦ (V t z - W t z) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ y))
      calc dist (V t) (W t) ^ 2 ≤ (Real.sqrt S) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hdist_le 2
        _ = S := Real.sq_sqrt hS_nn
    have hterm_le : ∀ y : Fin (errataConcaveSystem.xi + 1),
        2 * (V t y - W t y) *
            (hjbField errataConcaveSystem 1 (V t) y - hjbField errataConcaveSystem 1 (W t) y) ≤
          (V t y - W t y) ^ 2 + (K : ℝ) ^ 2 * S := fun y ↦ by
      have hlip_y : (hjbField errataConcaveSystem 1 (V t) y -
            hjbField errataConcaveSystem 1 (W t) y) ^ 2 ≤
          (K : ℝ) ^ 2 * S := by
        have hpi := dist_le_pi_dist (hjbField errataConcaveSystem 1 (V t))
          (hjbField errataConcaveSystem 1 (W t)) y
        have hlip := hK.dist_le_mul (V t) (W t)
        have hsq1 : (hjbField errataConcaveSystem 1 (V t) y -
              hjbField errataConcaveSystem 1 (W t) y) ^ 2 ≤
            ((K : ℝ) * dist (V t) (W t)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Real.dist_eq _ _ ▸ hpi).trans hlip) 2
        calc (hjbField errataConcaveSystem 1 (V t) y -
              hjbField errataConcaveSystem 1 (W t) y) ^ 2
          _ ≤ (K : ℝ) ^ 2 * dist (V t) (W t) ^ 2 := by
              linarith [mul_pow (K : ℝ) (dist (V t) (W t)) 2]
          _ ≤ (K : ℝ) ^ 2 * S := mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg _)
      nlinarith [sq_nonneg ((V t y - W t y) -
        (hjbField errataConcaveSystem 1 (V t) y - hjbField errataConcaveSystem 1 (W t) y))]
    have hsum_le : ∑ y : Fin (errataConcaveSystem.xi + 1),
        2 * (V t y - W t y) *
          (hjbField errataConcaveSystem 1 (V t) y - hjbField errataConcaveSystem 1 (W t) y) ≤
        (1 + 3 * (K : ℝ) ^ 2) * S := by
      calc ∑ y : Fin (errataConcaveSystem.xi + 1),
            2 * (V t y - W t y) *
              (hjbField errataConcaveSystem 1 (V t) y - hjbField errataConcaveSystem 1 (W t) y)
        _ ≤ ∑ y : Fin (errataConcaveSystem.xi + 1), ((V t y - W t y) ^ 2 + (K : ℝ) ^ 2 * S) :=
            Finset.sum_le_sum fun y _ ↦ hterm_le y
        _ = S + 3 * ((K : ℝ) ^ 2 * S) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
            simp only [nsmul_eq_mul, S, errataConcaveSystem]
            norm_num
        _ = (1 + 3 * (K : ℝ) ^ 2) * S := by ring
    change -C * S + _ ≤ 0
    dsimp only [C]
    linarith
  have hφ_le : φ 1 ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ, hW0]
  have hφ_nn : 0 ≤ φ 1 :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hφ1 : φ 1 = 0 := le_antisymm (hφ0 ▸ hφ_le) hφ_nn
  have hsum1 : ∑ y : Fin (errataConcaveSystem.xi + 1), (V 1 y - W 1 y) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hφ1 with hexp0 | hsum0
    · exact absurd hexp0 (Real.exp_ne_zero _)
    · exact hsum0
  have hVW : ∀ y : Fin (errataConcaveSystem.xi + 1), V 1 y = W 1 y := fun y ↦ by
    have hle : (V 1 y - W 1 y) ^ 2 ≤ 0 := by
      rw [← hsum1]
      exact Finset.single_le_sum (f := fun z ↦ (V 1 z - W 1 z) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ y)
    have heq0 : (V 1 y - W 1 y) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp heq0)
  have hval0 : hjbValue errataConcaveSystem hA 1 0 1 = 6 * Real.exp (-1) - 5 := by
    have h := hVW ⟨0, by norm_num [errataConcaveSystem]⟩
    dsimp only [V, W] at h
    norm_num at h
    rw [hjbValue_def, show (⟨min 0 errataConcaveSystem.xi,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (errataConcaveSystem.xi + 1)) =
      ⟨0, by norm_num [errataConcaveSystem]⟩ from Fin.ext (by norm_num [errataConcaveSystem])]
    exact h
  have hval1 : hjbValue errataConcaveSystem hA 1 1 1 = 2 * Real.exp (-1) - 4 := by
    have h := hVW ⟨1, by norm_num [errataConcaveSystem]⟩
    dsimp only [V, W] at h
    norm_num at h
    rw [hjbValue_def, show (⟨min 1 errataConcaveSystem.xi,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (errataConcaveSystem.xi + 1)) =
      ⟨1, by norm_num [errataConcaveSystem]⟩ from Fin.ext (by norm_num [errataConcaveSystem])]
    exact h
  have hval2 : hjbValue errataConcaveSystem hA 1 2 1 = -3 := by
    have h := hVW ⟨2, by norm_num [errataConcaveSystem]⟩
    dsimp only [V, W] at h
    norm_num at h
    rw [hjbValue_def, show (⟨min 2 errataConcaveSystem.xi,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (errataConcaveSystem.xi + 1)) =
      ⟨2, by norm_num [errataConcaveSystem]⟩ from Fin.ext (by norm_num [errataConcaveSystem])]
    exact h
  refine ⟨hS, by norm_num [errataConcaveSystem], ?_⟩
  rw [hjbDelta2_def, hjbDelta_def, hjbDelta_def, hval0, hval1, hval2]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  linarith

/-- Genuine `IsStandingSystem` with `r(0) = -1 < 0`, `r(s) = s - 1`, `f(s) = s ^ 2` (`f(s) > 0`
for all `s ∈ (0, 1]`), `sBar = 1`, `xi = 1`, `cm(0) = 0`, `cm(1) = 1`.
For all `s ∈ (0, 1)`, `r(s) / f(s) = (s - 1) / s ^ 2 < 0 = r(1) / f(1)`, yet at `lam = 1, t = 0`
(`Δ(0, 0) = 1`) the unique stage maximizer is the interior rate `1 / 2`. -/
def errataBangBangNegR0System : SystemParams where
  xi := 1
  sBar := 1
  f := fun s ↦ s ^ 2
  r := fun s ↦ s - 1
  cm := fun x ↦ if x = 0 then 0 else 1

/-- Standing assumptions `IsStandingSystem` hold on `errataBangBangNegR0System`. -/
theorem isStandingSystem_errataBangBangNegR0System :
    IsStandingSystem errataBangBangNegR0System := by
  refine ⟨⟨by norm_num [errataBangBangNegR0System], (continuous_pow 2).continuousOn,
      (continuous_id.sub continuous_const).continuousOn, ?_,
      fun _ _ _ _ hab ↦ by dsimp only [errataBangBangNegR0System]; linarith,
      by norm_num [errataBangBangNegR0System],
      by norm_num [errataBangBangNegR0System]⟩,
    ⟨fun x _ ↦ by dsimp only [errataBangBangNegR0System]; split_ifs <;> norm_num,
     fun x y hxy hy ↦ by
       dsimp only [errataBangBangNegR0System] at hy ⊢
       have hx : x ≤ 1 := hxy.trans hy
       interval_cases x <;> interval_cases y <;> norm_num,
     fun x hx ↦ by dsimp only [errataBangBangNegR0System] at hx; omega⟩⟩
  intro a ha b _ hab
  dsimp only [errataBangBangNegR0System]
  nlinarith [ha.1]

/-- Disproof of the ratio bang-bang criterion under `r(0) < 0`: on the genuine `IsStandingSystem`
`errataBangBangNegR0System` (`r(s) = s - 1`, `f(s) = s ^ 2`, `sBar = 1`, `xi = 1`, `cm(0) = 0`,
`cm(1) = 1`), `0 < f s` for every `s ∈ (0, 1]` and `r s / f s < r sBar / f sBar` strictly for
every `s ∈ (0, 1)`, yet at `(lam = 1, x = 0, t = 0)` (`Δ(0, 0) = 1`), the stage objective is
`s - 1 - s ^ 2`, whose unique maximizer on `[0, 1]` is `1 / 2 ∉ {0, 1}`. -/
theorem counterexample_r_zero_neg_not_bangbang :
    IsStandingSystem errataBangBangNegR0System ∧
      errataBangBangNegR0System.r 0 < 0 ∧
      (∀ s ∈ Ioc 0 errataBangBangNegR0System.sBar, 0 < errataBangBangNegR0System.f s) ∧
      (∀ s ∈ Ioo 0 errataBangBangNegR0System.sBar,
        errataBangBangNegR0System.r s / errataBangBangNegR0System.f s <
          errataBangBangNegR0System.r errataBangBangNegR0System.sBar /
            errataBangBangNegR0System.f errataBangBangNegR0System.sBar) ∧
      ¬ IsBangBangRate errataBangBangNegR0System.sBar
          (optRateMax errataBangBangNegR0System
            isStandingSystem_errataBangBangNegR0System.1 1 0 0) := by
  have hS := isStandingSystem_errataBangBangNegR0System
  have hA := hS.1
  refine ⟨hS, by norm_num [errataBangBangNegR0System], ?_, ?_, ?_⟩
  · intro s hs
    dsimp only [errataBangBangNegR0System] at hs ⊢
    exact pow_pos hs.1 2
  · intro s hs
    dsimp only [errataBangBangNegR0System] at hs ⊢
    rw [show ((1 : ℝ) - 1) / (1 : ℝ) ^ 2 = 0 by norm_num]
    exact div_neg_of_neg_of_pos (by linarith [hs.2]) (pow_pos hs.1 2)
  · intro hbb
    have hdelta0 : hjbDelta errataBangBangNegR0System hA 1 0 0 = 1 := by
      rw [hjbDelta_def, hjbValue_zero errataBangBangNegR0System hA 1
          (by norm_num [errataBangBangNegR0System]),
        hjbValue_zero errataBangBangNegR0System hA 1
          (by norm_num [errataBangBangNegR0System])]
      norm_num [errataBangBangNegR0System]
    have hmax := isMaxOn_optRateMax errataBangBangNegR0System hA 1
      (show (0 : ℕ) < errataBangBangNegR0System.xi by norm_num [errataBangBangNegR0System]) 0
    have h12 := hmax (show (1 / 2 : ℝ) ∈ Icc 0 errataBangBangNegR0System.sBar by
      dsimp only [errataBangBangNegR0System]; constructor <;> norm_num)
    rw [hdelta0] at h12
    have hstage_bd : hjbStage errataBangBangNegR0System.r errataBangBangNegR0System.f 1 1 (1 / 2) ≤
        hjbStage errataBangBangNegR0System.r errataBangBangNegR0System.f 1 1
          (optRateMax errataBangBangNegR0System hA 1 0 0) := h12
    rcases hbb with h0 | h1
    · rw [h0] at hstage_bd
      simp only [hjbStage_def, errataBangBangNegR0System] at hstage_bd
      norm_num at hstage_bd
    · rw [h1] at hstage_bd
      simp only [hjbStage_def, errataBangBangNegR0System] at hstage_bd
      norm_num at hstage_bd

/-- Genuine `IsStandingSystem` with `r(0) = 0`, `r(s) = s`, `f(s) = s`, `sBar = 1`, `xi = 1`,
`cm(0) = 0`, `cm(1) = 1`, yielding closed-form `J^*_λ(0, t)` violating unweighted submodularity
in `(x, λ)`. -/
def errataSubmodSystem : SystemParams where
  xi := 1
  sBar := 1
  f := fun s ↦ s
  r := fun s ↦ s
  cm := fun x ↦ if x = 0 then 0 else 1

/-- Standing assumptions `IsStandingSystem` hold on `errataSubmodSystem`. -/
theorem isStandingSystem_errataSubmodSystem : IsStandingSystem errataSubmodSystem := by
  refine ⟨⟨by norm_num [errataSubmodSystem], continuous_id.continuousOn,
      continuous_id.continuousOn, monotone_id.monotoneOn _, monotone_id.monotoneOn _, rfl,
      by norm_num [errataSubmodSystem]⟩,
    ⟨fun x _ ↦ by dsimp only [errataSubmodSystem]; split_ifs <;> norm_num,
     fun x y hxy hy ↦ by
       dsimp only [errataSubmodSystem] at hy ⊢
       have hx : x ≤ 1 := hxy.trans hy
       interval_cases x <;> interval_cases y <;> norm_num,
     fun x hx ↦ by dsimp only [errataSubmodSystem] at hx; omega⟩⟩

/-- Disproof of unweighted `(x, λ)` submodularity: on `errataSubmodSystem` (`r(s) = f(s) = s`,
`sBar = 1`, `xi = 1`, `cm(0) = 0`, `cm(1) = 1`), `J^*_0(0, 1) - J^*_0(1, 1) = 1 - (-1) = 2`,
whereas `J^*_1(0, 1) - J^*_1(1, 1) = 0 - (-1) = 1 < 2`, refuting unweighted submodularity of
`J^*_λ(x, t)` in `(x, λ)` (repaired by `scaledHjbValue_submodular`). -/
theorem counterexample_unweighted_submodvalue :
    IsStandingSystem errataSubmodSystem ∧
      errataSubmodSystem.r 0 = 0 ∧
      ¬ IsSubmodular2On (fun (x : ℕ) (lam : ℝ) ↦
        hjbValue errataSubmodSystem isStandingSystem_errataSubmodSystem.1 lam x 1)
          Set.univ (Ici 0) := by
  have hS := isStandingSystem_errataSubmodSystem
  have hA := hS.1
  refine ⟨hS, rfl, ?_⟩
  intro hsub
  have hlam0_1 : hjbValue errataSubmodSystem hA 0 1 1 = -1 := by
    rw [hjbValue_top errataSubmodSystem hA 0 (by norm_num [errataSubmodSystem])]
    norm_num [errataSubmodSystem]
  have hlam1_1 : hjbValue errataSubmodSystem hA 1 1 1 = -1 := by
    rw [hjbValue_top errataSubmodSystem hA 1 (by norm_num [errataSubmodSystem])]
    norm_num [errataSubmodSystem]
  have hlam0_0 : hjbValue errataSubmodSystem hA 0 0 1 = 1 := by
    have hderiv0 : ∀ t : ℝ, HasDerivAt (fun u ↦ hjbValue errataSubmodSystem hA 0 0 u) 1 t := by
      intro t
      have h := hasDerivAt_hjbValue errataSubmodSystem hA 0 0 t
      rw [ite_eq_left (by norm_num [errataSubmodSystem])] at h
      refine h.congr_deriv ?_
      refine le_antisymm ?_ ?_
      · obtain ⟨s, hs, _, heq⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
          hA.continuousOn_f 0 (hjbDelta errataSubmodSystem hA 0 0 t)
        rw [heq]
        simp only [hjbStage_def, errataSubmodSystem, zero_mul, sub_zero]
        exact hs.2
      · have hs1 := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f 0
          (hjbDelta errataSubmodSystem hA 0 0 t) (s := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
        simpa [hjbStage_def, errataSubmodSystem] using hs1
    have hline : ∀ t : ℝ, hjbValue errataSubmodSystem hA 0 0 t = t := by
      intro t
      have hd : ∀ u, HasDerivAt (fun s ↦ hjbValue errataSubmodSystem hA 0 0 s - s) 0 u := fun u ↦ by
        have hs := (hderiv0 u).sub (hasDerivAt_id' u)
        refine hs.congr_deriv ?_
        ring
      have hc := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) fun u ↦ (hd u).deriv
      have h0 := hc t 0
      rw [hjbValue_zero errataSubmodSystem hA 0 (by norm_num [errataSubmodSystem])] at h0
      have hcm0 : errataSubmodSystem.cm 0 = 0 := by norm_num [errataSubmodSystem]
      rw [hcm0, neg_zero] at h0
      linarith
    exact hline 1
  have hlam1_0 : hjbValue errataSubmodSystem hA 1 0 1 = 0 := by
    let W : ℝ → Fin (errataSubmodSystem.xi + 1) → ℝ :=
      fun _ y ↦ if y.val = 0 then 0 else -1
    have hW0 : W 0 = fun y ↦ -errataSubmodSystem.cm y.val := by
      ext y
      dsimp only [W, errataSubmodSystem]
      fin_cases y <;> norm_num
    have hW_deriv : ∀ t, HasDerivAt W (hjbField errataSubmodSystem 1 (W t)) t := by
      intro t
      have h0 : HasDerivAt W 0 t := hasDerivAt_const t _
      refine h0.congr_deriv ?_
      ext y
      dsimp only [Pi.zero_apply]
      rw [hjbField_def]
      by_cases hy : y.val < errataSubmodSystem.xi
      · rw [dite_eq_left hy]
        have hy0 : y.val = 0 := by dsimp only [errataSubmodSystem] at hy; omega
        have hdiff1 : W t y - W t ⟨y.val + 1, by omega⟩ = 1 := by
          dsimp only [W]; simp [hy0]
        rw [hdiff1]
        symm
        refine le_antisymm ?_ ?_
        · obtain ⟨s, hs, _, heq⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
            hA.continuousOn_f 1 1
          rw [heq]
          simp only [hjbStage_def, errataSubmodSystem, one_mul]
          linarith [hs.1]
        · exact (hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f 1 1
            (s := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).trans_eq'
            (by simp [hjbStage_def, errataSubmodSystem])
      · rw [dite_eq_right hy]
    have hWeq := eq_hjbVec_of_hasDerivAt errataSubmodSystem hA 1 hW0 hW_deriv
    have hval := congrArg (fun F ↦ F 1 ⟨0, by norm_num [errataSubmodSystem]⟩) hWeq
    change W 1 ⟨0, by norm_num [errataSubmodSystem]⟩ =
      hjbValue errataSubmodSystem hA 1 0 1 at hval
    simpa [W] using hval.symm
  have hineq := hsub (mem_univ 0) (mem_univ 1) (Nat.zero_le 1)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  dsimp only at hineq
  rw [hlam1_1, hlam1_0, hlam0_1, hlam0_0] at hineq
  norm_num at hineq

end ErrataCounterexamples

end Papers.arxiv_2308_07507
