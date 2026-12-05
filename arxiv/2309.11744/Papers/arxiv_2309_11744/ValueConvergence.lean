module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.EmpiricalConvergence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 4.1: $N \to \infty$ Convergence of Finite-Horizon, Discounted, and Average-Cost Values

This module formalizes Section 4.1 of Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024,
DOI `10.1137/23m1603649`) under standard Lean axioms:

1. **Unified `δ`-discounted finite-horizon DP value (`horizonDiscountedDPValue`)**: agrees with
   `finiteHorizonDPValue` at `δ = 1` and with `(mdpDiscountedBellmanOp ... β)^[T] 0` at `δ = β`,
   and preserves `unifLipConst Kf Kc` uniformly over `N ≥ 1`, `T : ℕ`, and `0 ≤ δ ≤ 1`
   (`lipschitzWith_horizonDiscountedDPValue_finite`,
   `lipschitzWith_horizonDiscountedDPValue_inf`).
2. **Finite-horizon and discounted $N \to \infty$ value convergence**: proved inductively from
   `exists_empiricalSimplex_prod_snd_tendsto_of_tendsto` and Appendix B Lemma 1 (`key_lemma`),
   yielding `tendsto_horizonDiscountedDPValue_finite_of_tendsto`,
   `tendsto_optFiniteHorizonCost_finite_of_tendsto`,
   `tendsto_optFiniteHorizonCost_finite`,
   `tendsto_optDiscountedCost_finite_of_tendsto`, and `tendsto_optDiscountedCost_finite`.
3. **Section 4.1 Theorem 5**: `tendsto_optAverageCost_finite_of_tendsto` and
   `tendsto_optAverageCost_finite`, proving $K_\infty^{N,*}(\mu^N) \to K_\infty^*(\mu)$ as
   $N \to \infty$ by combining the uniform ACOE sandwich
   `tendsto_finiteHorizonCost_div_sub_optAverageCost_finite_uniform` with
   `tendsto_optFiniteHorizonCost_finite_of_tendsto`.

## Source correspondence

- Section 4.1:
  `tendsto_optFiniteHorizonCost_finite`, `tendsto_optDiscountedCost_finite`,
  `tendsto_optAverageCost_finite_of_tendsto`, `tendsto_optAverageCost_finite`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private lemma borelSpace_empiricalSimplex_one' (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace ↥(empiricalSimplex N 1 Y) :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  Subtype.borelSpace _

private lemma unifLipConst_bellman_le' {Kf Kc δ : ℝ} (hKf₀ : 0 ≤ Kf) (hKf₁ : 2 * Kf < 1)
    (hKc : 0 ≤ Kc) (hδ₁ : δ ≤ 1) :
    2 * Kc + (unifLipConst Kf Kc : ℝ) * (2 * Kf) * δ ≤ (unifLipConst Kf Kc : ℝ) := by
  rw [coe_unifLipConst hKf₁ hKc]
  have hden : 0 < 1 - 2 * Kf := sub_pos.mpr hKf₁
  have hmul : (2 * Kc) / (1 - 2 * Kf) * (2 * Kf) * δ ≤
      (2 * Kc) / (1 - 2 * Kf) * (2 * Kf) * 1 :=
    mul_le_mul_of_nonneg_left hδ₁
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hKc) hden.le) (mul_nonneg zero_le_two hKf₀))
  have heq : 2 * Kc + (2 * Kc) / (1 - 2 * Kf) * (2 * Kf) * 1 = (2 * Kc) / (1 - 2 * Kf) := by
    field_simp [hden.ne']
    ring
  linarith

private lemma abs_sInf_coupled_sub_le' {Z A : Type*} [PseudoMetricSpace Z]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty) {F : Z → A → ℝ}
    (hF_bdd : ∀ z, BddBelow (F z '' U z)) {C : ℝ}
    (h_coup : ∀ z z', ∀ a ∈ U z, ∃ a' ∈ U z', |F z a - F z' a'| ≤ C * dist z z')
    (z₁ z₂ : Z) :
    |sInf (F z₁ '' U z₁) - sInf (F z₂ '' U z₂)| ≤ C * dist z₁ z₂ := by
  have h_one : ∀ u v : Z, sInf (F v '' U v) - C * dist u v ≤ sInf (F u '' U u) := by
    intro u v
    refine le_csInf ((hU_ne u).image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨a', ha', hdiff⟩ := h_coup u v a ha
    have hle : sInf (F v '' U v) ≤ F v a' := csInf_le (hF_bdd v) ⟨a', ha', rfl⟩
    linarith [(abs_le.mp hdiff).1]
  rw [abs_le]
  have h1 := h_one z₁ z₂
  have h2 := h_one z₂ z₁
  rw [dist_comm] at h2
  exact ⟨by linarith, by linarith⟩

private lemma bddBelow_image_of_abs_le' {α : Type*} (S : Set α) {f : α → ℝ} (M : ℝ)
    (hf : ∀ a ∈ S, |f a| ≤ M) : BddBelow (f '' S) :=
  ⟨-M, by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hf a ha)).1⟩

private lemma abs_sInf_image_le' {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a ∈ S, |f a| ≤ M) : |sInf (f '' S)| ≤ M := by
  let ⟨a₀, ha₀⟩ := hS
  have hbdd := bddBelow_image_of_abs_le' S M hf
  rw [abs_le]
  exact ⟨le_csInf (Set.Nonempty.image f hS)
      (by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hf a ha)).1),
    (csInf_le hbdd ⟨a₀, ha₀, rfl⟩).trans (abs_le.mp (hf a₀ ha₀)).2⟩

private lemma continuous_uncurry_finiteStageCost' {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    {N : ℕ} [NeZero N] (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) :=
  (continuous_finiteStageCost N hLip).congr fun ⟨_, _⟩ ↦ rfl

private lemma continuous_uncurry_stageCost' {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (Function.uncurry (stageCost (U := U) (X := X) c)) :=
  (continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl

end Helpers

/-! ### 1. Unified `δ`-Discounted Finite-Horizon DP Value and Uniform Lipschitz Bounds -/

section HorizonDP

/-- Unified `δ`-discounted finite-horizon dynamic programming value function:
`V_0(z) = 0`, `V_{T+1}(z) = inf_{a ∈ U(z)} (k(z, a) + δ ∫ V_T(z') η(dz' | z, a))`.
At `δ = 1` this agrees with `finiteHorizonDPValue`; at `δ = β` it equals the `T`-fold iterate
`(mdpDiscountedBellmanOp ... β)^[T] 0`. -/
def horizonDiscountedDPValue {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ) (δ : ℝ) :
    ℕ → Z → ℝ
  | 0, _ => 0
  | T + 1, z =>
    sInf ((fun a ↦ k z a + δ * ∫ z', horizonDiscountedDPValue U η k δ T z' ∂η (z, a)) '' U z)

/-- Definitional formula for `horizonDiscountedDPValue` at horizon `0`. -/
@[simp, grind =]
lemma horizonDiscountedDPValue_zero {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ) (δ : ℝ)
    (z : Z) :
    horizonDiscountedDPValue U η k δ 0 z = 0 := by rfl

/-- Backward recursion step for `horizonDiscountedDPValue`. -/
lemma horizonDiscountedDPValue_succ {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ) (δ : ℝ)
    (T : ℕ) (z : Z) :
    horizonDiscountedDPValue U η k δ (T + 1) z =
      sInf ((fun a ↦
        k z a + δ * ∫ z', horizonDiscountedDPValue U η k δ T z' ∂η (z, a)) '' U z) := by rfl

/-- At `δ = 1`, `horizonDiscountedDPValue` equals `finiteHorizonDPValue`. -/
lemma horizonDiscountedDPValue_one_eq_finiteHorizonDPValue {Z A : Type*} [MeasurableSpace Z]
    [MeasurableSpace A] (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z)
    (k : Z → A → ℝ) (T : ℕ) (z : Z) :
    horizonDiscountedDPValue U η k 1 T z = finiteHorizonDPValue U η k T z := by
  induction T generalizing z with
  | zero => rw [horizonDiscountedDPValue_zero, finiteHorizonDPValue_zero]
  | succ T ih =>
    rw [horizonDiscountedDPValue_succ, finiteHorizonDPValue_succ]
    simp only [one_mul, ih]

private lemma abs_horizonDiscountedDPValue_le {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    {U : Z → Set A} (hU_ne : ∀ z, (U z).Nonempty)
    (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (T : ℕ) (z : Z) :
    |horizonDiscountedDPValue U η k δ T z| ≤ (T : ℝ) * Ck := by
  have hCk : 0 ≤ Ck := (abs_nonneg _).trans (hk_bdd z (hU_ne z).some)
  induction T generalizing z with
  | zero => simp
  | succ T ih =>
    rw [horizonDiscountedDPValue_succ]
    refine (abs_sInf_image_le' (hU_ne z) (M := Ck + δ * ((T : ℝ) * Ck)) fun a _ ↦ ?_).trans ?_
    · refine (abs_add_le _ _).trans (add_le_add (hk_bdd z a) ?_)
      rw [abs_mul, abs_of_nonneg hδ₀]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_bound (η (z, a)) ih) hδ₀
    · have hmul : δ * ((T : ℝ) * Ck) ≤ 1 * ((T : ℝ) * Ck) :=
        mul_le_mul_of_nonneg_right hδ₁ (mul_nonneg (Nat.cast_nonneg T) hCk)
      push_cast; linarith

/-- Continuity of `horizonDiscountedDPValue` via Berge's maximum theorem. -/
theorem continuous_horizonDiscountedDPValue {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [MeasurableSpace Z] [MeasurableSpace A] {U : Z → Set A}
    (hU : IsContinuousCorrespondence U) (η : ProbabilityTheory.Kernel (Z × A) Z)
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (δ : ℝ) (T : ℕ) :
    Continuous (horizonDiscountedDPValue U η k δ T) := by
  induction T with
  | zero => exact continuous_const
  | succ T ih =>
    let F : Z → A → ℝ := fun z a ↦
      k z a + δ * ∫ z', horizonDiscountedDPValue U η k δ T z' ∂η (z, a)
    have hF : Continuous (Function.uncurry F) :=
      hk_cont.add (continuous_const.mul (hη_cont _ ih))
    have h_eq : horizonDiscountedDPValue U η k δ (T + 1) = fun z ↦ sInf (F z '' U z) :=
      funext fun z ↦ horizonDiscountedDPValue_succ U η k δ T z
    rw [h_eq]
    exact continuous_correspondenceInf hU hF

/-- For a compact state space `Z`, `horizonDiscountedDPValue U η k β T` equals the `T`-fold
iterate `(mdpDiscountedBellmanOp ... β)^[T] 0`. -/
theorem horizonDiscountedDPValue_eq_iterate_mdpDiscountedBellmanOp
    {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace A]
    [MeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) (k : Z → A → ℝ)
    (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) (β : ℝ) (T : ℕ) (z : Z) :
    horizonDiscountedDPValue U η k β T z =
      ((mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β)^[T] 0) z := by
  induction T generalizing z with
  | zero => simp [horizonDiscountedDPValue_zero]
  | succ T ih =>
    rw [horizonDiscountedDPValue_succ, Function.iterate_succ_apply', mdpDiscountedBellmanOp_apply]
    simp_rw [ih]

/-- Uniform exponential error bound between `T`-step value iteration `horizonDiscountedDPValue`
and the infinite-horizon discounted fixed point `optDiscountedBCF` for `0 ≤ β < 1`. -/
theorem abs_horizonDiscountedDPValue_sub_optDiscountedBCF_le
    {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    [TopologicalSpace A] [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace A]
    (U : Z → Set A) (η : ProbabilityTheory.Kernel (Z × A) Z) [ProbabilityTheory.IsMarkovKernel η]
    {k : Z → A → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hη_cont : ∀ v : Z → ℝ, Continuous v → Continuous (fun p : Z × A ↦ ∫ z', v z' ∂η p))
    (hU : IsContinuousCorrespondence U) {Ck : ℝ} (hk_bdd : ∀ z a, |k z a| ≤ Ck)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (T : ℕ) (z : Z) :
    |horizonDiscountedDPValue U η k β T z -
        optDiscountedBCF U η k hk_cont hη_cont hU β z| ≤
      β ^ T * (Ck / (1 - β)) := by
  rw [horizonDiscountedDPValue_eq_iterate_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β T z]
  let Op := mdpDiscountedBellmanOp U η k hk_cont hη_cont hU β
  let V := optDiscountedBCF U η k hk_cont hη_cont hU β
  have hContr := contractingWith_mdpDiscountedBellmanOp U η k hk_cont hη_cont hU hβ₀ hβ₁
  have hfp : Op V = V := optDiscountedBCF_bellman_eq U η k hk_cont hη_cont hU hβ₀ hβ₁
  have hdist : dist (Op^[T] 0) V ≤ β ^ T * (Ck / (1 - β)) := by
    induction T with
    | zero =>
      simpa only [Function.iterate_zero_apply, pow_zero, one_mul, dist_zero_left] using
        norm_optDiscountedBCF_le U η k hk_cont hη_cont hU hk_bdd hβ₀ hβ₁
    | succ T ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc dist (Op (Op^[T] 0)) V
          = dist (Op (Op^[T] 0)) (Op V) := by rw [hfp]
        _ ≤ β * dist (Op^[T] 0) V := hContr.2.dist_le_mul _ _
        _ ≤ β * (β ^ T * (Ck / (1 - β))) := mul_le_mul_of_nonneg_left ih hβ₀
        _ = β * β ^ T * (Ck / (1 - β)) := by ring
  rw [← Real.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist z).trans hdist

/-- Uniform-in-`N`, `T`, `δ ∈ [0, 1]` Lipschitz bound for finite-population
`horizonDiscountedDPValue`. -/
theorem lipschitzWith_horizonDiscountedDPValue_finite
    {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
    [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) (N : ℕ) [NeZero N]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (T : ℕ)
    (μ₁ μ₂ : ↥(empiricalSimplex N 1 X)) :
    |horizonDiscountedDPValue (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) δ T μ₁ -
      horizonDiscountedDPValue (finiteAdmissibleActions (U := U) N)
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) δ T μ₂| ≤
      (unifLipConst Kf Kc : ℝ) * dist μ₁.1 μ₂.1 := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := borelSpace_empiricalSimplex_one' N
  have : CompactSpace ↥(empiricalSimplex N 1 X) := compactSpace_empiricalSimplex N
  have hStep : ∀ (v : ↥(empiricalSimplex N 1 X) → ℝ),
      (∀ ν₁ ν₂, |v ν₁ - v ν₂| ≤ (unifLipConst Kf Kc : ℝ) * dist ν₁.1 ν₂.1) →
      ∀ ν₁ ν₂,
        |sInf ((fun Θ ↦ finiteStageCost N c ν₁ Θ +
              δ * ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (ν₁, Θ)) ''
            finiteAdmissibleActions N ν₁) -
          sInf ((fun Θ ↦ finiteStageCost N c ν₂ Θ +
              δ * ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (ν₂, Θ)) ''
            finiteAdmissibleActions N ν₂)| ≤
          (unifLipConst Kf Kc : ℝ) * dist ν₁.1 ν₂.1 := by
    intro v hv ν₁ ν₂
    obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_finiteStageCost_le N hLip
    have hU_ne : ∀ z : ↥(empiricalSimplex N 1 X),
        (finiteAdmissibleActions (U := U) N z).Nonempty := fun z ↦
      ⟨finiteConstActionLift N (Classical.arbitrary U) z,
        finiteConstActionLift_mem_finiteAdmissibleActions N _ z⟩
    have hv_bdd : ∃ M : ℝ, ∀ ν : ↥(empiricalSimplex N 1 X), |v ν| ≤ M := by
      have hdiam := Metric.diam_nonneg (s := (Set.univ : Set (TauCeti.WassersteinSpace 1 X)))
      refine ⟨|v ν₁| + (unifLipConst Kf Kc : ℝ) *
        Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X)), fun ν ↦ ?_⟩
      have h1 := hv ν ν₁
      have h2 := abs_sub_le_iff.1 h1 |>.1
      have h3 := abs_sub_le_iff.1 h1 |>.2
      have hdiam_le : dist ν.1 ν₁.1 ≤
          Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X)) :=
        Metric.dist_le_diam_of_mem
          (compactSpace_wassersteinSpace (X := X) ENNReal.one_ne_top).isCompact_univ.isBounded
          (Set.mem_univ _) (Set.mem_univ _)
      have hmul : (unifLipConst Kf Kc : ℝ) * dist ν.1 ν₁.1 ≤
          (unifLipConst Kf Kc : ℝ) *
            Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X)) :=
        mul_le_mul_of_nonneg_left hdiam_le (unifLipConst Kf Kc).coe_nonneg
      rw [abs_le]
      have ha := abs_le.1 (le_refl |v ν₁|)
      constructor <;> linarith [neg_abs_le (v ν₁), le_abs_self (v ν₁)]
    obtain ⟨Mv, hMv⟩ := hv_bdd
    have hF_bdd : ∀ z, BddBelow ((fun Θ ↦ finiteStageCost N c z Θ +
        δ * ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z, Θ)) ''
        finiteAdmissibleActions N z) := fun z ↦ by
      refine bddBelow_image_of_abs_le' _ (Ck + δ * Mv) fun Θ _ ↦ ?_
      refine (abs_add_le _ _).trans (add_le_add (hk_bdd z Θ) ?_)
      rw [abs_mul, abs_of_nonneg hδ₀]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (z, Θ)) hMv) hδ₀
    have h_unif := unifLipConst_bellman_le' hLip.Kf_nonneg hLip.two_mul_Kf_lt_one
      hLip.Kc_nonneg hδ₁
    refine (abs_sInf_coupled_sub_le' hU_ne hF_bdd
      (C := 2 * Kc + (unifLipConst Kf Kc : ℝ) * (2 * Kf) * δ) (fun z z' Θ hΘ ↦ ?_)
      ν₁ ν₂).trans (mul_le_mul_of_nonneg_right h_unif dist_nonneg)
    obtain ⟨Θ', hΘ', hcost, hker⟩ := finite_coupled_cost_and_transition_bound Pw P0 hf hLip z z' hΘ
    refine ⟨Θ', hΘ', ?_⟩
    have hv_int := hker v (unifLipConst Kf Kc).coe_nonneg hv
    have hsplit : (finiteStageCost N c z Θ +
          δ * ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z, Θ)) -
        (finiteStageCost N c z' Θ' +
          δ * ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z', Θ')) =
        (finiteStageCost N c z Θ - finiteStageCost N c z' Θ') +
          δ * (∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z, Θ) -
            ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z', Θ')) := by ring
    rw [hsplit, Subtype.dist_eq]
    calc |(finiteStageCost N c z Θ - finiteStageCost N c z' Θ') +
            δ * (∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z, Θ) -
              ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z', Θ'))|
        ≤ |finiteStageCost N c z Θ - finiteStageCost N c z' Θ'| +
            |δ * (∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z, Θ) -
              ∫ μ', v μ' ∂finiteTransitionKernel Pw P0 f hf (z', Θ'))| := abs_add_le _ _
      _ ≤ 2 * Kc * dist z.1 z'.1 + δ * (((unifLipConst Kf Kc : ℝ) * (2 * Kf)) * dist z.1 z'.1) := by
          rw [abs_mul, abs_of_nonneg hδ₀]
          exact add_le_add hcost (mul_le_mul_of_nonneg_left hv_int hδ₀)
      _ = (2 * Kc + (unifLipConst Kf Kc : ℝ) * (2 * Kf) * δ) * dist z.1 z'.1 := by ring
  induction T generalizing μ₁ μ₂ with
  | zero =>
    simp only [horizonDiscountedDPValue_zero, sub_self, abs_zero]
    exact mul_nonneg (unifLipConst Kf Kc).coe_nonneg dist_nonneg
  | succ T ih =>
    simpa only [horizonDiscountedDPValue_succ] using hStep _ ih μ₁ μ₂

end HorizonDP

/-! ### 2. $N \to \infty$ Convergence of Finite-Horizon, Discounted, and Average Values -/

section ValueConvergence

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- Convergence of the unified `δ`-discounted finite-horizon DP value function as `N → ∞` along
any subsequence `r n → ∞` and `W₁`-convergent empirical initial measures `μs n → μ` for
`0 ≤ δ ≤ 1`. -/
theorem tendsto_horizonDiscountedDPValue_finite_of_tendsto
    (hLip : LipschitzRegularity f c Kf Kc) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (T : ℕ) :
    ∀ {r : ℕ → ℕ}, Tendsto r atTop atTop →
    ∀ {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X},
    Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ) →
    Tendsto (fun n ↦
        horizonDiscountedDPValue (finiteAdmissibleActions (U := U) (r n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) δ T (μs n))
      atTop
      (𝓝 (horizonDiscountedDPValue (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) δ T μ)) := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : PolishSpace U := inferInstance
  have : PolishSpace X := inferInstance
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : T2Space (TauCeti.WassersteinSpace 1 X) :=
    T2Space.of_injective_continuous TauCeti.WassersteinSpace.toProbabilityMeasure_injective
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  induction T with
  | zero =>
    intro r _ μs μ _
    simpa only [horizonDiscountedDPValue_zero] using tendsto_const_nhds
  | succ T ih =>
    intro r hr μs μ hμs
    let gN : ∀ m : ℕ, ↥(empiricalSimplex (m + 1) 1 X) → ℝ := fun m ν ↦
      horizonDiscountedDPValue (finiteAdmissibleActions (U := U) (m + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (m + 1) c) δ T ν
    let g : TauCeti.WassersteinSpace 1 X → ℝ :=
      horizonDiscountedDPValue (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) δ T
    let Vinf : TauCeti.WassersteinSpace 1 X → ℝ :=
      horizonDiscountedDPValue (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) δ (T + 1)
    let Vfin : ∀ m : ℕ, ↥(empiricalSimplex (m + 1) 1 X) → ℝ := fun m ν ↦
      horizonDiscountedDPValue (finiteAdmissibleActions (U := U) (m + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (m + 1) c) δ (T + 1) ν
    have hg_lip : ∀ m (ν₁ ν₂ : ↥(empiricalSimplex (m + 1) 1 X)),
        |gN m ν₁ - gN m ν₂| ≤ (unifLipConst Kf Kc : ℝ) * dist ν₁.1 ν₂.1 := fun m ν₁ ν₂ ↦
      lipschitzWith_horizonDiscountedDPValue_finite Pw P0 f hf hLip (m + 1) hδ₀ hδ₁ T ν₁ ν₂
    obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
    have hinf_ne : ∀ ν : TauCeti.WassersteinSpace 1 X,
        (infAdmissibleActions (U := U) ν).Nonempty := fun ν ↦
      ⟨constActionLift (Classical.arbitrary U) ν, constActionLift_mem_infAdmissibleActions _ ν⟩
    have hfin_ne : ∀ (m : ℕ) (ν : ↥(empiricalSimplex (m + 1) 1 X)),
        (finiteAdmissibleActions (U := U) (m + 1) ν).Nonempty := fun m ν ↦
      ⟨finiteConstActionLift (m + 1) (Classical.arbitrary U) ν,
        finiteConstActionLift_mem_finiteAdmissibleActions _ _ ν⟩
    have hT_bdd : ∀ ν, |g ν| ≤ (T : ℝ) * Ck := fun ν ↦
      abs_horizonDiscountedDPValue_le hinf_ne (infTransitionKernel Pw P0 f hf)
        (abs_stageCost_le hk_c_bdd) hδ₀ hδ₁ T ν
    have hgN_bdd : ∀ m ν, |gN m ν| ≤ (T : ℝ) * Ck := fun m ν ↦
      abs_horizonDiscountedDPValue_le (hfin_ne m) (finiteTransitionKernel Pw P0 f hf)
        (abs_finiteStageCost_le hk_c_bdd) hδ₀ hδ₁ T ν
    have hVfin_upper : ∀ ε > 0, ∀ᶠ n in atTop, Vfin (r n) (μs n) < Vinf μ + ε := by
      intro ε hε
      have h_inf_lt : Vinf μ < Vinf μ + ε / 2 := by linarith
      obtain ⟨_, ⟨Θ, hΘ_mem, rfl⟩, hΘ_lt⟩ :=
        (csInf_lt_iff (bddBelow_image_of_abs_le' _ (Ck + δ * ((T : ℝ) * Ck)) fun Ξ _ ↦ by
            refine (abs_add_le _ _).trans (add_le_add (abs_stageCost_le hk_c_bdd μ Ξ) ?_)
            rw [abs_mul, abs_of_nonneg hδ₀]
            exact mul_le_mul_of_nonneg_left
              (abs_integral_le_of_bound (infTransitionKernel Pw P0 f hf (μ, Ξ)) hT_bdd) hδ₀)
          (Set.Nonempty.image _ (hinf_ne μ))).1 h_inf_lt
      have hsndΘ : sndMarginal Θ = μ := mem_infAdmissibleActions_iff.1 hΘ_mem
      obtain ⟨Θs, hΘs_mem, hΘs_lim⟩ :=
        exists_empiricalSimplex_prod_snd_tendsto_of_tendsto hr hμs hsndΘ
      have hcost_lim : Tendsto (fun n ↦ finiteStageCost (r n + 1) c (μs n) (Θs n))
          atTop (𝓝 (stageCost c μ Θ)) := by
        simp_rw [finiteStageCost_apply]
        exact ((continuous_stageCost (U := U) (X := X) hLip).continuousAt.tendsto).comp
          (hμs.prodMk_nhds hΘs_lim)
      have hker_lim : Tendsto (fun n ↦ ∫ μ₁, gN (r n) μ₁
            ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n))
          atTop (𝓝 (∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) :=
        tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto Pw P0 f hf hLip hr
          (unifLipConst Kf Kc).coe_nonneg gN g hg_lip (fun νs ν hνs ↦ ih hr hνs) hμs hΘs_mem
          hΘs_lim
      have hrhs_lim : Tendsto (fun n ↦ finiteStageCost (r n + 1) c (μs n) (Θs n) +
            δ * ∫ μ₁, gN (r n) μ₁ ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n))
          atTop (𝓝 (stageCost c μ Θ +
            δ * ∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) :=
        hcost_lim.add (tendsto_const_nhds.mul hker_lim)
      filter_upwards [hrhs_lim.eventually (gt_mem_nhds (by linarith :
        stageCost c μ Θ + δ * ∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) <
          Vinf μ + ε))] with n hn
      have hV_le : Vfin (r n) (μs n) ≤ finiteStageCost (r n + 1) c (μs n) (Θs n) +
          δ * ∫ μ₁, gN (r n) μ₁ ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) := by
        dsimp only [Vfin]
        rw [horizonDiscountedDPValue_succ]
        refine csInf_le (bddBelow_image_of_abs_le' _ (Ck + δ * ((T : ℝ) * Ck)) fun Ξ _ ↦ ?_)
          ⟨Θs n, hΘs_mem n, rfl⟩
        refine (abs_add_le _ _).trans (add_le_add (abs_finiteStageCost_le hk_c_bdd (μs n) Ξ) ?_)
        rw [abs_mul, abs_of_nonneg hδ₀]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μs n, Ξ)) (hgN_bdd (r n)))
          hδ₀
      exact hV_le.trans_lt hn
    have hVfin_lower : ∀ ε > 0, ∀ᶠ n in atTop, Vinf μ - ε < Vfin (r n) (μs n) := by
      intro ε hε
      by_contra hnot
      rw [eventually_atTop] at hnot
      push Not at hnot
      have hbad : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ Vfin (r n) (μs n) ≤ Vinf μ - ε := hnot
      let step : ℕ → ℕ := Nat.rec (hbad 0).choose fun _ prev ↦ (hbad (prev + 1)).choose
      have hs_mono : StrictMono step := strictMono_nat_of_lt_succ fun k ↦
        (hbad (step k + 1)).choose_spec.1
      have hs_le : ∀ k : ℕ, Vfin (r (step k)) (μs (step k)) ≤ Vinf μ - ε := fun k ↦ by
        cases k with
        | zero => exact (hbad 0).choose_spec.2
        | succ k => exact (hbad (step k + 1)).choose_spec.2
      have hex_Θ : ∀ k : ℕ, ∃ Θk ∈ finiteAdmissibleActions (U := U) (r (step k) + 1)
          (μs (step k)),
          finiteStageCost (r (step k) + 1) c (μs (step k)) Θk +
            δ * ∫ μ₁, gN (r (step k)) μ₁
              ∂finiteTransitionKernel Pw P0 f hf (μs (step k), Θk) <
          Vinf μ - ε / 2 := fun k ↦ by
        have hlt : Vfin (r (step k)) (μs (step k)) < Vinf μ - ε / 2 := by linarith [hs_le k]
        dsimp only [Vfin] at hlt
        rw [horizonDiscountedDPValue_succ] at hlt
        obtain ⟨_, ⟨Θk, hΘk_mem, rfl⟩, hΘk_lt⟩ :=
          (csInf_lt_iff (bddBelow_image_of_abs_le' _ (Ck + δ * ((T : ℝ) * Ck)) fun Ξ _ ↦ by
              refine (abs_add_le _ _).trans
                (add_le_add (abs_finiteStageCost_le hk_c_bdd (μs (step k)) Ξ) ?_)
              rw [abs_mul, abs_of_nonneg hδ₀]
              exact mul_le_mul_of_nonneg_left
                (abs_integral_le_of_bound (finiteTransitionKernel Pw P0 f hf (μs (step k), Ξ))
                  (hgN_bdd (r (step k))))
                hδ₀)
            (Set.Nonempty.image _ (hfin_ne (r (step k)) (μs (step k))))).1 hlt
        exact ⟨Θk, hΘk_mem, hΘk_lt⟩
      choose Θm hΘm_mem hΘm_lt using hex_Θ
      obtain ⟨Θ, -, t, ht_mono, hΘ_lim⟩ :=
        isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ ((Θm k).1))
      let r' : ℕ → ℕ := r ∘ step ∘ t
      have hr' : Tendsto r' atTop atTop := hr.comp (hs_mono.comp ht_mono).tendsto_atTop
      let μs' : ∀ j, ↥(empiricalSimplex (r' j + 1) 1 X) := fun j ↦ μs (step (t j))
      let Θs' : ∀ j, ↥(empiricalSimplex (r' j + 1) 1 (U × X)) := fun j ↦ Θm (t j)
      have hμs' : Tendsto (fun j ↦ (μs' j : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ) :=
        hμs.comp (hs_mono.comp ht_mono).tendsto_atTop
      have hsnd_eq : sndMarginal Θ = μ :=
        tendsto_nhds_unique ((continuous_sndMarginal (U := U) (X := X)).continuousAt.tendsto.comp
          hΘ_lim) (hμs'.congr fun j ↦ (mem_finiteAdmissibleActions_iff.1 (hΘm_mem (t j))).symm)
      have hΘ_mem : Θ ∈ infAdmissibleActions (U := U) μ :=
        mem_infAdmissibleActions_iff.2 hsnd_eq
      have hcost_lim : Tendsto (fun j ↦ finiteStageCost (r' j + 1) c (μs' j) (Θs' j))
          atTop (𝓝 (stageCost c μ Θ)) := by
        simp_rw [finiteStageCost_apply]
        exact ((continuous_stageCost (U := U) (X := X) hLip).continuousAt.tendsto).comp
          (hμs'.prodMk_nhds hΘ_lim)
      have hker_lim : Tendsto (fun j ↦ ∫ μ₁, gN (r' j) μ₁
            ∂finiteTransitionKernel Pw P0 f hf (μs' j, Θs' j))
          atTop (𝓝 (∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) :=
        tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto Pw P0 f hf hLip hr'
          (unifLipConst Kf Kc).coe_nonneg gN g hg_lip (fun νs ν hνs ↦ ih hr' hνs) hμs'
          (fun j ↦ hΘm_mem (t j)) hΘ_lim
      have hlim := hcost_lim.add ((tendsto_const_nhds (x := δ)).mul hker_lim)
      have hge_lim : Vinf μ ≤
          stageCost c μ Θ + δ * ∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) := by
        dsimp only [Vinf]
        rw [horizonDiscountedDPValue_succ]
        refine csInf_le (bddBelow_image_of_abs_le' _ (Ck + δ * ((T : ℝ) * Ck)) fun Ξ _ ↦ ?_)
          ⟨Θ, hΘ_mem, rfl⟩
        refine (abs_add_le _ _).trans (add_le_add (abs_stageCost_le hk_c_bdd μ Ξ) ?_)
        rw [abs_mul, abs_of_nonneg hδ₀]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_of_bound (infTransitionKernel Pw P0 f hf (μ, Ξ)) hT_bdd) hδ₀
      have hle_lim : stageCost c μ Θ + δ * ∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) ≤
          Vinf μ - ε / 2 :=
        le_of_tendsto hlim (Eventually.of_forall fun j ↦ (hΘm_lt (t j)).le)
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hVfin_upper ε hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hVfin_lower ε hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hN₂ n ((le_max_right _ _).trans hn)],
      by linarith [hN₁ n ((le_max_left _ _).trans hn)]⟩

/-- Subsequence $N \to \infty$ convergence of optimal finite-horizon value functions
`K_T^{r n + 1, *}(μs n) → K_T^*(μ)` whenever `r n → ∞` and `μs n → μ`. -/
theorem tendsto_optFiniteHorizonCost_finite_of_tendsto
    (hLip : LipschitzRegularity f c Kf Kc) (T : ℕ)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ optFiniteHorizonCost (finiteAdmissibleActions (U := U) (r n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) T (μs n))
      atTop
      (𝓝 (optFiniteHorizonCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) T μ)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have hinf_eq : optFiniteHorizonCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) T μ =
      horizonDiscountedDPValue (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) 1 T μ := by
    rw [horizonDiscountedDPValue_one_eq_finiteHorizonDPValue]
    exact optFiniteHorizonCost_eq_finiteHorizonDPValue
      isContinuousCorrespondence_infAdmissibleActions measurableSet_graph_infAdmissibleActions
      (infTransitionKernel Pw P0 f hf) (continuous_uncurry_stageCost' hLip)
      (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv) T μ
  have hfin_eq : ∀ n, optFiniteHorizonCost (finiteAdmissibleActions (U := U) (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) T (μs n) =
      horizonDiscountedDPValue (finiteAdmissibleActions (U := U) (r n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) 1 T (μs n) := by
    intro n
    have : BorelSpace ↥(empiricalSimplex (r n + 1) 1 X) := borelSpace_empiricalSimplex_one' _
    have : BorelSpace ↥(empiricalSimplex (r n + 1) 1 (U × X)) :=
      borelSpace_empiricalSimplex_one' _
    have : CompactSpace ↥(empiricalSimplex (r n + 1) 1 X) := compactSpace_empiricalSimplex _
    have : CompactSpace ↥(empiricalSimplex (r n + 1) 1 (U × X)) := compactSpace_empiricalSimplex _
    rw [horizonDiscountedDPValue_one_eq_finiteHorizonDPValue]
    exact optFiniteHorizonCost_eq_finiteHorizonDPValue
      (isContinuousCorrespondence_finiteAdmissibleActions (r n + 1))
      (measurableSet_graph_finiteAdmissibleActions (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (continuous_uncurry_finiteStageCost' hLip)
      (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := r n + 1) hLip hv) T
      (μs n)
  simp_rw [hfin_eq, hinf_eq]
  exact tendsto_horizonDiscountedDPValue_finite_of_tendsto Pw P0 f hf hLip zero_le_one le_rfl T
    hr hμs

/-- Full-sequence $N \to \infty$ convergence of optimal finite-horizon value functions
`K_T^{N,*}(μ^N) → K_T^*(μ)` whenever `μ^N → μ` in `W₁`. -/
theorem tendsto_optFiniteHorizonCost_finite
    (hLip : LipschitzRegularity f c Kf Kc) (T : ℕ)
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ optFiniteHorizonCost (finiteAdmissibleActions (U := U) (n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) T (μs n))
      atTop
      (𝓝 (optFiniteHorizonCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) T μ)) :=
  tendsto_optFiniteHorizonCost_finite_of_tendsto Pw P0 f hf hLip T tendsto_id hμs

/-- Subsequence $N \to \infty$ convergence of optimal `β`-discounted value functions
`K_β^{r n + 1, *}(μs n) → K_β^*(μ)` for `0 ≤ β < 1` whenever `r n → ∞` and `μs n → μ`. -/
theorem tendsto_optDiscountedCost_finite_of_tendsto
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ optDiscountedCost (finiteAdmissibleActions (U := U) (r n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) β (μs n))
      atTop
      (𝓝 (optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : Nonempty (TauCeti.WassersteinSpace 1 X) := ⟨μ⟩
  obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun T : ℕ ↦ β ^ T * (Ck / (1 - β))) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (Ck / (1 - β))
  obtain ⟨T, hT⟩ := (hpow.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  have hT_bound : β ^ T * (Ck / (1 - β)) < ε / 3 := by
    have hnonneg : 0 ≤ β ^ T * (Ck / (1 - β)) :=
      mul_nonneg (pow_nonneg hβ₀ T)
        (div_nonneg (le_trans (abs_nonneg _)
          (hk_c_bdd (Classical.arbitrary X) (Classical.arbitrary U) μ)) (sub_pos.2 hβ₁).le)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hT
  have h_dp_lim := tendsto_horizonDiscountedDPValue_finite_of_tendsto Pw P0 f hf hLip
    hβ₀ hβ₁.le T hr hμs
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h_dp_lim (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have : BorelSpace ↥(empiricalSimplex (r n + 1) 1 X) := borelSpace_empiricalSimplex_one' _
  have : BorelSpace ↥(empiricalSimplex (r n + 1) 1 (U × X)) := borelSpace_empiricalSimplex_one' _
  have : CompactSpace ↥(empiricalSimplex (r n + 1) 1 X) := compactSpace_empiricalSimplex _
  have : CompactSpace ↥(empiricalSimplex (r n + 1) 1 (U × X)) := compactSpace_empiricalSimplex _
  have : Nonempty ↥(empiricalSimplex (r n + 1) 1 X) := ⟨μs n⟩
  let vfin := optDiscountedBCF (finiteAdmissibleActions (U := U) (r n + 1))
    (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c)
    (continuous_uncurry_finiteStageCost' hLip)
    (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := r n + 1) hLip hv)
    (isContinuousCorrespondence_finiteAdmissibleActions (r n + 1)) β
  let vinf := optDiscountedBCF (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) (continuous_uncurry_stageCost' hLip)
    (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
    isContinuousCorrespondence_infAdmissibleActions β
  have hfin_opt : optDiscountedCost (finiteAdmissibleActions (U := U) (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) β (μs n) =
      vfin (μs n) :=
    optDiscountedCost_eq_optDiscountedBCF
      (isContinuousCorrespondence_finiteAdmissibleActions (r n + 1))
      (measurableSet_graph_finiteAdmissibleActions (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (continuous_uncurry_finiteStageCost' hLip)
      (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := r n + 1) hLip hv)
      hβ₀ hβ₁ (μs n)
  have hinf_opt : optDiscountedCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) β μ = vinf μ :=
    optDiscountedCost_eq_optDiscountedBCF isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf)
      (continuous_uncurry_stageCost' hLip)
      (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv) hβ₀ hβ₁ μ
  have herr_fin :
      |horizonDiscountedDPValue (finiteAdmissibleActions (U := U) (r n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) β T (μs n) -
        vfin (μs n)| ≤ β ^ T * (Ck / (1 - β)) :=
    abs_horizonDiscountedDPValue_sub_optDiscountedBCF_le
      (finiteAdmissibleActions (U := U) (r n + 1)) (finiteTransitionKernel Pw P0 f hf)
      (continuous_uncurry_finiteStageCost' hLip)
      (fun _ hv ↦ continuous_integral_finiteTransitionKernel Pw P0 hf (N := r n + 1) hLip hv)
      (isContinuousCorrespondence_finiteAdmissibleActions (r n + 1))
      (abs_finiteStageCost_le hk_c_bdd) hβ₀ hβ₁ T (μs n)
  have herr_inf :
      |horizonDiscountedDPValue (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β T μ - vinf μ| ≤
        β ^ T * (Ck / (1 - β)) :=
    abs_horizonDiscountedDPValue_sub_optDiscountedBCF_le
      (infAdmissibleActions (U := U)) (infTransitionKernel Pw P0 f hf)
      (continuous_uncurry_stageCost' hLip)
      (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
      isContinuousCorrespondence_infAdmissibleActions (abs_stageCost_le hk_c_bdd) hβ₀ hβ₁ T μ
  have hmid := hN₀ n hn
  rw [Real.dist_eq, hfin_opt, hinf_opt]
  rw [Real.dist_eq] at hmid
  have htri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + (|b - c| + |c - d|) := fun a b c d ↦ by
    have hA := abs_add_le (a - b) ((b - c) + (c - d))
    have hB := abs_add_le (b - c) (c - d)
    have hring : (a - b) + ((b - c) + (c - d)) = a - d := by ring
    rw [hring] at hA
    linarith
  have hbound := htri (vfin (μs n))
    (horizonDiscountedDPValue (finiteAdmissibleActions (U := U) (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) β T (μs n))
    (horizonDiscountedDPValue (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) β T μ)
    (vinf μ)
  rw [abs_sub_comm _ (vfin (μs n))] at herr_fin
  linarith

/-- Full-sequence $N \to \infty$ convergence of optimal `β`-discounted value functions
`K_β^{N,*}(μ^N) → K_β^*(μ)` for `0 ≤ β < 1` whenever `μ^N → μ`. -/
theorem tendsto_optDiscountedCost_finite
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) β (μs n))
      atTop
      (𝓝 (optDiscountedCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) β μ)) :=
  tendsto_optDiscountedCost_finite_of_tendsto Pw P0 f hf hLip hβ₀ hβ₁ tendsto_id hμs

/-- **Section 4.1 Theorem 5 (`\label{conv_thm}`, subsequence form)**: for any subsequence
`r n → ∞` and any empirical initial measures `μs n ∈ P_{r n + 1}(X)` (not necessarily
convergent, since `K_∞^{N,*}` is constant on `P_N(X)`),
`K_∞^{r n + 1, *}(μs n) → K_∞^*(μ)`. -/
theorem tendsto_optAverageCost_finite_of_tendsto
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)) (μ : TauCeti.WassersteinSpace 1 X) :
    Tendsto (fun n ↦ optAverageCost (finiteAdmissibleActions (U := U) (r n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (μs n))
      atTop
      (𝓝 (optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) := by
  have : PolishSpace X := inferInstance
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  obtain ⟨νfull, hνfull⟩ := exists_tendsto_empiricalSimplex_one μ
  let νs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X) := fun n ↦ νfull (r n)
  have hνs : Tendsto (fun n ↦ (νs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ) :=
    hνfull.comp hr
  have hconst_N : ∀ n,
      optAverageCost (finiteAdmissibleActions (U := U) (r n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (μs n) =
        optAverageCost (finiteAdmissibleActions (U := U) (r n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (νs n) := by
    intro n
    obtain ⟨jN, -, -, -, -, -, -, -, -, -, hjN, -⟩ :=
      exists_vanishingDiscount_acoe_finite Pw P0 f hf hLip (r n + 1)
    rw [hjN (μs n), hjN (νs n)]
  simp_rw [hconst_N]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, -, hT_spec⟩ :=
    tendsto_finiteHorizonCost_div_sub_optAverageCost_finite_uniform Pw P0 f hf hLip (ε := ε / 3)
      (by positivity)
  obtain ⟨hT_fin, hT_inf⟩ := hT_spec T le_rfl
  have hKT_lim := tendsto_optFiniteHorizonCost_finite_of_tendsto Pw P0 f hf hLip T hr hνs
  have hKT_div_lim : Tendsto (fun n ↦ (T : ℝ)⁻¹ *
      optFiniteHorizonCost (finiteAdmissibleActions (U := U) (r n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) T (νs n))
      atTop
      (𝓝 ((T : ℝ)⁻¹ * optFiniteHorizonCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) T μ)) :=
    tendsto_const_nhds.mul hKT_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hKT_div_lim (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h1 := hT_fin (r n + 1) (νs n)
  have h2 := hN₀ n hn
  have h3 := hT_inf μ
  rw [Real.dist_eq] at h2 ⊢
  have htri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + (|b - c| + |c - d|) := fun a b c d ↦ by
    have hA := abs_add_le (a - b) ((b - c) + (c - d))
    have hB := abs_add_le (b - c) (c - d)
    have hring : (a - b) + ((b - c) + (c - d)) = a - d := by ring
    rw [hring] at hA
    linarith
  have hbound := htri
    (optAverageCost (finiteAdmissibleActions (U := U) (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (νs n))
    ((T : ℝ)⁻¹ * optFiniteHorizonCost (finiteAdmissibleActions (U := U) (r n + 1))
      (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) T (νs n))
    ((T : ℝ)⁻¹ * optFiniteHorizonCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) T μ)
    (optAverageCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) μ)
  rw [abs_sub_comm _ (optAverageCost (finiteAdmissibleActions (U := U) (r n + 1)) _ _ (νs n))]
    at h1
  linarith

/-- **Section 4.1 Theorem 5**: as $N \to \infty$,
$\lim_{N \to \infty} K_\infty^{N,*}(\mu^N) = K_\infty^*(\mu)$ for any $\mu^N \in \mathcal{P}_N(X)$
and $\mu \in \mathcal{P}_1(X)$. -/
theorem tendsto_optAverageCost_finite
    (hLip : LipschitzRegularity f c Kf Kc)
    (μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X)) (μ : TauCeti.WassersteinSpace 1 X) :
    Tendsto (fun n ↦ optAverageCost (finiteAdmissibleActions (U := U) (n + 1))
        (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) (μs n))
      atTop
      (𝓝 (optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) :=
  tendsto_optAverageCost_finite_of_tendsto Pw P0 f hf hLip tendsto_id μs μ

end ValueConvergence

end Papers.arxiv_2309_11744
