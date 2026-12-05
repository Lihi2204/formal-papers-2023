module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu,
   Ming Zheng, Tengfei Liu, Tianyi Zhang, Weiqiang Wang, "Neural Frailty Machine: Beyond
   proportional hazard assumption in neural survival regressions", arXiv:2303.10358 (v1),
   https://arxiv.org/abs/2303.10358. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10358.Defs
public import PaperLib.Probability.EmpiricalProcess.SieveMLE
public import PaperLib.NumericalAnalysis.NeuralNetwork.RectifiedPowerApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Counterexamples for Source Discrepancies

Formalizes genuine-carrier counterexamples on canonical types witnessing the mathematical errata
in the Neural Frailty Machine manuscript:
1. Unsatisfiability of strict open-width `< ε` centered uniform brackets vs. closed-width `≤ ε`
   solvability on the PF Gamma-frailty log-likelihood class.
2. Inability of any time-only function `h : ℝ → ℝ` to approximate a coordinate-dependent smooth
   function `ν₀ ∈ W^{2,∞}_1([0, 1] × [-1, 1])` satisfying `CondParamFN`.
3. Smoothness obstruction showing a two-layer ReLU MLP fails `ContDiffOn ℝ 1` and
   `MemSobolevBall β M` for all `β ≥ 2` and `M : ℝ` on both `[0, 1]` and `[-1, 1]`.
4. Failure of the factor-`2` lower bound `KL(P ‖ Q) ≥ 2 H²(P ‖ Q)` for unscaled squared
   Hellinger distance on mutually absolutely continuous Bernoulli distributions.
5. Distinctness of `IGG(1/2)` (inverse Gaussian) and Gamma (`IGG(0)`) frailty transforms.
6. Lower bound `1 ≤ uniformBracketingNumber Ω ε ℱ` refuting unshifted `C / ε` capacity upper
   bounds at large `ε`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10358

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Strict Centered Brackets and Large-Scale `1 / ε` Capacity Bounds -/

section BracketingCounterexamples

private lemma pfLogLik_gamma_zero_lipschitz :
    let F := gammaFrailtyOn (by norm_num : (0 : ℝ) ≤ 0) 1
    let Ω : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1)) :=
      {p | p.1.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ unitCovariateBox 1}
    ∃ L : ℝ, 0 < L ∧ ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Ω,
      |pfLogLik F (fun _ ↦ 0) (fun _ ↦ 0) θ₁ p -
        pfLogLik F (fun _ ↦ 0) (fun _ ↦ 0) θ₂ p| ≤ L * |θ₁ - θ₂| := by
  intro F Ω
  have hG : CondG F 1 := condG_gammaFrailty (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) one_pos
  obtain ⟨C₁, hC₁, hlipG⟩ := hG.lipschitz_G
  obtain ⟨C₂, hC₂, hliplog⟩ := hG.lipschitz_log_g
  refine ⟨C₁ + C₂ + 1, by linarith, fun θ₁ hθ₁ θ₂ hθ₂ p hp ↦ ?_⟩
  rcases p with ⟨⟨t, b⟩, z⟩
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := hp.1
  have hcum : Real.exp (0 : ℝ) * pfCumBaseHazard (fun _ ↦ 0) t = t := by
    simp [pfCumBaseHazard_def]
  have hG_diff : |F.G θ₁ t - F.G θ₂ t| ≤ C₁ * |θ₁ - θ₂| := by
    simpa [sub_self, abs_zero, add_zero] using hlipG θ₁ hθ₁ θ₂ hθ₂ t ht t ht
  have hlog_diff : |Real.log (F.g θ₁ t) - Real.log (F.g θ₂ t)| ≤ C₂ * |θ₁ - θ₂| := by
    simpa [sub_self, abs_zero, add_zero] using hliplog θ₁ hθ₁ θ₂ hθ₂ t ht t ht
  cases b
  · simp only [pfLogLik_false, hcum, neg_sub_neg]
    rw [abs_sub_comm]
    exact hG_diff.trans (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + C₂ + 1)
      (abs_nonneg _))
  · simp only [pfLogLik_true, hcum, add_zero]
    rw [show (Real.log (F.g θ₁ t) - F.G θ₁ t) - (Real.log (F.g θ₂ t) - F.G θ₂ t) =
      (Real.log (F.g θ₁ t) - Real.log (F.g θ₂ t)) - (F.G θ₁ t - F.G θ₂ t) by ring]
    exact (abs_sub _ _).trans ((add_le_add hlog_diff hG_diff).trans
      ((by ring : C₂ * |θ₁ - θ₂| + C₁ * |θ₁ - θ₂| = (C₁ + C₂) * |θ₁ - θ₂|).le.trans
        (mul_le_mul_of_nonneg_right (by linarith : C₁ + C₂ ≤ C₁ + C₂ + 1) (abs_nonneg _))))

/-- On the nonempty PF observation domain `[0, 1] × Bool × [-1, 1]` and nonempty Gamma frailty
log-likelihood class (`h₀ = 0`, `m₀ = 0`, `θ ∈ [0, 1]`), no finite collection of centered
brackets `[g - ε / 2, g + ε / 2]` satisfies the strict width inequality `u - l < ε`. -/
theorem not_exists_strict_centered_bracket_pfLogLik :
    let F := gammaFrailtyOn (by norm_num : (0 : ℝ) ≤ 0) 1
    let Ω : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1)) :=
      {p | p.1.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ unitCovariateBox 1}
    let ℱ : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {f | ∃ θ ∈ Set.Icc (0 : ℝ) 1, f = pfLogLik F (fun _ ↦ 0) (fun _ ↦ 0) θ}
    Ω.Nonempty ∧ ℱ.Nonempty ∧
      ∀ (ε : ℝ) (G : Finset ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1) → ℝ)),
        ¬ (∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, (g x + ε / 2) - (g x - ε / 2) < ε) := by
  intro F Ω ℱ
  have hΩ : Ω.Nonempty :=
    ⟨((0, true), 0), ⟨⟨le_rfl, zero_le_one⟩, mem_unitCovariateBox_iff.mpr fun _ ↦ by simp⟩⟩
  have hℱ : ℱ.Nonempty := ⟨pfLogLik F (fun _ ↦ 0) (fun _ ↦ 0) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact ⟨hΩ, hℱ, fun ε G ↦
    ProbabilityTheory.not_exists_strict_centered_uniformBracket hΩ hℱ ε G⟩

/-- For every `ε > 0`, the PF Gamma-frailty log-likelihood class admits a finite closed-width
(`≤ ε`) centered uniform bracketing cover on `[0, 1] × Bool × [-1, 1]`. -/
theorem exists_closed_centered_bracket_pfLogLik {ε : ℝ} (hε : 0 < ε) :
    let F := gammaFrailtyOn (by norm_num : (0 : ℝ) ≤ 0) 1
    let Ω : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1)) :=
      {p | p.1.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ unitCovariateBox 1}
    let ℱ : Set ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {f | ∃ θ ∈ Set.Icc (0 : ℝ) 1, f = pfLogLik F (fun _ ↦ 0) (fun _ ↦ 0) θ}
    ∃ G : Finset ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1) → ℝ),
      ProbabilityTheory.IsCenteredUniformBracketingCover Ω ε ℱ G ∧
        ∀ g ∈ G, ∀ x ∈ Ω, (g x + ε / 2) - (g x - ε / 2) ≤ ε := by
  intro F Ω ℱ
  obtain ⟨L, hL, hlip⟩ := pfLogLik_gamma_zero_lipschitz
  have hℱ_img : ℱ = (fun θ ↦ pfLogLik F (fun _ ↦ 0) (fun _ ↦ 0) θ) '' Set.Icc (0 : ℝ) 1 := by
    ext f; simp [ℱ, eq_comm]
  have hlt : ProbabilityTheory.centeredUniformBracketingNumber Ω ε ℱ < ⊤ := by
    rw [ProbabilityTheory.centeredUniformBracketingNumber_eq_internalSupCoveringNumber_half,
      hℱ_img]
    exact (ProbabilityTheory.internalSupCoveringNumber_Icc_le Ω (by norm_num : (0 : ℝ) ≤ 1)
      hL (half_pos hε) hlip).trans_lt (ENat.natCast_lt_top _)
  have hne : {G : Finset ((ℝ × Bool) × EuclideanSpace ℝ (Fin 1) → ℝ) |
      ProbabilityTheory.IsCenteredUniformBracketingCover Ω ε ℱ G}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : ProbabilityTheory.centeredUniformBracketingNumber Ω ε ℱ = ⊤ := by
      rw [ProbabilityTheory.centeredUniformBracketingNumber_def, hemp, Set.image_empty]
      simp
    exact hlt.ne htop
  obtain ⟨G, hG⟩ := hne
  exact ⟨G, hG, fun g _ x _ ↦ by linarith⟩

/-- Every nonempty function class has uniform `ε`-bracketing number at least `1`. -/
theorem one_le_uniformBracketingNumber_nonempty {α : Type*} (Ω : Set α) (ε : ℝ)
    {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) :
    (1 : ℕ∞) ≤ ProbabilityTheory.uniformBracketingNumber Ω ε ℱ :=
  Order.one_le_iff_pos.mpr (ProbabilityTheory.uniformBracketingNumber_pos_iff.mpr hℱ)

/-- For every nonempty function class `ℱ` and every constant `C : ℝ`, taking `ε = max C 1 + 1`
yields `0 < ε`, `C / ε < 1`, and `ENNReal.ofReal (C / ε) < uniformBracketingNumber Ω ε ℱ`,
refuting any unshifted `C / ε` capacity upper bound at large `ε`. -/
theorem not_uniformBracketingNumber_le_div_eps_of_large {α : Type*} (Ω : Set α)
    {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (C : ℝ) :
    let ε := max C 1 + 1
    0 < ε ∧ C / ε < 1 ∧
      ENNReal.ofReal (C / ε) < (ProbabilityTheory.uniformBracketingNumber Ω ε ℱ : ℝ≥0∞) := by
  intro ε
  have h1_le : (1 : ℝ) ≤ max C 1 := le_max_right C 1
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hC_lt : C < ε := lt_of_le_of_lt (le_max_left C 1) (by dsimp [ε]; linarith)
  have hdiv_lt : C / ε < 1 := (div_lt_one hε_pos).mpr hC_lt
  have h1_le_br : (1 : ℝ≥0∞) ≤ (ProbabilityTheory.uniformBracketingNumber Ω ε ℱ : ℝ≥0∞) := by
    simpa using ENat.toENNReal_le.mpr (one_le_uniformBracketingNumber_nonempty Ω ε hℱ)
  exact ⟨hε_pos, hdiv_lt, (ENNReal.ofReal_lt_one.mpr hdiv_lt).trans_le h1_le_br⟩

end BracketingCounterexamples

/-! ### 2. Domain Omission in the FN Sieve Space -/

section DomainOmission

private lemma euclidMultiIndexDeriv_const_eq_zero {d : ℕ} {α : Fin d → ℕ}
    (hα : 1 ≤ ∑ i, α i) (c : ℝ) :
    MeasureTheory.euclidMultiIndexDeriv α (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
  have hex : ∃ j, α j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  obtain ⟨j, hj⟩ := hex
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [MeasureTheory.euclidMultiIndexDeriv_peel j hb contDiff_const]
  have hcoord : MeasureTheory.euclidCoordDeriv j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
    ext y; simp [MeasureTheory.euclidCoordDeriv_apply]
  rw [hcoord]
  have hsmul := MeasureTheory.euclidMultiIndexDeriv_const_smul (Function.update α j b) (0 : ℝ)
    (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) contDiff_const
  simpa using hsmul

/-- The smooth joint function `ν₀(t, z) = z₀` satisfies `CondParamFN 1 1 (Set.Icc 0 1) 2 1 ν₀ 0`
on `[0, 1] × [-1, 1]`, yet every time-only function `h : ℝ → ℝ` suffers uniform approximation
error at least `1` against `ν₀` on `[0, 1] × [-1, 1]`. -/
theorem exists_condParamFN_not_approx_by_timeOnly :
    let ν₀ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p.2.ofLp 0
    CondParamFN 1 1 (Set.Icc 0 1) 2 1 ν₀ 0 ∧
      ∀ h : ℝ → ℝ, ∃ p ∈ jointBox 1 1, 1 ≤ |ν₀ p - h p.1| := by
  intro ν₀
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hjl : jointLift ν₀ = ⇑proj1 := by
    ext y; simp [ν₀, proj1, Fin.tail]
  have hcd : ContDiff ℝ (2 : ℕ) (jointLift ν₀) := by
    rw [hjl]; exact proj1.contDiff
  have hcoord (i : Fin 2) :
      MeasureTheory.euclidCoordDeriv i (jointLift ν₀) =
        fun _ ↦ if (1 : Fin 2) = i then (1 : ℝ) else 0 := by
    ext y
    rw [MeasureTheory.euclidCoordDeriv_apply, hjl, proj1.fderiv]
    simp [proj1]
  have hsob : MeasureTheory.MemSobolevBall 2 1 (jointBoxEuclid 1 1) (jointLift ν₀) := by
    rw [jointBoxEuclid_def]
    refine MeasureTheory.memSobolevBall_of_contDiff zero_le_one
      (MeasureTheory.measurableSet_euclidBox _ _) hcd fun x hx α hα ↦ ?_
    rw [Fin.sum_univ_two] at hα
    have hsum_le : ∑ i, α i ≤ 2 := by rw [Fin.sum_univ_two]; exact hα
    by_cases h0 : α = 0
    · subst h0
      rw [MeasureTheory.euclidMultiIndexDeriv_zero, hjl]
      have hx1 := (MeasureTheory.mem_euclidBox.mp hx) (1 : Fin 2)
      exact abs_le.mpr hx1
    · have hex : ∃ j : Fin 2, α j ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (funext hall)
      obtain ⟨j, hj⟩ := hex
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [MeasureTheory.euclidMultiIndexDeriv_peel j hb (hcd.of_le (by exact_mod_cast hsum_le)),
        hcoord j]
      by_cases hupd : Function.update α j b = 0
      · rw [hupd, MeasureTheory.euclidMultiIndexDeriv_zero]
        split_ifs <;> norm_num
      · have hex2 : 1 ≤ ∑ i, Function.update α j b i := by
          by_contra hlt; push Not at hlt
          have hz : ∑ i, Function.update α j b i = 0 := Nat.lt_one_iff.mp hlt
          exact hupd (funext fun i ↦ Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hz.le))
        rw [euclidMultiIndexDeriv_const_eq_zero hex2, Pi.zero_apply, abs_zero]
        exact zero_le_one
  have hcont : ContinuousOn ν₀ (jointBox 1 1) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).continuousOn
  refine ⟨⟨zero_lt_one, Nat.zero_lt_two, zero_le_one, ⟨le_rfl, zero_le_one⟩, hsob, hcont⟩,
    fun h ↦ ?_⟩
  let zPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let zNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have hpPos : ((0 : ℝ), zPos) ∈ jointBox 1 1 :=
    mem_jointBox_iff.mpr
      ⟨⟨le_rfl, zero_le_one⟩, mem_unitCovariateBox_iff.mpr fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
  have hpNeg : ((0 : ℝ), zNeg) ∈ jointBox 1 1 :=
    mem_jointBox_iff.mpr
      ⟨⟨le_rfl, zero_le_one⟩, mem_unitCovariateBox_iff.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
  by_cases hle : 1 ≤ |(1 : ℝ) - h 0|
  · exact ⟨((0 : ℝ), zPos), hpPos, by simpa [ν₀, zPos] using hle⟩
  · refine ⟨((0 : ℝ), zNeg), hpNeg, ?_⟩
    simp only [ν₀, zNeg]
    have htri : (2 : ℝ) ≤ |1 - h 0| + |-1 - h 0| := by
      have heq : (2 : ℝ) = |(1 - h 0) - (-1 - h 0)| := by norm_num
      rw [heq]; exact abs_sub _ _
    linarith

end DomainOmission

/-! ### 3. ReLU Smoothness Obstruction for `β ≥ 2` -/

section ReluSmoothnessObstruction

/-- A two-layer ReLU `ANN` realizing `x ↦ max 0 (x₀ - 1 / 2)` on `ℝ¹` fails `ContDiffOn ℝ 1`
and fails `MemSobolevBall β M (timeInterval 1)` for every `β ≥ 2` and `M : ℝ`. -/
theorem relu_mlp_not_memSobolevBall_two_timeInterval :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.HasPosDims ∧ Φ.length = 2 ∧ Φ.paramCount = 4 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        Φ.realizeEuclidScalar NeuralNetwork.relu hin hout x = max 0 (x.ofLp 0 - 1 / 2)) ∧
      (∀ β : ℕ, 2 ≤ β → ∀ M : ℝ,
        ¬ MeasureTheory.MemSobolevBall β M (timeInterval 1)
          (Φ.realizeEuclidScalar NeuralNetwork.relu hin hout)) ∧
      ¬ ContDiffOn ℝ 1 (Φ.realizeEuclidScalar NeuralNetwork.relu hin hout) (timeInterval 1) := by
  obtain ⟨Φ, hin, hout, hpos, hlen, hcnt, hreal, hnotcd⟩ :=
    NeuralNetwork.exists_ann_relu_not_contDiffOn_one (d := 1) le_rfl
      (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hreal_max : ∀ x : EuclideanSpace ℝ (Fin 1),
      Φ.realizeEuclidScalar NeuralNetwork.relu hin hout x = max 0 (x.ofLp 0 - 1 / 2) := fun x ↦ by
    rw [hreal x, NeuralNetwork.relu_def, max_comm]; simp
  have hfun : Φ.realizeEuclidScalar NeuralNetwork.relu hin hout =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (x.ofLp 0 - 1 / 2) := funext hreal_max
  refine ⟨Φ, hin, hout, hpos, hlen, by simpa using hcnt, hreal_max, fun β hβ M hmem ↦ ?_, ?_⟩
  · have h2 := hmem.mono_order hβ
    rw [hfun, timeInterval_def] at h2
    exact MeasureTheory.not_memSobolevBall_two_max_sub
      (a := fun _ ↦ 0) (b := fun _ ↦ 1) (c := 1 / 2) (by norm_num) (by norm_num) M h2
  · simpa [timeInterval_def, MeasureTheory.euclidBox_def] using hnotcd

/-- A two-layer ReLU `ANN` realizing `x ↦ max 0 (x₀ - 1 / 2)` on `ℝ¹` fails `ContDiffOn ℝ 1`
and fails `MemSobolevBall β M (unitCovariateBox 1)` for every `β ≥ 2` and `M : ℝ`. -/
theorem relu_mlp_not_memSobolevBall_two_unitBox :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.HasPosDims ∧ Φ.length = 2 ∧ Φ.paramCount = 4 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        Φ.realizeEuclidScalar NeuralNetwork.relu hin hout x = max 0 (x.ofLp 0 - 1 / 2)) ∧
      (∀ β : ℕ, 2 ≤ β → ∀ M : ℝ,
        ¬ MeasureTheory.MemSobolevBall β M (unitCovariateBox 1)
          (Φ.realizeEuclidScalar NeuralNetwork.relu hin hout)) ∧
      ¬ ContDiffOn ℝ 1 (Φ.realizeEuclidScalar NeuralNetwork.relu hin hout)
        (unitCovariateBox 1) := by
  obtain ⟨Φ, hin, hout, hpos, hlen, hcnt, hreal, _, hnotcd⟩ :=
    relu_mlp_not_memSobolevBall_two_timeInterval
  have hfun : Φ.realizeEuclidScalar NeuralNetwork.relu hin hout =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ max 0 (x.ofLp 0 - 1 / 2) := funext hreal
  have hsub : timeInterval 1 ⊆ unitCovariateBox 1 := fun x hx ↦
    mem_unitCovariateBox_iff.mpr fun i ↦ by
      rcases Fin.eq_zero i with rfl
      have hx0 := mem_timeInterval_iff.mp hx
      exact ⟨by linarith [hx0.1], hx0.2⟩
  refine ⟨Φ, hin, hout, hpos, hlen, hcnt, hreal, fun β hβ M hmem ↦ ?_,
    fun hcd ↦ hnotcd (hcd.mono hsub)⟩
  have h2 := hmem.mono_order hβ
  rw [hfun, unitCovariateBox_def] at h2
  exact MeasureTheory.not_memSobolevBall_two_max_sub
    (a := fun _ ↦ -1) (b := fun _ ↦ 1) (c := 1 / 2) (by norm_num) (by norm_num) M h2

end ReluSmoothnessObstruction

/-! ### 4. KL–Hellinger Factor-2 Constant Failure -/

section KLHellingerCounterexample

/-- For unscaled squared Hellinger distance `H²(P ‖ Q) = ∫ (√dP - √dQ)²`, the factor-2 lower
bound `KL(P ‖ Q) ≥ 2 H²(P ‖ Q)` fails even for mutually absolutely continuous Bernoulli
probability measures `P = Bernoulli(1/100)` and `Q = Bernoulli(1/2)` on `Bool`. -/
theorem exists_prob_klDiv_lt_two_mul_hellingerSq :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ InformationTheory.klDiv μ ν ≠ ∞ ∧
      (InformationTheory.klDiv μ ν).toReal < 2 * InformationTheory.hellingerSq μ ν := by
  let p : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let ν : Measure Bool := ProbabilityTheory.bernoulliMeasure true false q
  have hμ_pos : ∀ b : Bool, μ {b} ≠ 0 := by
    rintro (_ | _)
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
        (measurableSet_singleton false) (by simp) rfl, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change 1 - (1 / 100 : ℝ) ≠ 0; norm_num
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
        (measurableSet_singleton true) rfl (by simp), ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change (1 / 100 : ℝ) ≠ 0; norm_num
  have hν_pos : ∀ b : Bool, ν {b} ≠ 0 := by
    rintro (_ | _)
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem q
        (measurableSet_singleton false) (by simp) rfl, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change 1 - (1 / 2 : ℝ) ≠ 0; norm_num
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem q
        (measurableSet_singleton true) rfl (by simp), ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change (1 / 2 : ℝ) ≠ 0; norm_num
  have hμν : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_pos
  have hνμ : ν ≪ μ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hμ_pos
  have hkl_eq : InformationTheory.klDiv μ ν = ENNReal.ofReal
      ((1 / 100 : ℝ) * Real.log ((1 / 100) / (1 / 2)) +
        (1 - 1 / 100) * Real.log ((1 - 1 / 100) / (1 - 1 / 2))) := by
    simpa [p, q, μ, ν, InformationTheory.binaryKL_def] using
      InformationTheory.binaryKL_of_pos_of_lt_one p (q := q) (by norm_num [q]) (by norm_num [q])
  have hkl_fin : InformationTheory.klDiv μ ν ≠ ∞ := by rw [hkl_eq]; exact ENNReal.ofReal_ne_top
  let L : ℝ := (1 / 100 : ℝ) * Real.log ((1 / 100) / (1 / 2)) +
    (1 - 1 / 100) * Real.log ((1 - 1 / 100) / (1 - 1 / 2))
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hL_lt : L < 7 / 10 := by
    have h1 : (1 / 100 : ℝ) * Real.log ((1 / 100) / (1 / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (by norm_num) (by norm_num))
    have h2 : Real.log ((1 - 1 / 100 : ℝ) / (1 - 1 / 2)) ≤ Real.log 2 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (1 - 1 / 100 : ℝ) * Real.log ((1 - 1 / 100) / (1 - 1 / 2)) ≤ Real.log 2 :=
      (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by nlinarith)
    dsimp [L]; linarith
  have hkl_lt : (InformationTheory.klDiv μ ν).toReal < 7 / 10 := by
    rw [hkl_eq, ENNReal.toReal_ofReal']
    exact max_lt hL_lt (by norm_num)
  have hμc : μ ≪ Measure.count :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by simp
  have hνc : ν ≪ Measure.count :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by simp
  have haff_eq : InformationTheory.hellingerAffinity μ ν =
      √((1 / 100 : ℝ) * (1 / 2)) + √((99 / 100 : ℝ) * (1 / 2)) := by
    rw [InformationTheory.hellingerAffinity_eq_integral_of_ac hμc hνc,
      MeasureTheory.integral_count, Fintype.sum_bool]
    have hrn (ρ : Measure Bool) [IsFiniteMeasure ρ] (b : Bool) :
        (ρ.rnDeriv Measure.count b).toReal = ρ.real {b} := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp), Measure.count_singleton,
        div_one, Measure.real_def]
    rw [hrn μ true, hrn μ false, hrn ν true, hrn ν false,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
        (measurableSet_singleton true) rfl (by simp),
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
        (measurableSet_singleton false) (by simp) rfl,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem q
        (measurableSet_singleton true) rfl (by simp),
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem q
        (measurableSet_singleton false) (by simp) rfl]
    norm_num [p, q]
  have hsqrt_half_lt : √(1 / 2 : ℝ) < 3 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have haff_lt : InformationTheory.hellingerAffinity μ ν < 33 / 40 := by
    have hterm1 : √((1 / 100 : ℝ) * (1 / 2)) = (1 / 10 : ℝ) * √(1 / 2) := by
      rw [show (1 / 100 : ℝ) * (1 / 2) = (1 / 10) ^ 2 * (1 / 2) by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hterm2 : √((99 / 100 : ℝ) * (1 / 2)) ≤ √(1 / 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rw [haff_eq, hterm1]
    linarith
  have hhell_gt : 7 / 20 < InformationTheory.hellingerSq μ ν := by
    rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
    linarith
  exact ⟨μ, ν, inferInstance, inferInstance, hμν, hνμ, hkl_fin, by linarith⟩

end KLHellingerCounterexample

/-! ### 5. `IGG(1/2)` vs. Gamma Frailty Non-Equivalence -/

section FrailtyCounterexample

/-- `IGG(1/2)` is the inverse Gaussian frailty transform `(√(1 + 2 θ x) - 1) / θ` and is not
equal to Gamma frailty (`IGG(0)`): at `(θ, x) = (1, 1)`, `√3 - 1 ≠ log 2`. -/
theorem iggFrailty_half_ne_gammaFrailty :
    (iggFrailty (1 / 2) ⟨by norm_num, by norm_num⟩).G 1 1 ≠ gammaFrailty.G 1 1 := by
  simp only [iggFrailty_half, gammaFrailty_G, one_ne_zero, ↓reduceIte]
  have hsqrt : (1.72 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrpow : (1 + 2 * (1 : ℝ) * 1) ^ (1 / 2 : ℝ) = Real.sqrt 3 := by
    rw [show (1 + 2 * (1 : ℝ) * 1) = 3 by norm_num, Real.sqrt_eq_rpow]
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [hrpow]
  norm_num
  linarith

end FrailtyCounterexample

end Papers.arxiv_2303_10358
