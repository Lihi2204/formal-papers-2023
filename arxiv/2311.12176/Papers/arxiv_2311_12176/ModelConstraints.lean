module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_12176.Model

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Problem Formulations (P1), (P2), Detection Remarks, and Illustrative Tables

This module formalizes the admissibility constraints, error probabilities, exponents, operational
detection bounds (Remarks 1 and 2), and concrete illustrative examples (Tables 1–3) of Sections 3
and 4 of Chang–Bloch (`arXiv:2311.12176v1`).

## Main declarations

* `Papers.«arxiv-2311.12176».timeBudgetOk`, `Papers.«arxiv-2311.12176».covertnessP1`,
  `Papers.«arxiv-2311.12176».AdmPolicyP1`, `Papers.«arxiv-2311.12176».errProbP1`,
  `Papers.«arxiv-2311.12176».exponentP1`, `Papers.«arxiv-2311.12176».optExponentP1`:
  problem `(P1)` covert active hypothesis testing constraints, error probability, and exponent.
* `Papers.«arxiv-2311.12176».GaussianBandit`, `Papers.«arxiv-2311.12176».bestArmSet`,
  `Papers.«arxiv-2311.12176».altBandits`, `Papers.«arxiv-2311.12176».tauSup`,
  `Papers.«arxiv-2311.12176».errProbP2`, `Papers.«arxiv-2311.12176».AdmPolicyP2`,
  `Papers.«arxiv-2311.12176».exponentP2`, `Papers.«arxiv-2311.12176».optExponentP2`:
  problem `(P2)` unit-variance Gaussian bandit model, alternative bandits, quantile stopping time,
  covertness constraint, and error exponent.
* `Papers.«arxiv-2311.12176».truncPolicy`, `Papers.«arxiv-2311.12176».willieErrorSum_ge_of_le`,
  `Papers.«arxiv-2311.12176».willieErrorSum_ge_of_gt`,
  `Papers.«arxiv-2311.12176».remark1_asymptotic`,
  `Papers.«arxiv-2311.12176».remark2_asymptotic`: operational lower bounds on Willie's sum of
  miss-detection and false-alarm probabilities (Remarks 1 and 2).
* `Papers.«arxiv-2311.12176».bernoulliTable1`, `Papers.«arxiv-2311.12176».bernoulliTable2`,
  `Papers.«arxiv-2311.12176».gaussianTable3`: illustrative examples from Tables 1–3.

## Source correspondence

* `\label{sec:model}` (`(127)–(279)`): `(P1)`/`(P2)` constraints, `Remark 1`, `Remark 2`,
  `Remark 3`.
* `\label{sec:main_results}` (`Tables 1–3`): concrete Bernoulli and Gaussian bandit instances.
-/

@[expose] public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section ProblemP1

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [Fintype Θ] [Nonempty Θ]
  [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Θ]

/-- Asymptotic probabilistic time-budget constraint `(127)` for `(P1)`:
`lim_{n→∞} max_{θ ∈ Θ} P_{𝒱_θ, π_n}(τ > n) = 0`, expressed via `n < stopTime` (`n ≤ stopIdx`). -/
def timeBudgetOk (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] : Prop :=
  ∀ θ : Θ, Tendsto
    (fun n : ℕ ↦ (trajLaw (π n) (ν θ) (q θ)).real {ω | (n : WithTop ℕ) < (π n).stopTime ω})
    atTop (𝓝 0)

omit [Fintype Θ] [Nonempty Θ] in
lemma timeBudgetOk_def (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] :
    timeBudgetOk π ν q ↔
      ∀ θ : Θ, Tendsto
        (fun n : ℕ ↦ (trajLaw (π n) (ν θ) (q θ)).real {ω | (n : WithTop ℕ) < (π n).stopTime ω})
        atTop (𝓝 0) :=
  Iff.rfl

/-- Asymptotic covertness constraint `(134)` for `(P1)`:
`limsup_{n→∞} klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n) ≤ ENNReal.ofReal η`
for all `θ ∈ Θ`. -/
def covertnessP1 (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η : ℝ) : Prop :=
  ∀ θ : Θ,
    Filter.limsup
      (fun n : ℕ ↦ klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n))
      atTop ≤ ENNReal.ofReal η

omit [Fintype Θ] [Nonempty Θ] in
lemma covertnessP1_def (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η : ℝ) :
    covertnessP1 π ν q η ↔
      ∀ θ : Θ,
        Filter.limsup
          (fun n : ℕ ↦ klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n))
          atTop ≤ ENNReal.ofReal η :=
  Iff.rfl

/-- Admissibility class `Λ₁(η)` of policy families `(π n)` satisfying `(127)` and `(134)`. -/
def AdmPolicyP1 (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η : ℝ) (π : ℕ → Policy K 𝒴 Θ) : Prop :=
  timeBudgetOk π ν q ∧ covertnessP1 π ν q η

omit [Fintype Θ] [Nonempty Θ] in
lemma AdmPolicyP1_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η : ℝ) (π : ℕ → Policy K 𝒴 Θ) :
    AdmPolicyP1 ν q η π ↔ timeBudgetOk π ν q ∧ covertnessP1 π ν q η :=
  Iff.rfl

/-- Error probability `P_{err,1}^{(n)}(π)` at horizon `n` in `(183)`. An unstopped trajectory
(`stopIdx = ⊤`) counts as an error. -/
noncomputable def errProbP1 (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun θ : Θ ↦
    (trajLaw (π n) (ν θ) (q θ)).real
      {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ θ}

lemma errProbP1_def (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (n : ℕ) :
    errProbP1 π ν q n =
      Finset.univ.sup' Finset.univ_nonempty fun θ : Θ ↦
        (trajLaw (π n) (ν θ) (q θ)).real
          {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ θ} :=
  rfl

lemma errProbP1_nonneg (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] (n : ℕ) :
    0 ≤ errProbP1 π ν q n := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  exact le_trans measureReal_nonneg (Finset.le_sup' (fun θ : Θ ↦
    (trajLaw (π n) (ν θ) (q θ)).real
      {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ θ}) (Finset.mem_univ θ₀))

lemma errProbP1_le_one (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] (n : ℕ) :
    errProbP1 π ν q n ≤ 1 := by
  refine Finset.sup'_le _ _ fun θ _ ↦ ?_
  exact measureReal_le_one

/-- Error exponent `γ₁(π) = liminf_{n→∞} (-log P_{err,1}^{(n)}(π)) / √n` in `(187)`, mapped to
`EReal` so zero error probability yields `⊤` without `Real.log 0 = 0` junk. -/
noncomputable def exponentP1 (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] : EReal :=
  Filter.liminf
    (fun n : ℕ ↦
      if errProbP1 π ν q n = 0 then (⊤ : EReal)
      else ((-Real.log (errProbP1 π ν q n) / Real.sqrt n : ℝ) : EReal))
    atTop

lemma exponentP1_def (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] :
    exponentP1 π ν q =
      Filter.liminf
        (fun n : ℕ ↦
          if errProbP1 π ν q n = 0 then (⊤ : EReal)
          else ((-Real.log (errProbP1 π ν q n) / Real.sqrt n : ℝ) : EReal))
        atTop :=
  rfl

lemma exponentP1_nonneg (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)] :
    0 ≤ exponentP1 π ν q := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  split_ifs with h0
  · exact le_top
  · have hpos : 0 < errProbP1 π ν q n :=
      lt_of_le_of_ne (errProbP1_nonneg π ν q n) (Ne.symm h0)
    have hlog : Real.log (errProbP1 π ν q n) ≤ 0 :=
      Real.log_nonpos hpos.le (errProbP1_le_one π ν q n)
    exact EReal.coe_nonneg.mpr (div_nonneg (neg_nonneg.mpr hlog) (Real.sqrt_nonneg n))

/-- Achievability in `(P1)` (Definition 1, `(190)`): `r` is achievable with `η`-covertness if
there exists `π ∈ Λ₁(η)` with `γ₁(π) > r`. -/
def IsAchievableP1 (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η r : ℝ) : Prop :=
  ∃ π : ℕ → Policy K 𝒴 Θ, AdmPolicyP1 ν q η π ∧ (r : EReal) < exponentP1 π ν q

lemma IsAchievableP1_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η r : ℝ) :
    IsAchievableP1 ν q η r ↔
      ∃ π : ℕ → Policy K 𝒴 Θ, AdmPolicyP1 ν q η π ∧ (r : EReal) < exponentP1 π ν q :=
  Iff.rfl

/-- Optimal exponent `γ₁* = sup_{π ∈ Λ₁(η)} γ₁(π)` in `(195)`. -/
noncomputable def optExponentP1 (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η : ℝ) : EReal :=
  ⨆ (π : ℕ → Policy K 𝒴 Θ) (_ : AdmPolicyP1 ν q η π), exponentP1 π ν q

lemma optExponentP1_def (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (η : ℝ) :
    optExponentP1 ν q η =
      ⨆ (π : ℕ → Policy K 𝒴 Θ) (_ : AdmPolicyP1 ν q η π), exponentP1 π ν q :=
  rfl

end ProblemP1

section ProblemP2

/-- Unit-variance Gaussian stochastic bandit machine `𝒱 ∈ ℰ_𝒩` with null arm `0` having known
mean `0` (`(105)`). -/
@[ext]
structure GaussianBandit (K : ℕ) where
  /-- Mean vector `μ(ν_x)` for arms `x ∈ Fin (K + 1)`. -/
  mean : Fin (K + 1) → ℝ
  /-- Null arm `0` has mean `0`. -/
  mean_zero : mean 0 = 0

namespace GaussianBandit

/-- Observation law `ν_x = 𝒩(μ(ν_x), 1)` of arm `x` under `𝒱`. -/
noncomputable def armLaw {K : ℕ} (V : GaussianBandit K) (x : Fin (K + 1)) : Measure ℝ :=
  gaussianReal (V.mean x) 1

lemma armLaw_def {K : ℕ} (V : GaussianBandit K) (x : Fin (K + 1)) :
    V.armLaw x = gaussianReal (V.mean x) 1 :=
  rfl

instance instIsProbabilityMeasureArmLaw {K : ℕ} (V : GaussianBandit K) (x : Fin (K + 1)) :
    IsProbabilityMeasure (V.armLaw x) := by
  unfold armLaw; infer_instance

/-- Infinity distance `‖𝒱 - 𝒱'‖_∞ = max_x |μ(ν_x) - μ(ν'_x)|` on Gaussian bandits (`(426)`). -/
noncomputable def infDist {K : ℕ} (V₁ V₂ : GaussianBandit K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : Fin (K + 1) ↦ |V₁.mean x - V₂.mean x|

lemma infDist_def {K : ℕ} (V₁ V₂ : GaussianBandit K) :
    V₁.infDist V₂ =
      Finset.univ.sup' Finset.univ_nonempty fun x : Fin (K + 1) ↦ |V₁.mean x - V₂.mean x| :=
  rfl

lemma abs_sub_le_infDist {K : ℕ} (V₁ V₂ : GaussianBandit K) (x : Fin (K + 1)) :
    |V₁.mean x - V₂.mean x| ≤ V₁.infDist V₂ :=
  Finset.le_sup' (fun y ↦ |V₁.mean y - V₂.mean y|) (Finset.mem_univ x)

end GaussianBandit

/-- Set of optimal arms `x*(𝒱) = argmax_{x ∈ Fin (K + 1)} μ(ν_x)` (`(99)`, `(370)`). -/
def bestArmSet {K : ℕ} (V : GaussianBandit K) : Set (Fin (K + 1)) :=
  {x | ∀ y : Fin (K + 1), V.mean y ≤ V.mean x}

lemma bestArmSet_def {K : ℕ} (V : GaussianBandit K) :
    bestArmSet V = {x | ∀ y : Fin (K + 1), V.mean y ≤ V.mean x} :=
  rfl

lemma bestArmSet_nonempty {K : ℕ} (V : GaussianBandit K) : (bestArmSet V).Nonempty := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ V.mean Finset.univ_nonempty
  exact ⟨x, fun y ↦ hx y (Finset.mem_univ y)⟩

/-- Alternative bandit set `ℰ_Alt(𝒱) = {𝒱' ∈ ℰ_𝒩 | x*(𝒱) ∩ x*(𝒱') = ∅}` (`(370)`). -/
def altBandits {K : ℕ} (V : GaussianBandit K) : Set (GaussianBandit K) :=
  {V' | Disjoint (bestArmSet V) (bestArmSet V')}

lemma altBandits_def {K : ℕ} (V : GaussianBandit K) :
    altBandits V = {V' | Disjoint (bestArmSet V) (bestArmSet V')} :=
  rfl

variable {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Identification error probability `P_{err,2}(π) = P_{𝒱, π}(τ = ∞ ∨ ψ(Y^τ, X^τ) ∉ x*(𝒱))`
(`(204)`). -/
noncomputable def errProbP2 (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] : ℝ :=
  (trajLaw π V.armLaw q).real {ω | π.stopIdx ω = ⊤ ∨ π.terminalDecision ω ∉ bestArmSet V}

lemma errProbP2_def (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    errProbP2 π V q =
      (trajLaw π V.armLaw q).real {ω | π.stopIdx ω = ⊤ ∨ π.terminalDecision ω ∉ bestArmSet V} :=
  rfl

lemma errProbP2_nonneg (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    0 ≤ errProbP2 π V q :=
  measureReal_nonneg

lemma errProbP2_le_one (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    errProbP2 π V q ≤ 1 :=
  measureReal_le_one

/-- Confidence constraint `(208)` on a `δ`-indexed policy family: `P_{err,2}^{(δ)}(π δ) ≤ δ`. -/
def confidenceOk (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] : Prop :=
  ∀ δ : ℝ, 0 < δ → errProbP2 (π δ) V q ≤ δ

lemma confidenceOk_def (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    confidenceOk π V q ↔ ∀ δ : ℝ, 0 < δ → errProbP2 (π δ) V q ≤ δ :=
  Iff.rfl

/-- Quantile stopping time `τ_{sup}^{(δ)} = inf {a ∈ ℕ | P_{𝒱, π}(τ > a) < κ}` (`(213)`). -/
noncomputable def tauSup (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (κ : ℝ) : ℕ :=
  sInf {a : ℕ | (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} < κ}

lemma tauSup_def (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (κ : ℝ) :
    tauSup π V q κ =
      sInf {a : ℕ | (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} < κ} :=
  rfl

lemma tauSup_spec (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] {κ : ℝ}
    (hne : ∃ a : ℕ,
      (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} < κ) :
    (trajLaw π V.armLaw q).real
      {ω | (tauSup π V q κ : WithTop ℕ) < π.stopTime ω} < κ := by
  unfold tauSup
  exact Nat.sInf_mem (s := {a : ℕ |
    (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} < κ}) hne

lemma le_tauSup_iff {π : Policy K ℝ (Fin (K + 1))} {V : GaussianBandit K}
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)] {κ : ℝ}
    {m : ℕ}
    (hm : κ ≤ (trajLaw π V.armLaw q).real {ω | (m : WithTop ℕ) < π.stopTime ω})
    (hne : ∃ a : ℕ,
      (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} < κ) :
    m < tauSup π V q κ := by
  by_contra! hle
  have hts := tauSup_spec π V q hne
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | (m : WithTop ℕ) < π.stopTime ω} ⊆
      {ω : ℕ → StepCoord K ℝ 𝒵 | (tauSup π V q κ : WithTop ℕ) < π.stopTime ω} := by
    intro ω hω
    change (tauSup π V q κ : WithTop ℕ) < π.stopTime ω
    change (m : WithTop ℕ) < π.stopTime ω at hω
    exact lt_of_le_of_lt ((Nat.cast_le (α := WithTop ℕ)).mpr hle) hω
  linarith [measureReal_mono (μ := trajLaw π V.armLaw q) hsub]

/-- Covertness constraint `(218)` for `(P2)`:
`limsup_{δ→0+} klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ)) (nullProdZ (q 0) ...) ≤ η`. -/
def covertnessP2 (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (η κ : ℝ) : Prop :=
  Filter.limsup
    (fun δ : ℝ ↦
      klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
        (nullProdZ (q 0) (tauSup (π δ) V q κ)))
    (𝓝[>] 0) ≤ ENNReal.ofReal η

lemma covertnessP2_def (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (η κ : ℝ) :
    covertnessP2 π V q η κ ↔
      Filter.limsup
        (fun δ : ℝ ↦
          klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
            (nullProdZ (q 0) (tauSup (π δ) V q κ)))
        (𝓝[>] 0) ≤ ENNReal.ofReal η :=
  Iff.rfl

/-- Admissibility class `Λ₂(η, κ)` of policy families `(π δ)` in `(P2)` (`(262)`). -/
def AdmPolicyP2 (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (η κ : ℝ)
    (π : ℝ → Policy K ℝ (Fin (K + 1))) : Prop :=
  confidenceOk π V q ∧ covertnessP2 π V q η κ

lemma AdmPolicyP2_def (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (η κ : ℝ)
    (π : ℝ → Policy K ℝ (Fin (K + 1))) :
    AdmPolicyP2 V q η κ π ↔ confidenceOk π V q ∧ covertnessP2 π V q η κ :=
  Iff.rfl

/-- Error exponent `γ₂(π) = liminf_{δ→0+} (-log δ) / √(τ_{sup}^{(δ)})` in `(265)`. -/
noncomputable def exponentP2 (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (κ : ℝ) : EReal :=
  Filter.liminf
    (fun δ : ℝ ↦
      if tauSup (π δ) V q κ = 0 then (⊤ : EReal)
      else ((-Real.log δ / Real.sqrt (tauSup (π δ) V q κ) : ℝ) : EReal))
    (𝓝[>] 0)

lemma exponentP2_def (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] (κ : ℝ) :
    exponentP2 π V q κ =
      Filter.liminf
        (fun δ : ℝ ↦
          if tauSup (π δ) V q κ = 0 then (⊤ : EReal)
          else ((-Real.log δ / Real.sqrt (tauSup (π δ) V q κ) : ℝ) : EReal))
        (𝓝[>] 0) :=
  rfl

/-- Achievability in `(P2)` (Definition 2, `(268)`). -/
def IsAchievableP2 (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (η κ r : ℝ) : Prop :=
  ∃ π : ℝ → Policy K ℝ (Fin (K + 1)), AdmPolicyP2 V q η κ π ∧ (r : EReal) < exponentP2 π V q κ

lemma IsAchievableP2_def (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (η κ r : ℝ) :
    IsAchievableP2 V q η κ r ↔
      ∃ π : ℝ → Policy K ℝ (Fin (K + 1)),
        AdmPolicyP2 V q η κ π ∧ (r : EReal) < exponentP2 π V q κ :=
  Iff.rfl

/-- Optimal exponent `γ₂* = sup_{π ∈ Λ₂(η, κ)} γ₂(π)` in `(273)`. -/
noncomputable def optExponentP2 (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (η κ : ℝ) : EReal :=
  ⨆ (π : ℝ → Policy K ℝ (Fin (K + 1))) (_ : AdmPolicyP2 V q η κ π), exponentP2 π V q κ

lemma optExponentP2_def (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] (η κ : ℝ) :
    optExponentP2 V q η κ =
      ⨆ (π : ℝ → Policy K ℝ (Fin (K + 1))) (_ : AdmPolicyP2 V q η κ π), exponentP2 π V q κ :=
  rfl

end ProblemP2

section DetectionRemarks

variable {K : ℕ} {𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
  [MeasurableSpace Dec]

/-- Policy agreeing with `π` through the first `n` rounds (`0, ..., n - 1`) and forced to stop
at round `n - 1` (or `nullPolicy` at `n = 0`), corresponding to `\check{P}_{Z^k}` in Remarks 1
and 2. -/
noncomputable def truncPolicy (π : Policy K 𝒴 Dec) (n : ℕ) : Policy K 𝒴 Dec where
  initCtrl := if n = 0 then Measure.dirac 0 else π.initCtrl
  initCtrl_isProb := by split_ifs <;> infer_instance
  ctrlStep m := if m + 1 < n then π.ctrlStep m else Kernel.const _ (Measure.dirac 0)
  ctrlStep_isMarkov m := by split_ifs <;> infer_instance
  stopRule m h := if m + 1 < n then π.stopRule m h else true
  stopRule_measurable m := by
    split_ifs
    · exact π.stopRule_measurable m
    · exact measurable_const
  decision := π.decision
  decision_measurable := π.decision_measurable

@[simp]
lemma truncPolicy_initCtrl (π : Policy K 𝒴 Dec) (n : ℕ) :
    (truncPolicy π n).initCtrl = if n = 0 then Measure.dirac 0 else π.initCtrl :=
  rfl

@[simp]
lemma truncPolicy_ctrlStep (π : Policy K 𝒴 Dec) (n m : ℕ) :
    (truncPolicy π n).ctrlStep m =
      if m + 1 < n then π.ctrlStep m else Kernel.const _ (Measure.dirac 0) :=
  rfl

@[simp]
lemma truncPolicy_stopRule (π : Policy K 𝒴 Dec) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    (truncPolicy π n).stopRule m h = if m + 1 < n then π.stopRule m h else true :=
  rfl

@[simp]
lemma truncPolicy_decision (π : Policy K 𝒴 Dec) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    (truncPolicy π n).decision m h = π.decision m h :=
  rfl

lemma hasStopped_truncPolicy_of_lt (π : Policy K 𝒴 Dec) {n m : ℕ} (hm : m + 1 < n)
    (h : Iic m → Fin (K + 1) × 𝒴) :
    (truncPolicy π n).hasStopped m h = π.hasStopped m h := by
  have heq : ∀ k (hk : k ≤ m),
      (truncPolicy π n).stopRule k (restrictPrefix hk h) =
        π.stopRule k (restrictPrefix hk h) := fun k hk ↦ by
    have hkn : k + 1 < n := lt_of_le_of_lt (Nat.succ_le_succ hk) hm
    simp [truncPolicy, hkn]
  cases hb : π.hasStopped m h with
  | true =>
    rw [Policy.hasStopped_eq_true_iff] at hb ⊢
    obtain ⟨k, hk, hst⟩ := hb
    exact ⟨k, hk, by rw [heq k hk]; exact hst⟩
  | false =>
    rw [Bool.eq_false_iff, ne_eq, Policy.hasStopped_eq_true_iff] at hb ⊢
    rintro ⟨k, hk, hst⟩
    exact hb ⟨k, hk, by rw [← heq k hk]; exact hst⟩

lemma hasStopped_truncPolicy_of_ge (π : Policy K 𝒴 Dec) {n m : ℕ} (hm : n ≤ m + 1)
    (h : Iic m → Fin (K + 1) × 𝒴) :
    (truncPolicy π n).hasStopped m h = true := by
  rw [Policy.hasStopped_eq_true_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨m, le_rfl, by simp [truncPolicy]⟩
  · have hle : n - 1 ≤ m := by omega
    refine ⟨n - 1, hle, ?_⟩
    have hlt : ¬ (n - 1 + 1 < n) := by omega
    simp [truncPolicy, hlt]

lemma effectiveCtrl_truncPolicy_of_ge (π : Policy K 𝒴 Dec) {n m : ℕ} (hm : n ≤ m + 1)
    (h : Iic m → Fin (K + 1) × 𝒴) :
    (truncPolicy π n).effectiveCtrl m h = Measure.dirac 0 :=
  (truncPolicy π n).effectiveCtrl_apply_of_hasStopped (hasStopped_truncPolicy_of_ge π hm h)

lemma stepKernel_truncPolicy_of_lt (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {n m : ℕ} (hm : m + 1 < n) :
    stepKernel (truncPolicy π n) ν q m = stepKernel π ν q m := by
  ext1 h
  have heff : (truncPolicy π n).effectiveCtrl m (alicePrefix m h) =
      π.effectiveCtrl m (alicePrefix m h) := by
    have hst : (truncPolicy π n).hasStopped m (alicePrefix m h) =
        π.hasStopped m (alicePrefix m h) := hasStopped_truncPolicy_of_lt π hm _
    cases hb : π.hasStopped m (alicePrefix m h)
    · have htr : (truncPolicy π n).hasStopped m (alicePrefix m h) = false := hst.trans hb
      rw [(truncPolicy π n).effectiveCtrl_apply_of_not_hasStopped htr,
        π.effectiveCtrl_apply_of_not_hasStopped hb]
      simp [truncPolicy, hm]
    · have htr : (truncPolicy π n).hasStopped m (alicePrefix m h) = true := hst.trans hb
      rw [(truncPolicy π n).effectiveCtrl_apply_of_hasStopped htr,
        π.effectiveCtrl_apply_of_hasStopped hb]
  ext s hs
  rw [stepKernel_def, stepKernel_def, Kernel.compProd_apply hs, Kernel.compProd_apply hs,
    Kernel.comap_apply, Kernel.comap_apply, heff]

lemma map_frestrictLe_trajLaw_truncPolicy_eq (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {n m : ℕ} (hm : m < n) :
    (trajLaw (truncPolicy π n) ν q).map (frestrictLe m) =
      (trajLaw π ν q).map (frestrictLe m) := by
  induction m with
  | zero =>
    have hn0 : n ≠ 0 := by omega
    have hinit : initStepMeasure (truncPolicy π n) ν q = initStepMeasure π ν q := by
      simp [initStepMeasure_def, truncPolicy, hn0]
    rw [trajLaw_map_frestrictLe_zero, trajLaw_map_frestrictLe_zero, hinit]
  | succ r ih =>
    rw [trajLaw_map_frestrictLe_succ, trajLaw_map_frestrictLe_succ, ih (by omega),
      stepKernel_truncPolicy_of_lt π ν q hm]

lemma zLaw_truncPolicy_eq_of_le (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {k n : ℕ} (hkn : k ≤ n) :
    zLaw (truncPolicy π n) ν q k = zLaw π ν q k := by
  cases k with
  | zero =>
    have h0 : zProj 0 (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) = fun _ i ↦ Fin.elim0 i := by
      ext ω i; exact Fin.elim0 i
    simp [zLaw_def, h0]
  | succ m =>
    let p : (Iic m → StepCoord K 𝒴 𝒵) → (Fin (m + 1) → 𝒵) :=
      fun h j ↦ (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2
    have hp : Measurable p :=
      Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
    have hfac : zProj (m + 1) (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) = p ∘ frestrictLe m := by
      ext ω j; rfl
    rw [zLaw_def, zLaw_def, hfac, ← Measure.map_map hp (measurable_frestrictLe m),
      ← Measure.map_map hp (measurable_frestrictLe m),
      map_frestrictLe_trajLaw_truncPolicy_eq π ν q hkn]

/-- Prefix monotonicity of `zLaw`: for `k ≤ n`, `D(P_{Z^k} ‖ q₀^{⊗ k}) ≤ D(P_{Z^n} ‖ q₀^{⊗ n})`.
Used in `(150)` and `(231)`. -/
theorem klDiv_zLaw_le_of_le (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {k n : ℕ} (hkn : k ≤ n) :
    klDiv (zLaw π ν q k) (nullProdZ (q 0) k) ≤
      klDiv (zLaw π ν q n) (nullProdZ (q 0) n) := by
  let proj : (Fin n → 𝒵) → (Fin k → 𝒵) := fun z i ↦ z ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hz : (zLaw π ν q n).map proj = zLaw π ν q k := by
    rw [zLaw_def, zLaw_def, Measure.map_map hproj (measurable_zProj n)]
    rfl
  have hnull : (nullProdZ (q 0) n).map proj = nullProdZ (q 0) k := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hproj (MeasurableSet.univ_pi hs)]
    let f : Fin n → Set 𝒵 := fun j ↦ if hj : j.1 < k then s ⟨j.1, hj⟩ else Set.univ
    have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi f := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj, f]
      constructor
      · intro h j
        split_ifs with hj
        · exact h ⟨j.1, hj⟩
        · exact Set.mem_univ _
      · intro h i
        have hi := h ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
        simpa [i.2] using hi
    rw [hpre, nullProdZ_def, Measure.pi_pi]
    have hprod : ∏ j : Fin n, q 0 (f j) = ∏ i : Fin k, q 0 (s i) := by
      let emb : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb)) ?_,
        Finset.prod_map]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [emb, f, i.2]
      · intro j _ hj
        have hge : ¬ j.1 < k := by
          intro hlt
          apply hj
          rw [Finset.mem_map]
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩
        simp [f, hge, measure_univ]
    exact hprod
  rw [← hz, ← hnull]
  exact klDiv_map_le _ _ hproj

/-- Willie's two-error sum `α + β` for any binary detector `ρ : (Fin k → 𝒵) → Bool`
(`true` = active, `false` = idle), matching Remarks 1 and 2 (`(146)`, `(227)`). -/
noncomputable def willieErrorSum (π : Policy K 𝒴 Dec) (d₀ : Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    (k : ℕ) (ρ : (Fin k → 𝒵) → Bool) : ℝ :=
  (trajLaw π ν q).real {ω | ρ (zProj k ω) = false} +
    (trajLaw (nullPolicy d₀) ν q).real {ω | ρ (zProj k ω) = true}

lemma willieErrorSum_def (π : Policy K 𝒴 Dec) (d₀ : Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    (k : ℕ) (ρ : (Fin k → 𝒵) → Bool) :
    willieErrorSum π d₀ ν q k ρ =
      (trajLaw π ν q).real {ω | ρ (zProj k ω) = false} +
        (trajLaw (nullPolicy d₀) ν q).real {ω | ρ (zProj k ω) = true} :=
  rfl

/-- Remark 1 (`(146)–(150)`) and Remark 2 (`(227)–(231)`) for `k ≤ n`:
whenever `D(P_{Z^n} ‖ q₀^{⊗ n}) < ∞`, `α_k + β_k ≥ 1 - √(D(P_{Z^n} ‖ q₀^{⊗ n}))`. -/
theorem willieErrorSum_ge_of_le (π : Policy K 𝒴 Dec) (d₀ : Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {k n : ℕ} (hkn : k ≤ n) (ρ : (Fin k → 𝒵) → Bool)
    (hρ : Measurable ρ)
    (hfin : klDiv (zLaw π ν q n) (nullProdZ (q 0) n) ≠ ∞) :
    1 - Real.sqrt (klDiv (zLaw π ν q n) (nullProdZ (q 0) n)).toReal ≤
      willieErrorSum π d₀ ν q k ρ := by
  let A : Set (Fin k → 𝒵) := ρ ⁻¹' {true}
  have hA : MeasurableSet A := hρ (measurableSet_singleton true)
  have hfalse : {ω : ℕ → StepCoord K 𝒴 𝒵 | ρ (zProj k ω) = false} = (zProj k ⁻¹' A)ᶜ := by
    ext ω; simp [A]
  have htrue : {ω : ℕ → StepCoord K 𝒴 𝒵 | ρ (zProj k ω) = true} = zProj k ⁻¹' A := rfl
  have hp1 : (trajLaw π ν q).real {ω | ρ (zProj k ω) = false} = 1 - (zLaw π ν q k).real A := by
    rw [hfalse, probReal_compl_eq_one_sub ((measurable_zProj k) hA), zLaw_def,
      map_measureReal_apply (measurable_zProj k) hA]
  have hp2 : (trajLaw (nullPolicy d₀) ν q).real {ω | ρ (zProj k ω) = true} =
      (nullProdZ (q 0) k).real A := by
    rw [htrue, ← zLaw_nullPolicy_eq_nullProdZ d₀ ν q k, zLaw_def,
      map_measureReal_apply (measurable_zProj k) hA]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := zLaw π ν q k) (ν := nullProdZ (q 0) k) hA
  have hk_le := klDiv_zLaw_le_of_le π ν q hkn
  have hkl_k_fin : klDiv (zLaw π ν q k) (nullProdZ (q 0) k) ≠ ∞ :=
    ne_top_of_le_ne_top hfin hk_le
  have hreal : 2 * ((zLaw π ν q k).real A - (nullProdZ (q 0) k).real A) ^ 2 ≤
      (klDiv (zLaw π ν q n) (nullProdZ (q 0) n)).toReal := by
    exact (ENNReal.ofReal_le_iff_le_toReal hkl_k_fin).mp hpinsker |>.trans
      (ENNReal.toReal_mono hfin hk_le)
  have hsq : ((zLaw π ν q k).real A - (nullProdZ (q 0) k).real A) ^ 2 ≤
      (klDiv (zLaw π ν q n) (nullProdZ (q 0) n)).toReal := by
    nlinarith [sq_nonneg ((zLaw π ν q k).real A - (nullProdZ (q 0) k).real A)]
  have hsub : (zLaw π ν q k).real A - (nullProdZ (q 0) k).real A ≤
      Real.sqrt (klDiv (zLaw π ν q n) (nullProdZ (q 0) n)).toReal :=
    (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  rw [willieErrorSum_def, hp1, hp2]
  linarith

private lemma stepKernel_truncPolicy_eq_const (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {n r : ℕ} (hr : n ≤ r + 1) (h : Iic r → StepCoord K 𝒴 𝒵) :
    stepKernel (truncPolicy π n) ν q r h = (Measure.dirac (0 : Fin (K + 1))) ⊗ₘ obsKernel ν q :=
  stepKernel_apply_of_hasStopped (truncPolicy π n) ν q (hasStopped_truncPolicy_of_ge π hr _)

private lemma map_snd_dirac_zero_compProd_obsKernel (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)] :
    ((Measure.dirac (0 : Fin (K + 1))) ⊗ₘ obsKernel ν q).map (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) =
      q 0 := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply ((by fun_prop : Measurable fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) hs),
    lintegral_dirac]
  have hpre : Prod.mk (0 : Fin (K + 1)) ⁻¹' ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' s) =
      Prod.snd ⁻¹' s := rfl
  rw [hpre, obsKernel_apply, Measure.prod_apply (measurable_snd hs)]
  simp_rw [show ∀ y : 𝒴, Prod.mk y ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl]
  simp [lintegral_const]

private def finSnocFun {n : ℕ} {α : Type*} (p : (Fin n → α) × α) (i : Fin (n + 1)) : α :=
  if hi : i.1 < n then p.1 ⟨i.1, hi⟩ else p.2

private lemma measurable_finSnocFun (n : ℕ) (α : Type*) [MeasurableSpace α] :
    Measurable (finSnocFun (n := n) (α := α)) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i.1 < n
  · simp only [finSnocFun, hi, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [finSnocFun, hi, ↓reduceDIte]
    exact measurable_snd

private def finSnocEquiv (n : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin n → α) × α ≃ᵐ (Fin (n + 1) → α) where
  toFun := finSnocFun
  invFun w := (fun j : Fin n ↦ w j.castSucc, w (Fin.last n))
  left_inv p := Prod.ext (funext fun j ↦ by simp [finSnocFun, j.isLt]) (by simp [finSnocFun])
  right_inv w := funext fun i ↦ by
    by_cases hi : i.1 < n
    · simp [finSnocFun, hi]
    · have h : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      simp [finSnocFun, h]
  measurable_toFun := measurable_finSnocFun n α
  measurable_invFun :=
    Measurable.prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)
      (measurable_pi_apply (Fin.last n))

private lemma klDiv_zLaw_truncPolicy_of_ge (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {m d : ℕ} :
    klDiv (zLaw (truncPolicy π (m + 1)) ν q (m + 1 + d)) (nullProdZ (q 0) (m + 1 + d)) =
      klDiv (zLaw π ν q (m + 1)) (nullProdZ (q 0) (m + 1)) := by
  induction d with
  | zero =>
    rw [add_zero, zLaw_truncPolicy_eq_of_le π ν q le_rfl]
  | succ d ih =>
    set r := m + d
    have hr_succ : m + 1 + d = r + 1 := by omega
    have hr_succ2 : m + 1 + (d + 1) = r + 2 := by omega
    rw [hr_succ2]
    let step₀ : Measure (StepCoord K 𝒴 𝒵) := (Measure.dirac (0 : Fin (K + 1))) ⊗ₘ obsKernel ν q
    have hstep₀_prob : IsProbabilityMeasure step₀ := by unfold step₀; infer_instance
    let μr : Measure (Iic r → StepCoord K 𝒴 𝒵) :=
      (trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe r)
    have hstep_eq : stepKernel (truncPolicy π (m + 1)) ν q r = Kernel.const _ step₀ := by
      ext1 h
      exact stepKernel_truncPolicy_eq_const π ν q (by omega) h
    have hmap_r1 :
        (trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe (r + 1)) =
          (μr.prod step₀).map (prefixStepEquiv r (StepCoord K 𝒴 𝒵)) := by
      rw [trajLaw_map_frestrictLe_succ, hstep_eq, Measure.compProd_const]
    let p_prefix : (Iic r → StepCoord K 𝒴 𝒵) → (Fin (r + 1) → 𝒵) :=
      fun h j ↦ (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2
    have hp_prefix : Measurable p_prefix :=
      Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
    let p_full : (Iic (r + 1) → StepCoord K 𝒴 𝒵) → (Fin (r + 2) → 𝒵) :=
      fun h j ↦ (h ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2.2
    have hp_full : Measurable p_full :=
      Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
    let e := finSnocEquiv (r + 1) 𝒵
    have he_comp : p_full ∘ prefixStepEquiv r (StepCoord K 𝒴 𝒵) =
        e ∘ Prod.map p_prefix (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) := by
      ext ⟨h, s⟩ j
      by_cases hj : j.1 < r + 1
      · simp only [Function.comp_apply, Prod.map_apply, e, finSnocEquiv, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, finSnocFun, hj, ↓reduceDIte, p_full, p_prefix]
        exact congrArg (fun f : StepCoord K 𝒴 𝒵 ↦ f.2.2)
          (prefixStepEquiv_apply_of_le (r := r) (h, s)
            (i := ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩) (Nat.lt_succ_iff.mp hj))
      · have hj_eq : j = Fin.last (r + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        subst hj_eq
        simp only [Function.comp_apply, Prod.map_apply, e, finSnocEquiv, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, finSnocFun, Fin.val_last, lt_self_iff_false, ↓reduceDIte, p_full]
        exact congrArg (fun f : StepCoord K 𝒴 𝒵 ↦ f.2.2)
          (prefixStepEquiv_apply_last (r := r) (h, s))
    have hz_prefix : μr.map p_prefix = zLaw (truncPolicy π (m + 1)) ν q (r + 1) := by
      rw [zLaw_def, Measure.map_map hp_prefix (measurable_frestrictLe r)]
      rfl
    have hstep0_snd : Measurable (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) := by fun_prop
    have hz_r2 : zLaw (truncPolicy π (m + 1)) ν q (r + 2) =
        ((zLaw (truncPolicy π (m + 1)) ν q (r + 1)).prod (q 0)).map e := by
      rw [zLaw_def,
        show zProj (r + 2) (K := K) (𝒴 := 𝒴) (𝒵 := 𝒵) = p_full ∘ frestrictLe (r + 1) from rfl,
        ← Measure.map_map hp_full (measurable_frestrictLe (r + 1)), hmap_r1,
        Measure.map_map hp_full (prefixStepEquiv r _).measurable, he_comp,
        ← Measure.map_map e.measurable (hp_prefix.prodMap hstep0_snd),
        ← Measure.map_prod_map μr step₀ hp_prefix hstep0_snd, hz_prefix,
        map_snd_dirac_zero_compProd_obsKernel]
    have hnull_r2 : nullProdZ (q 0) (r + 2) = ((nullProdZ (q 0) (r + 1)).prod (q 0)).map e := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e ⁻¹' Set.univ.pi s =
          (Set.univ.pi (fun j : Fin (r + 1) ↦ s j.castSucc)) ×ˢ (s (Fin.last (r + 1))) := by
        ext ⟨w, z⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e, finSnocEquiv,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, finSnocFun]
        constructor
        · intro H
          refine ⟨fun j ↦ ?_, ?_⟩
          · simpa [j.isLt] using H j.castSucc
          · simpa using H (Fin.last (r + 1))
        · rintro ⟨H₁, H₂⟩ i
          by_cases hi : i.1 < r + 1
          · simpa [hi] using H₁ ⟨i.1, hi⟩
          · have hi_eq : i = Fin.last (r + 1) := Fin.ext (by simp [Fin.val_last]; omega)
            subst hi_eq
            simpa using H₂
      rw [hpre, Measure.prod_prod, nullProdZ_def, Measure.pi_pi]
      conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [hz_r2, hnull_r2]
    have hkl_eq : klDiv (((zLaw (truncPolicy π (m + 1)) ν q (r + 1)).prod (q 0)).map e)
        (((nullProdZ (q 0) (r + 1)).prod (q 0)).map e) =
        klDiv ((zLaw (truncPolicy π (m + 1)) ν q (r + 1)).prod (q 0))
          ((nullProdZ (q 0) (r + 1)).prod (q 0)) := by
      refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
      have hle := klDiv_map_le (((zLaw (truncPolicy π (m + 1)) ν q (r + 1)).prod (q 0)).map e)
        (((nullProdZ (q 0) (r + 1)).prod (q 0)).map e) e.symm.measurable
      rwa [Measure.map_map e.symm.measurable e.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id,
        Measure.map_map e.symm.measurable e.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id] at hle
    rw [hkl_eq, Measure.klDiv_prod_left, measure_univ, one_mul, ← hr_succ, ih]

private lemma map_frestrictLe_restrict_hasStopped_truncPolicy_eq (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    (m d : ℕ) :
    ((trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe (m + d))).restrict
        {h | π.hasStopped m (alicePrefix m (restrictPrefix (Nat.le_add_right m d) h)) = true} =
      ((trajLaw π ν q).map (frestrictLe (m + d))).restrict
        {h | π.hasStopped m (alicePrefix m (restrictPrefix (Nat.le_add_right m d) h)) = true} := by
  induction d with
  | zero =>
    rw [map_frestrictLe_trajLaw_truncPolicy_eq π ν q (by omega)]
  | succ d ih =>
    let r := m + d
    let E (k : ℕ) (hmk : m ≤ k) : Set (Iic k → StepCoord K 𝒴 𝒵) :=
      {h | π.hasStopped m (alicePrefix m (restrictPrefix hmk h)) = true}
    have hE_meas (k : ℕ) (hmk : m ≤ k) : MeasurableSet (E k hmk) :=
      ((π.measurable_hasStopped m).comp (measurable_alicePrefix m)).comp
        (measurable_frestrictLe₂ hmk) (measurableSet_singleton true)
    have hcomp_eq (h : Iic r → StepCoord K 𝒴 𝒵) (z : StepCoord K 𝒴 𝒵) :
        restrictPrefix (m := m) (n := r + 1) (by omega)
            (prefixStepEquiv r (StepCoord K 𝒴 𝒵) (h, z)) =
          restrictPrefix (Nat.le_add_right m d) h := by
      funext ⟨i, hi⟩
      rw [restrictPrefix_apply, restrictPrefix_apply,
        prefixStepEquiv_apply_of_le (h, z) ((Finset.mem_Iic.mp hi).trans (Nat.le_add_right m d))]
    have hE_eq (h : Iic r → StepCoord K 𝒴 𝒵) (z : StepCoord K 𝒴 𝒵) :
        prefixStepEquiv r (StepCoord K 𝒴 𝒵) (h, z) ∈ E (r + 1) (by omega) ↔
          h ∈ E r (Nat.le_add_right m d) := by
      simp only [E, Set.mem_ofPred_eq, hcomp_eq]
    have hstep_on_E : ∀ h ∈ E r (Nat.le_add_right m d),
        stepKernel (truncPolicy π (m + 1)) ν q r h = stepKernel π ν q r h := by
      intro h hh
      have hmono : π.hasStopped r (alicePrefix r h) = true := by
        refine π.hasStopped_mono (Nat.le_add_right m d) ?_
        have halice : restrictPrefix (Nat.le_add_right m d) (alicePrefix r h) =
            alicePrefix m (restrictPrefix (Nat.le_add_right m d) h) := rfl
        rw [halice]
        exact hh
      rw [stepKernel_truncPolicy_eq_const π ν q (by omega) h,
        stepKernel_apply_of_hasStopped π ν q hmono]
    change ((trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe (r + 1))).restrict
        (E (r + 1) (by omega)) =
      ((trajLaw π ν q).map (frestrictLe (r + 1))).restrict (E (r + 1) (by omega))
    ext s hs
    have hmeas_g : Measurable (prefixStepEquiv r (StepCoord K 𝒴 𝒵)) :=
      (prefixStepEquiv r (StepCoord K 𝒴 𝒵)).measurable
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      trajLaw_map_frestrictLe_succ, trajLaw_map_frestrictLe_succ,
      Measure.map_apply hmeas_g (hs.inter (hE_meas (r + 1) _)),
      Measure.map_apply hmeas_g (hs.inter (hE_meas (r + 1) _)),
      Measure.compProd_apply (hmeas_g (hs.inter (hE_meas (r + 1) _))),
      Measure.compProd_apply (hmeas_g (hs.inter (hE_meas (r + 1) _)))]
    have hkern_eq (pol : Policy K 𝒴 Dec)
        (hpol : ∀ h ∈ E r (Nat.le_add_right m d),
          stepKernel pol ν q r h = stepKernel π ν q r h) :
        (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
          (stepKernel pol ν q r h)
            (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))))) =
          (E r (Nat.le_add_right m d)).indicator (fun h ↦
            (stepKernel π ν q r h)
              (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))))) := by
      funext h
      by_cases hh : h ∈ E r (Nat.le_add_right m d)
      · simp only [Set.indicator_of_mem hh, hpol h hh]
      · simp only [Set.indicator_of_notMem hh]
        have hemp :
            Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))) = ∅ := by
          ext z; simp [hE_eq h z, hh]
        rw [hemp, measure_empty]
    have hlhs_eq :
        ∫⁻ h, (stepKernel (truncPolicy π (m + 1)) ν q r h)
            (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))))
            ∂((trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe r)) =
          ∫⁻ h, (stepKernel π ν q r h)
              (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))))
            ∂(((trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe r)).restrict
              (E r (Nat.le_add_right m d))) := by
      rw [← lintegral_indicator (hE_meas r _) (fun h ↦
        (stepKernel π ν q r h)
          (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega)))))]
      exact lintegral_congr (fun h ↦ congrFun (hkern_eq (truncPolicy π (m + 1)) hstep_on_E) h)
    have hrhs_eq :
        ∫⁻ h, (stepKernel π ν q r h)
            (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))))
            ∂((trajLaw π ν q).map (frestrictLe r)) =
          ∫⁻ h, (stepKernel π ν q r h)
              (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega))))
            ∂(((trajLaw π ν q).map (frestrictLe r)).restrict (E r (Nat.le_add_right m d))) := by
      rw [← lintegral_indicator (hE_meas r _) (fun h ↦
        (stepKernel π ν q r h)
          (Prod.mk h ⁻¹' (prefixStepEquiv r _ ⁻¹' (s ∩ E (r + 1) (by omega)))))]
      exact lintegral_congr (fun h ↦ congrFun (hkern_eq π (fun _ _ ↦ rfl)) h)
    rw [hlhs_eq, hrhs_eq, ih]

/-- Remark 1 (`(154)–(171)`) and Remark 2 (`(235)–(254)`) for `k > n`:
`α_k + β_k ≥ 1 - √(D(P_{Z^n} ‖ q₀^{⊗ n})) - P(τ > n)`. -/
theorem willieErrorSum_ge_of_gt (π : Policy K 𝒴 Dec) (d₀ : Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {k n : ℕ} (hnk : n < k) (ρ : (Fin k → 𝒵) → Bool)
    (hρ : Measurable ρ)
    (hfin : klDiv (zLaw π ν q n) (nullProdZ (q 0) n) ≠ ∞) :
    1 - Real.sqrt (klDiv (zLaw π ν q n) (nullProdZ (q 0) n)).toReal -
        (trajLaw π ν q).real {ω | (n : WithTop ℕ) < π.stopTime ω} ≤
      willieErrorSum π d₀ ν q k ρ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {ω : ℕ → StepCoord K 𝒴 𝒵 | ((0 : ℕ) : WithTop ℕ) < π.stopTime ω} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_zero]
      exact lt_of_lt_of_le (by simp) (π.one_le_stopTime ω)
    rw [huniv, probReal_univ]
    have hw_nn : 0 ≤ willieErrorSum π d₀ ν q k ρ :=
      add_nonneg measureReal_nonneg measureReal_nonneg
    linarith [Real.sqrt_nonneg (klDiv (zLaw π ν q 0) (nullProdZ (q 0) 0)).toReal]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hkl_trunc_eq :
        klDiv (zLaw (truncPolicy π (m + 1)) ν q k) (nullProdZ (q 0) k) =
          klDiv (zLaw π ν q (m + 1)) (nullProdZ (q 0) (m + 1)) := by
      have hk_eq : k = m + 1 + (k - (m + 1)) := by omega
      rw [hk_eq]
      exact klDiv_zLaw_truncPolicy_of_ge π ν q
    have hfin_trunc : klDiv (zLaw (truncPolicy π (m + 1)) ν q k) (nullProdZ (q 0) k) ≠ ∞ :=
      hkl_trunc_eq ▸ hfin
    have htrunc_le := willieErrorSum_ge_of_le (truncPolicy π (m + 1)) d₀ ν q le_rfl ρ hρ hfin_trunc
    rw [hkl_trunc_eq] at htrunc_le
    let d : ℕ := k - 1 - m
    have hk_pred : k - 1 = m + d := by omega
    have hk_eq : k = m + d + 1 := by omega
    let S_le : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | π.stopTime ω ≤ ((m + 1 : ℕ) : WithTop ℕ)}
    let S_gt : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | ((m + 1 : ℕ) : WithTop ℕ) < π.stopTime ω}
    have hS_gt_eq : S_gt =
        frestrictLe m ⁻¹' {h | π.hasStopped m (alicePrefix m h) = false} := by
      ext ω
      simp only [S_gt, Set.mem_ofPred_eq, Set.mem_preimage, π.stopTime_gt_iff,
        ← π.notStoppedBefore_frestrictLe_iff, π.notStoppedBefore_succ_iff]
      rfl
    have hS_le_compl : S_le = S_gtᶜ := by
      ext ω; simp [S_le, S_gt]
    have hS_gt_meas : MeasurableSet S_gt := by
      rw [hS_gt_eq]
      exact (measurable_frestrictLe m)
        (((π.measurable_hasStopped m).comp (measurable_alicePrefix m))
          (measurableSet_singleton false))
    have hS_le_meas : MeasurableSet S_le := by
      rw [hS_le_compl]
      exact hS_gt_meas.compl
    let A_err : Set (Fin k → 𝒵) := ρ ⁻¹' {false}
    have hA_err : MeasurableSet A_err := hρ (measurableSet_singleton false)
    have hsplit_trunc :
        (trajLaw (truncPolicy π (m + 1)) ν q).real {ω | ρ (zProj k ω) = false} =
          (trajLaw (truncPolicy π (m + 1)) ν q).real (zProj k ⁻¹' A_err ∩ S_le) +
            (trajLaw (truncPolicy π (m + 1)) ν q).real (zProj k ⁻¹' A_err ∩ S_gt) := by
      have heq : {ω : ℕ → StepCoord K 𝒴 𝒵 | ρ (zProj k ω) = false} =
          zProj k ⁻¹' A_err := rfl
      have hsplit := measureReal_inter_add_sdiff (μ := trajLaw (truncPolicy π (m + 1)) ν q)
        (s := zProj k ⁻¹' A_err) hS_gt_meas (measure_ne_top _ _)
      rw [Set.sdiff_eq, ← hS_le_compl] at hsplit
      rw [heq]
      linarith
    have hS_gt_eq_real :
        (trajLaw (truncPolicy π (m + 1)) ν q).real S_gt = (trajLaw π ν q).real S_gt := by
      have hm_set : MeasurableSet {h : Iic m → StepCoord K 𝒴 𝒵 |
          π.hasStopped m (alicePrefix m h) = false} :=
        ((π.measurable_hasStopped m).comp (measurable_alicePrefix m))
          (measurableSet_singleton false)
      rw [hS_gt_eq, ← map_measureReal_apply (measurable_frestrictLe m) hm_set,
        ← map_measureReal_apply (measurable_frestrictLe m) hm_set,
        map_frestrictLe_trajLaw_truncPolicy_eq π ν q (Nat.lt_succ_self m)]
    have hinter_eq :
        (trajLaw (truncPolicy π (m + 1)) ν q).real (zProj k ⁻¹' A_err ∩ S_le) =
          (trajLaw π ν q).real (zProj k ⁻¹' A_err ∩ S_le) := by
      let p_z : (Iic (m + d) → StepCoord K 𝒴 𝒵) → (Fin k → 𝒵) :=
        fun h j ↦ (h ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩).2.2
      have hp_z : Measurable p_z :=
        Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
      have hz_pre : zProj k ⁻¹' A_err = frestrictLe (m + d) ⁻¹' (p_z ⁻¹' A_err) := by
        ext ω; rfl
      let E_stop : Set (Iic (m + d) → StepCoord K 𝒴 𝒵) :=
        {h | π.hasStopped m (alicePrefix m (restrictPrefix (Nat.le_add_right m d) h)) = true}
      have hE_stop_meas : MeasurableSet E_stop :=
        ((π.measurable_hasStopped m).comp (measurable_alicePrefix m)).comp
          (measurable_frestrictLe₂ (Nat.le_add_right m d)) (measurableSet_singleton true)
      have hSle_pre : S_le = frestrictLe (m + d) ⁻¹' E_stop := by
        ext ω
        simp only [S_le, Set.mem_ofPred_eq, Set.mem_preimage, E_stop]
        rw [not_lt.symm, π.stopTime_gt_iff]
        have hlt_le : ¬ ((m + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ↔
            π.stopIdx ω ≤ (m : WithTop ℕ) := by
          cases π.stopIdx ω with
          | top => simp
          | coe r =>
            change ¬ ((m + 1 : ℕ) : WithTop ℕ) ≤ (r : WithTop ℕ) ↔
              (r : WithTop ℕ) ≤ (m : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_le]
            omega
        rw [hlt_le, π.stopIdx_le_iff_hasStopped]
        rfl
      have hB : MeasurableSet (p_z ⁻¹' A_err) := hp_z hA_err
      have hlhs : (trajLaw (truncPolicy π (m + 1)) ν q) (zProj k ⁻¹' A_err ∩ S_le) =
          (((trajLaw (truncPolicy π (m + 1)) ν q).map (frestrictLe (m + d))).restrict E_stop)
            (p_z ⁻¹' A_err) := by
        rw [hz_pre, hSle_pre, ← Set.preimage_inter,
          ← Measure.map_apply (measurable_frestrictLe (m + d)) (hB.inter hE_stop_meas),
          Measure.restrict_apply hB]
      have hrhs : (trajLaw π ν q) (zProj k ⁻¹' A_err ∩ S_le) =
          (((trajLaw π ν q).map (frestrictLe (m + d))).restrict E_stop) (p_z ⁻¹' A_err) := by
        rw [hz_pre, hSle_pre, ← Set.preimage_inter,
          ← Measure.map_apply (measurable_frestrictLe (m + d)) (hB.inter hE_stop_meas),
          Measure.restrict_apply hB]
      simp only [Measure.real_def]
      rw [hlhs, hrhs, map_frestrictLe_restrict_hasStopped_truncPolicy_eq π ν q m d]
    have hle1 : (trajLaw (truncPolicy π (m + 1)) ν q).real (zProj k ⁻¹' A_err ∩ S_le) ≤
        (trajLaw π ν q).real {ω | ρ (zProj k ω) = false} := by
      rw [hinter_eq]
      exact measureReal_mono Set.inter_subset_left
    have hle2 : (trajLaw (truncPolicy π (m + 1)) ν q).real (zProj k ⁻¹' A_err ∩ S_gt) ≤
        (trajLaw π ν q).real S_gt := by
      rw [← hS_gt_eq_real]
      exact measureReal_mono Set.inter_subset_right
    rw [willieErrorSum] at htrunc_le ⊢
    change 1 - Real.sqrt (klDiv (zLaw π ν q (m + 1)) (nullProdZ (q 0) (m + 1))).toReal -
        (trajLaw π ν q).real S_gt ≤ _
    linarith [hsplit_trunc, hle1, hle2]

end DetectionRemarks

section Remarks

private lemma sqrt_add_sq_le {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) :
    Real.sqrt (η + ε ^ 2) ≤ Real.sqrt η + ε := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
  nlinarith [Real.sqrt_nonneg η]

/-- Remark 1 (`(173)–(177)`): any policy satisfying `(P1)`'s time-budget and `η`-covertness
constraints forces Willie's two-error sum `α_k + β_k ≥ 1 - √η - ε` uniformly in all `k : ℕ`
and measurable detectors `ρ` for all sufficiently large horizons `n`. -/
theorem remark1_asymptotic {K : ℕ} {Θ 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Θ]
    {π : ℕ → Policy K 𝒴 Θ} {ν : Θ → Fin (K + 1) → Measure 𝒴}
    {q : Θ → Fin (K + 1) → Measure 𝒵}
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    {η : ℝ} (hη : 0 ≤ η) (hAdm : AdmPolicyP1 ν q η π)
    (θ d₀ : Θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (ρ : (Fin k → 𝒵) → Bool), Measurable ρ →
      1 - Real.sqrt η - ε ≤ willieErrorSum (π n) d₀ (ν θ) (q θ) k ρ := by
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := half_pos hε
  have hlt_top : ENNReal.ofReal η < ENNReal.ofReal (η + ε₁ ^ 2) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [sq_pos_of_pos hε₁])
  have hkl_ev :
      ∀ᶠ n : ℕ in atTop,
        klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n) < ENNReal.ofReal (η + ε₁ ^ 2) :=
    Filter.eventually_lt_of_limsup_lt ((hAdm.2 θ).trans_lt hlt_top)
  have htime_ev :
      ∀ᶠ n : ℕ in atTop,
        (trajLaw (π n) (ν θ) (q θ)).real {ω | (n : WithTop ℕ) < (π n).stopTime ω} < ε₁ :=
    (hAdm.1 θ).eventually (gt_mem_nhds hε₁)
  filter_upwards [hkl_ev, htime_ev] with n hkl htime k ρ hρ
  have hfin : klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n) ≠ ∞ :=
    (lt_trans hkl ENNReal.ofReal_lt_top).ne
  have hkl_toReal : (klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n)).toReal ≤ η + ε₁ ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hkl.le
  have hsqrt_le :
      Real.sqrt (klDiv (zLaw (π n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n)).toReal ≤
        Real.sqrt η + ε₁ :=
    (Real.sqrt_le_sqrt hkl_toReal).trans (sqrt_add_sq_le hη hε₁.le)
  have hε₁_eq : ε₁ = ε / 2 := rfl
  rcases le_or_gt k n with hkn | hnk
  · have hge := willieErrorSum_ge_of_le (π n) d₀ (ν θ) (q θ) hkn ρ hρ hfin
    linarith
  · have hge := willieErrorSum_ge_of_gt (π n) d₀ (ν θ) (q θ) hnk ρ hρ hfin
    linarith

/-- Remark 2 (`(255)–(259)`): any policy satisfying `(P2)`'s confidence and `η`-covertness
constraints forces Willie's two-error sum `α_k + β_k ≥ 1 - √η - κ - ε` uniformly in all
`k : ℕ` and measurable detectors `ρ` for all sufficiently small `δ > 0`. -/
theorem remark2_asymptotic {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {π : ℝ → Policy K ℝ (Fin (K + 1))} {V : GaussianBandit K}
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : 0 < κ) (hAdm : AdmPolicyP2 V q η κ π)
    (d₀ : Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (k : ℕ) (ρ : (Fin k → 𝒵) → Bool), Measurable ρ →
      1 - Real.sqrt η - κ - ε ≤ willieErrorSum (π δ) d₀ V.armLaw q k ρ := by
  have hlt_top : ENNReal.ofReal η < ENNReal.ofReal (η + ε ^ 2) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [sq_pos_of_pos hε])
  have hkl_ev :
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
          (nullProdZ (q 0) (tauSup (π δ) V q κ)) < ENNReal.ofReal (η + ε ^ 2) :=
    Filter.eventually_lt_of_limsup_lt ((hAdm.2).trans_lt hlt_top)
  have hpos_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := eventually_mem_nhdsWithin
  have hκ_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < κ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hκ)
  filter_upwards [hkl_ev, hpos_ev, hκ_ev] with δ hkl hδpos hδκ k ρ hρ
  have hfin :
      klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
        (nullProdZ (q 0) (tauSup (π δ) V q κ)) ≠ ∞ :=
    (lt_trans hkl ENNReal.ofReal_lt_top).ne
  have hkl_toReal :
      (klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
        (nullProdZ (q 0) (tauSup (π δ) V q κ))).toReal ≤ η + ε ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hkl.le
  have hsqrt_le :
      Real.sqrt (klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
        (nullProdZ (q 0) (tauSup (π δ) V q κ))).toReal ≤ Real.sqrt η + ε :=
    (Real.sqrt_le_sqrt hkl_toReal).trans (sqrt_add_sq_le hη hε.le)
  have htop_le :
      (trajLaw (π δ) V.armLaw q).real {ω | (π δ).stopIdx ω = ⊤} ≤ δ := by
    refine le_trans (measureReal_mono ?_) (hAdm.1 δ hδpos)
    intro ω hω; exact Or.inl hω
  have htop_lt : (trajLaw (π δ) V.armLaw q).real {ω | (π δ).stopIdx ω = ⊤} < κ :=
    htop_le.trans_lt hδκ
  have hne : ∃ a : ℕ,
      (trajLaw (π δ) V.armLaw q).real {ω | (a : WithTop ℕ) < (π δ).stopTime ω} < κ := by
    let S : ℕ → Set (ℕ → StepCoord K ℝ 𝒵) := fun a ↦ {ω | (a : WithTop ℕ) < (π δ).stopTime ω}
    have hS_meas : ∀ a : ℕ, MeasurableSet (S a) := fun a ↦ by
      rcases eq_or_ne a 0 with rfl | ha
      · have huniv : S 0 = Set.univ := by
          ext ω
          simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_zero]
          exact lt_of_lt_of_le (by simp) ((π δ).one_le_stopTime ω)
        rw [huniv]; exact MeasurableSet.univ
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
        have heq : S (k + 1) = {ω | (π δ).stopIdx ω ≤ (k : WithTop ℕ)}ᶜ := by
          ext ω
          simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, (π δ).stopTime_gt_iff]
          cases (π δ).stopIdx ω with
          | top => simp
          | coe r =>
            change ((k + 1 : ℕ) : WithTop ℕ) ≤ (r : WithTop ℕ) ↔
              (k : WithTop ℕ) < (r : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_lt]
            omega
        rw [heq]
        exact (Filtration.piLE.le k _ ((π δ).isStoppingTime_stopIdx k)).compl
    have hS_anti : Antitone S := by
      intro a b hab ω hω
      exact lt_of_le_of_lt ((Nat.cast_le (α := WithTop ℕ)).mpr hab) hω
    have hS_inter : (⋂ a : ℕ, S a) = {ω | (π δ).stopIdx ω = ⊤} := by
      ext ω
      simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, (π δ).stopTime_gt_iff]
      constructor
      · intro h
        cases hidx : (π δ).stopIdx ω with
        | top => rfl
        | coe r =>
          have hr := h (r + 1)
          rw [hidx] at hr
          change ((r + 1 : ℕ) : WithTop ℕ) ≤ (r : WithTop ℕ) at hr
          rw [Nat.cast_le] at hr
          omega
      · intro h a
        simp [h]
    have htend :
        Tendsto (fun a : ℕ ↦ (trajLaw (π δ) V.armLaw q).real (S a)) atTop
          (𝓝 ((trajLaw (π δ) V.armLaw q).real {ω | (π δ).stopIdx ω = ⊤})) := by
      rw [← hS_inter]
      have ht := tendsto_measure_iInter_atTop (μ := trajLaw (π δ) V.armLaw q)
        (fun a ↦ (hS_meas a).nullMeasurableSet) hS_anti ⟨0, measure_ne_top _ _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top (trajLaw (π δ) V.armLaw q) _)).comp ht
    exact (htend.eventually (gt_mem_nhds htop_lt)).exists
  rcases le_or_gt k (tauSup (π δ) V q κ) with hk_le | hk_gt
  · have hge := willieErrorSum_ge_of_le (π δ) d₀ V.armLaw q hk_le ρ hρ hfin
    linarith
  · have hts := tauSup_spec (π δ) V q hne
    have hge := willieErrorSum_ge_of_gt (π δ) d₀ V.armLaw q hk_gt ρ hρ hfin
    linarith

end Remarks

section Tables

/-- Table 1 (`table:1`, lines 299–310): Bernoulli observation distributions `ν_θ^x` on `Bool`
for Alice (`Θ = Fin 3`, `𝒳 = Fin 3`). Here `true` encodes outcome `1` and `false` encodes `0`. -/
noncomputable def bernoulliTable1 : Fin 3 → Fin 3 → Measure Bool
  | 0, 0 => bernoulliMeasure true false 0
  | 0, 1 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩
  | 0, 2 => bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩
  | 1, 0 => bernoulliMeasure true false 0
  | 1, 1 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩
  | 1, 2 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩
  | 2, 0 => bernoulliMeasure true false 0
  | 2, 1 => bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩
  | 2, 2 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩

instance instIsProbabilityMeasureBernoulliTable1 (θ x : Fin 3) :
    IsProbabilityMeasure (bernoulliTable1 θ x) := by
  fin_cases θ <;> fin_cases x <;> dsimp [bernoulliTable1] <;> infer_instance

/-- Null action `0` gives zero KL divergence between all parameter pairs in Table 1. -/
lemma bernoulliTable1_null_klDiv (θ θ' : Fin 3) :
    klDiv (bernoulliTable1 θ 0) (bernoulliTable1 θ' 0) = 0 := by
  fin_cases θ <;> fin_cases θ' <;> simp [bernoulliTable1]

@[simp] lemma bernoulliTable1_0_0 : bernoulliTable1 0 0 = bernoulliMeasure true false 0 := rfl
@[simp] lemma bernoulliTable1_0_1 :
    bernoulliTable1 0 1 = bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp] lemma bernoulliTable1_0_2 :
    bernoulliTable1 0 2 = bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩ := rfl
@[simp] lemma bernoulliTable1_1_0 : bernoulliTable1 1 0 = bernoulliMeasure true false 0 := rfl
@[simp] lemma bernoulliTable1_1_1 :
    bernoulliTable1 1 1 = bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp] lemma bernoulliTable1_1_2 :
    bernoulliTable1 1 2 = bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp] lemma bernoulliTable1_2_0 : bernoulliTable1 2 0 = bernoulliMeasure true false 0 := rfl
@[simp] lemma bernoulliTable1_2_1 :
    bernoulliTable1 2 1 = bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩ := rfl
@[simp] lemma bernoulliTable1_2_2 :
    bernoulliTable1 2 2 = bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := rfl

/-- Table 2 (`table:2`, lines 312–323): Willie's Bernoulli distributions `q_θ^x` on `Bool`.
Parameterized by `q₀ ∈ [0, 1]`; Table 2 in the source prints `q₀ = 0`, while positive `q₀ > 0`
gives finite `χ²`-divergence. -/
noncomputable def bernoulliTable2 (q₀ : unitInterval) : Fin 3 → Fin 3 → Measure Bool
  | _, 0 => bernoulliMeasure true false q₀
  | _, 1 => bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩
  | _, 2 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩

instance instIsProbabilityMeasureBernoulliTable2 (q₀ : unitInterval) (θ x : Fin 3) :
    IsProbabilityMeasure (bernoulliTable2 q₀ θ x) := by
  fin_cases θ <;> fin_cases x <;> dsimp [bernoulliTable2] <;> infer_instance

@[simp] lemma bernoulliTable2_apply_0 (q₀ : unitInterval) (θ : Fin 3) :
    bernoulliTable2 q₀ θ 0 = bernoulliMeasure true false q₀ := by
  fin_cases θ <;> rfl

@[simp] lemma bernoulliTable2_apply_1 (q₀ : unitInterval) (θ : Fin 3) :
    bernoulliTable2 q₀ θ 1 = bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩ := by
  fin_cases θ <;> rfl

@[simp] lemma bernoulliTable2_apply_2 (q₀ : unitInterval) (θ : Fin 3) :
    bernoulliTable2 q₀ θ 2 = bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := by
  fin_cases θ <;> rfl

/-- When `q₀ < 0.6`, no convex mixture of `q_θ^1` and `q_θ^2` in Table 2 equals `q_θ^0`. -/
lemma bernoulliTable2_no_mixture_eq (q₀ : unitInterval) (hq₀ : (q₀ : ℝ) < 3 / 5) (θ : Fin 3) :
    ¬ ∃ w : Fin 2 → ℝ≥0, (∑ i, w i) = 1 ∧
      (w 0 • bernoulliTable2 q₀ θ 1 + w 1 • bernoulliTable2 q₀ θ 2) =
        bernoulliTable2 q₀ θ 0 := by
  rintro ⟨w, hw, heq⟩
  have hmeas := congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply] at hmeas
  have h1 : (bernoulliTable2 q₀ θ 1).real {true} = 3 / 5 := by
    fin_cases θ <;> simp [bernoulliTable2]
  have h2 : (bernoulliTable2 q₀ θ 2).real {true} = 9 / 10 := by
    fin_cases θ <;> simp [bernoulliTable2]
  have h0 : (bernoulliTable2 q₀ θ 0).real {true} = q₀ := by
    fin_cases θ <;> simp [bernoulliTable2]
  rw [h1, h2, h0] at hmeas
  rw [Fin.sum_univ_two] at hw
  have hw_real : (w 0 : ℝ) + w 1 = 1 := congrArg NNReal.toReal hw
  have hw0 : 0 ≤ (w 0 : ℝ) := (w 0).2
  have hw1 : 0 ≤ (w 1 : ℝ) := (w 1).2
  nlinarith

/-- Table 3 (`table:3`, lines 394–404): 3-arm unit-variance Gaussian bandit `𝒱` (`𝒬 = 𝒱`) with
arm means `(0, 1, 0.5)`. -/
noncomputable def gaussianTable3 : GaussianBandit 2 where
  mean := ![0, 1, 1 / 2]
  mean_zero := rfl

@[simp] lemma gaussianTable3_mean_apply (x : Fin 3) :
    gaussianTable3.mean x = ![0, 1, 1 / 2] x :=
  rfl

lemma gaussianTable3_bestArmSet : bestArmSet gaussianTable3 = {1} := by
  ext x
  simp only [bestArmSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, gaussianTable3]
  constructor
  · intro h
    fin_cases x
    · have := h 1; norm_num at this
    · rfl
    · have := h 1; norm_num at this
  · rintro rfl y
    fin_cases y <;> norm_num

lemma gaussianTable3_no_mixture_eq :
    ¬ ∃ w : Fin 2 → ℝ≥0, (∑ i, w i) = 1 ∧
      (w 0 • gaussianTable3.armLaw 1 + w 1 • gaussianTable3.armLaw 2) =
        gaussianTable3.armLaw 0 := by
  rintro ⟨w, hw, heq⟩
  have hint1 : Integrable (fun x : ℝ ↦ x) (gaussianTable3.armLaw 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint2 : Integrable (fun x : ℝ ↦ x) (gaussianTable3.armLaw 2) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
  rw [integral_add_measure hint1.smul_measure_nnreal hint2.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    GaussianBandit.armLaw, GaussianBandit.armLaw, GaussianBandit.armLaw,
    integral_id_gaussianReal, integral_id_gaussianReal, integral_id_gaussianReal] at hmean
  simp only [gaussianTable3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    NNReal.smul_def, smul_eq_mul] at hmean
  rw [Fin.sum_univ_two] at hw
  have hw_real : (w 0 : ℝ) + w 1 = 1 := congrArg NNReal.toReal hw
  have hw0 : 0 ≤ (w 0 : ℝ) := (w 0).2
  have hw1 : 0 ≤ (w 1 : ℝ) := (w 1).2
  nlinarith

end Tables

end Papers.arxiv_2311_12176
