module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07348.MainTheorem
public import Papers.arxiv_2303_07348.Applications
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Non-Degenerate Witnesses and Section 3 Disproofs

Constructs concrete, non-degenerate joint witnesses for standing assumptions `(A1)–(A4)`,
`IsZeroModeClassicalSol`, `IsCoordClassicalSol`, `IsAlmostClassicalSol`, `IsClassicalSol`, and
Theorem 2.1 on the infinite-dimensional commutative unital real Banach algebra
`C(Set.Icc (0 : ℝ) 1, ℝ)`, together with the remaining Section 3.1 / 3.3 source-divergence
disproof theorems:

1. **Joint `(A1)–(A4)` witness on `C([0, 1], ℝ)`**: non-zero bounded multiplication generators
   `A_α`, non-linear entire series `Φ(u) = 2 - 2 exp(u)` (`expLinearCoeff 2 (-2)`),
   non-constant-in-`(t, x)` zero-mode trajectory `u₀(t)(x) = exp (-t) * (1 + x)`, non-zero
   chaos initial data `u_init` and `C^1` forcing `f`, Grönwall uniqueness for `(A4)`, and
   verification of `IsZeroModeClassicalSol`, `IsCoordClassicalSol`, `IsAlmostClassicalSol`,
   `IsClassicalSol`, and `theorem_2_1`.
2. **Section 3.1 / 3.3 source-divergence disproofs**:
   - `exp_series_drop_zero_ne` (`main.tex:878`): `∑' n ≥ 1, (1/n!) 1^n = exp 1 - 1 ≠ exp 1`.
   - `fujita_paper_propagator_ne_pde` (`main.tex:892-898`): `exp(-2t(1 + exp(-x))^{-2})` fails
     `∂_t u = ∂_{xx} u - 2(1 + exp(-x-t))^{-2} u` at `(t, x) = (1, 0)` and fails `S(t, t) = I`.
   - `not_differentiableAt_mul_log_abs_zero` (`main.tex:964`): `u ↦ u log |u|` is not
     differentiable at `0`, hence outside the entire-nonlinearity class `\eqref{PNLJ}`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped NNReal

section ConcreteWitness

/-- Ambient commutative unital real Banach algebra `X = C([0, 1], ℝ)` for the non-degenerate
joint witness. -/
abbrev WitnessAlg : Type := C(Set.Icc (0 : ℝ) 1, ℝ)

/-- Multiplication operator `x ↦ m_α * x` with bounded profile `m_α(ξ) = -((1 + ξ) / (|α| + 1))`. -/
def witnessMulGen (α : ℕ →₀ ℕ) : WitnessAlg →L[ℝ] WitnessAlg :=
  ContinuousLinearMap.mul ℝ WitnessAlg
    ⟨fun ξ : Set.Icc (0 : ℝ) 1 ↦ -((1 + (ξ : ℝ)) / ((miLen α : ℝ) + 1)),
      ((continuous_const.add continuous_subtype_val).div_const _).neg⟩

/-- Semigroup family `T α := ofBounded (witnessMulGen α)`. -/
def witnessSemigroups (α : ℕ →₀ ℕ) : StronglyContinuousSemigroup WitnessAlg :=
  StronglyContinuousSemigroup.ofBounded (witnessMulGen α)

private lemma witnessSemigroups_generator_apply (α : ℕ →₀ ℕ) (x : WitnessAlg)
    (hx : x ∈ (witnessSemigroups α).generator.domain) :
    (witnessSemigroups α).generator ⟨x, hx⟩ = witnessMulGen α x := by
  have hcongr : ∀ {P Q : WitnessAlg →ₗ.[ℝ] WitnessAlg} (h : P = Q)
      (hxP : x ∈ P.domain), P ⟨x, hxP⟩ = Q ⟨x, h ▸ hxP⟩ := by
    rintro P _ rfl _; rfl
  exact hcongr (StronglyContinuousSemigroup.ofBounded_generator (witnessMulGen α)) hx

/-- Non-linear entire nonlinearity `a n := algebraMap ℝ WitnessAlg (expLinearCoeff 2 (-2) n)`. -/
def witnessCoeffA (n : ℕ) : WitnessAlg :=
  algebraMap ℝ WitnessAlg (expLinearCoeff 2 (-2) n)

/-- Zero-mode classical trajectory `u₀(t)(ξ) = Real.exp (-t) * (1 + ξ)`. -/
def witnessZeroMode (t : ℝ) : WitnessAlg :=
  ⟨fun ξ : Set.Icc (0 : ℝ) 1 ↦ Real.exp (-t) * (1 + (ξ : ℝ)),
    continuous_const.mul (continuous_const.add continuous_subtype_val)⟩

/-- Time derivative `u₀'(t)(ξ) = -Real.exp (-t) * (1 + ξ)`. -/
def witnessZeroModeDeriv (t : ℝ) : WitnessAlg :=
  ⟨fun ξ : Set.Icc (0 : ℝ) 1 ↦ -Real.exp (-t) * (1 + (ξ : ℝ)),
    continuous_const.mul (continuous_const.add continuous_subtype_val)⟩

/-- Non-trivial initial data `u_init 0 = witnessZeroMode 0` and
`u_init α = (twoN α : ℝ) ^ (-2 : ℝ) • 1` for `α ≠ 0`. -/
def witnessInit (α : ℕ →₀ ℕ) : WitnessAlg :=
  if α = 0 then witnessZeroMode 0 else ((twoN α : ℝ) ^ (-2 : ℝ)) • (1 : WitnessAlg)

/-- Non-trivial `C^1` forcing term:
`f 0 t = u₀'(t) - A₀ u₀(t) - Φ(u₀(t))`, and `f α t = ((twoN α : ℝ) ^ (-2 : ℝ) * (1 + t)) • 1`. -/
def witnessForcing (α : ℕ →₀ ℕ) (t : ℝ) : WitnessAlg :=
  if α = 0 then
    witnessZeroModeDeriv t - witnessMulGen 0 (witnessZeroMode t) -
      entireEval witnessCoeffA (witnessZeroMode t)
  else ((twoN α : ℝ) ^ (-2 : ℝ) * (1 + t)) • (1 : WitnessAlg)

theorem witness_entireCoeffs : IsEntireCoeffSeq witnessCoeffA := by
  rw [isEntireCoeffSeq_def]
  have heq : (fun n : ℕ ↦ ‖witnessCoeffA n‖ ^ ((n : ℝ)⁻¹)) =
      fun n : ℕ ↦ ‖expLinearCoeff 2 (-2) n‖ ^ ((n : ℝ)⁻¹) := by
    ext n; dsimp [witnessCoeffA]
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, norm_one, mul_one]
  simpa only [isEntireCoeffSeq_def, heq] using isEntireCoeffSeq_expLinearCoeff 2 (-2)

private theorem hasDerivAt_witnessZeroMode (t : ℝ) :
    HasDerivAt witnessZeroMode (witnessZeroModeDeriv t) t := by
  let v : WitnessAlg := ⟨fun ξ ↦ 1 + (ξ : ℝ), continuous_const.add continuous_subtype_val⟩
  have heq : witnessZeroMode = fun τ : ℝ ↦ Real.exp (-τ) • v := by
    ext τ ξ; simp [witnessZeroMode, v, smul_eq_mul]
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hsmul := hd.smul_const v
  have hdv : -Real.exp (-t) • v = witnessZeroModeDeriv t := by
    ext ξ; simp [witnessZeroModeDeriv, v, smul_eq_mul]
  rw [heq]; rwa [hdv] at hsmul

private theorem continuous_witnessZeroModeDeriv : Continuous witnessZeroModeDeriv := by
  let v : WitnessAlg := ⟨fun ξ ↦ 1 + (ξ : ℝ), continuous_const.add continuous_subtype_val⟩
  have heq : witnessZeroModeDeriv = fun t : ℝ ↦ (-Real.exp (-t)) • v := by
    ext t ξ; simp [witnessZeroModeDeriv, v, smul_eq_mul]
  rw [heq]
  exact ((Real.continuous_exp.comp continuous_id.neg).neg).smul continuous_const

private theorem norm_witnessMulGen_le (α : ℕ →₀ ℕ) : ‖witnessMulGen α‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [witnessMulGen, ContinuousLinearMap.mul_apply']
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro ξ
  have hξ : (ξ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ξ.2
  have hden : (1 : ℝ) ≤ (miLen α : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg (miLen α))
  change ‖-((1 + (ξ : ℝ)) / ((miLen α : ℝ) + 1))‖ ≤ 2
  rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (by linarith [hξ.1]),
    abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  nlinarith [hξ.1, hξ.2]

theorem witness_assumptionA1 : AssumptionA1 witnessSemigroups := by
  rw [assumptionA1_iff]
  refine ⟨fun α ↦ ?_, 1, 2, fun α ↦ ?_⟩
  · simp [witnessSemigroups, StronglyContinuousSemigroup.ofBounded_domain_eq_top]
  · exact (StronglyContinuousSemigroup.ofBounded_hasGrowthBound (witnessMulGen α)).mono_omega
      (norm_witnessMulGen_le α)

theorem witness_assumptionA2 : AssumptionA2 witnessSemigroups witnessInit := by
  rw [assumptionA2_iff]
  refine ⟨fun α ↦ ?_, 2, le_rfl, 2, by norm_num, ?_, ?_⟩
  · simp [witnessSemigroups, StronglyContinuousSemigroup.ofBounded_domain_eq_top]
  · refine inBanachHidaDist_iff.mpr ?_
    have hc0 : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then ‖witnessZeroMode 0‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp [Finset.mem_singleton.not.mp hα]
    have hdom : Summable (fun α : ℕ →₀ ℕ ↦
        (if α = 0 then ‖witnessZeroMode 0‖ ^ 2 else 0) + (twoN α : ℝ) ^ (-2 : ℝ)) :=
      hc0.add (summable_twoN_rpow_neg (by norm_num : (1 : ℝ) < 2))
    refine hdom.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg le_rfl α))
      fun α ↦ ?_
    by_cases hα : α = 0
    · subst hα; simp only [witnessInit, ↓reduceIte, hidaDualWeight_zero, mul_one]
      linarith [(twoN_rpow_pos (0 : ℕ →₀ ℕ) (-2)).le]
    · simp only [witnessInit, hα, ↓reduceIte, norm_smul, Real.norm_of_nonneg
        (twoN_rpow_pos _ _).le, norm_one, mul_one]
      have hsq : ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 = (twoN α : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; norm_num
      have hw : hidaDualWeight 2 2 α ≤ (twoN α : ℝ) ^ (-2 : ℝ) := by
        rw [hidaDualWeight_apply]
        have hf1 : (miFact α : ℝ) * (Real.Gamma ((2 : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ ≤ 1 := by
          rw [show (2 : ℝ) ^ (miLen α ^ 3) + 1 = (((2 ^ (miLen α ^ 3) : ℕ) : ℝ)) + 1 by
              push_cast; rfl, Real.Gamma_nat_eq_factorial, ← div_eq_mul_inv,
            div_le_one (by positivity)]
          exact_mod_cast miFact_le_pow_cube_factorial le_rfl α
        calc (miFact α : ℝ) * (Real.Gamma ((2 : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-2 : ℝ)
            ≤ 1 * (twoN α : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hf1 (twoN_rpow_pos _ _).le
          _ = _ := one_mul _
      have hpow4 : (twoN α : ℝ) ^ (-4 : ℝ) ≤ 1 := twoN_rpow_le_one (by norm_num)
      calc ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 * hidaDualWeight 2 2 α
          ≤ 1 * (twoN α : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul (hsq ▸ hpow4) hw (hidaDualWeight_nonneg le_rfl α) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_left (by positivity)
  · refine inBanachHidaDist_iff.mpr ?_
    have hc0 : Summable (fun α : ℕ →₀ ℕ ↦
        if α = 0 then ‖witnessMulGen 0 (witnessZeroMode 0)‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp [Finset.mem_singleton.not.mp hα]
    have hdom : Summable (fun α : ℕ →₀ ℕ ↦
        (if α = 0 then ‖witnessMulGen 0 (witnessZeroMode 0)‖ ^ 2 else 0) +
          4 * (twoN α : ℝ) ^ (-2 : ℝ)) :=
      hc0.add ((summable_twoN_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 4)
    refine hdom.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg le_rfl α))
      fun α ↦ ?_
    rw [witnessSemigroups_generator_apply α (witnessInit α) _]
    by_cases hα : α = 0
    · subst hα
      simp only [witnessInit, ↓reduceIte, hidaDualWeight_zero, mul_one]
      linarith [(twoN_rpow_pos (0 : ℕ →₀ ℕ) (-2)).le]
    · have hmul_bd : ‖witnessMulGen α (witnessInit α)‖ ≤ 2 * (twoN α : ℝ) ^ (-2 : ℝ) := by
        refine ((witnessMulGen α).le_opNorm _).trans ?_
        have hn : ‖witnessInit α‖ = (twoN α : ℝ) ^ (-2 : ℝ) := by
          simp [witnessInit, hα, norm_smul]
        rw [hn]; exact mul_le_mul_of_nonneg_right (norm_witnessMulGen_le α) (twoN_rpow_pos _ _).le
      have hsq : ‖witnessMulGen α (witnessInit α)‖ ^ 2 ≤ 4 * (twoN α : ℝ) ^ (-4 : ℝ) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hmul_bd 2
        have hrpow : ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 = (twoN α : ℝ) ^ (-4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; norm_num
        nlinarith [hrpow]
      have hw : hidaDualWeight 2 2 α ≤ (twoN α : ℝ) ^ (-2 : ℝ) := by
        rw [hidaDualWeight_apply]
        have hf1 : (miFact α : ℝ) * (Real.Gamma ((2 : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ ≤ 1 := by
          rw [show (2 : ℝ) ^ (miLen α ^ 3) + 1 = (((2 ^ (miLen α ^ 3) : ℕ) : ℝ)) + 1 by
              push_cast; rfl, Real.Gamma_nat_eq_factorial, ← div_eq_mul_inv,
            div_le_one (by positivity)]
          exact_mod_cast miFact_le_pow_cube_factorial le_rfl α
        calc (miFact α : ℝ) * (Real.Gamma ((2 : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-2 : ℝ)
            ≤ 1 * (twoN α : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hf1 (twoN_rpow_pos _ _).le
          _ = _ := one_mul _
      have hpow4 : (twoN α : ℝ) ^ (-4 : ℝ) ≤ 1 := twoN_rpow_le_one (by norm_num)
      calc ‖witnessMulGen α (witnessInit α)‖ ^ 2 * hidaDualWeight 2 2 α
          ≤ (4 * 1) * (twoN α : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul (by linarith) hw (hidaDualWeight_nonneg le_rfl α) (by positivity)
        _ = 4 * (twoN α : ℝ) ^ (-2 : ℝ) := by ring
        _ ≤ _ := by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), zero_add]

theorem witness_assumptionA3 : AssumptionA3 (1 : ℝ) witnessForcing := by
  rw [assumptionA3_iff, inGenProcessC1Union_iff]
  refine ⟨2, le_rfl, 2, by norm_num, inGenProcessC1_iff.mpr ?_⟩
  have hc1_eval :
      ContinuousOn (fun t ↦ entireEval witnessCoeffA (witnessZeroMode t)) (Set.Icc 0 1) ∧
      ContinuousOn
        (fun t ↦ witnessZeroModeDeriv t * entireDeriv witnessCoeffA 1 (witnessZeroMode t))
        (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt (fun τ ↦ entireEval witnessCoeffA (witnessZeroMode τ))
        (witnessZeroModeDeriv t * entireDeriv witnessCoeffA 1 (witnessZeroMode t))
        (Set.Icc 0 1) t :=
    c1On_entireEval_comp witness_entireCoeffs
      (fun t _ ↦ (hasDerivAt_witnessZeroMode t).continuousAt.continuousWithinAt)
      continuous_witnessZeroModeDeriv.continuousOn
      (fun t _ ↦ (hasDerivAt_witnessZeroMode t).hasDerivWithinAt)
  let v : WitnessAlg := ⟨fun ξ ↦ 1 + (ξ : ℝ), continuous_const.add continuous_subtype_val⟩
  let u₀'' : ℝ → WitnessAlg := fun t ↦ Real.exp (-t) • v
  have hderiv₀ : ∀ t : ℝ, HasDerivAt witnessZeroModeDeriv (u₀'' t) t := by
    intro t
    have heq : witnessZeroModeDeriv = fun τ : ℝ ↦ (-Real.exp (-τ)) • v := by
      ext τ ξ; simp [witnessZeroModeDeriv, v, smul_eq_mul]
    have hd0 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hd : HasDerivAt (fun τ : ℝ ↦ -Real.exp (-τ)) (Real.exp (-t)) t := by
      simpa [neg_mul, one_mul, neg_neg] using hd0.const_mul (-1 : ℝ)
    rw [heq]; exact hd.smul_const v
  have hf_c1 : ∀ α : ℕ →₀ ℕ, ∃ f' : ℝ → WitnessAlg, ContinuousOn f' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt (witnessForcing α) (f' t) (Set.Icc 0 1) t := by
    intro α
    by_cases hα : α = 0
    · subst hα
      let f0' : ℝ → WitnessAlg := fun t ↦ u₀'' t - witnessMulGen 0 (witnessZeroModeDeriv t) -
        witnessZeroModeDeriv t * entireDeriv witnessCoeffA 1 (witnessZeroMode t)
      refine ⟨f0', ?_, fun t ht ↦ ?_⟩
      · exact (((((Real.continuous_exp.comp continuous_id.neg).smul
            continuous_const).continuousOn).sub
          ((witnessMulGen 0).continuous.comp_continuousOn
            continuous_witnessZeroModeDeriv.continuousOn))).sub hc1_eval.2.1
      · have h1 := (hderiv₀ t).hasDerivWithinAt (s := Set.Icc 0 1)
        have h2 := ((witnessMulGen 0).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_witnessZeroMode t)).hasDerivWithinAt (s := Set.Icc 0 1)
        have h3 := hc1_eval.2.2 t ht
        exact ((h1.sub h2).sub h3).congr (fun τ _ ↦ by simp [witnessForcing])
          (by simp [witnessForcing])
    · let c : ℝ → WitnessAlg := fun _ ↦ ((twoN α : ℝ) ^ (-2 : ℝ)) • (1 : WitnessAlg)
      refine ⟨c, continuousOn_const, fun t _ ↦ ?_⟩
      have heq : witnessForcing α =
          fun τ : ℝ ↦ ((twoN α : ℝ) ^ (-2 : ℝ) * (1 + τ)) • (1 : WitnessAlg) := by
        ext τ ξ; simp [witnessForcing, hα]
      have hd : HasDerivAt (fun τ : ℝ ↦ (twoN α : ℝ) ^ (-2 : ℝ) * (1 + τ))
          ((twoN α : ℝ) ^ (-2 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul ((twoN α : ℝ) ^ (-2 : ℝ))
      rw [heq]; exact (hd.smul_const (1 : WitnessAlg)).hasDerivWithinAt
  refine ⟨hf_c1, ?_⟩
  let C₀ : ℝ :=
    (supNormOn 1 (witnessForcing 0) +
      supNormOn 1 (derivWithin (witnessForcing 0) (Set.Icc 0 1))) ^ 2
  have hc0 : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then C₀ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp [Finset.mem_singleton.not.mp hα]
  have hdom : Summable (fun α : ℕ →₀ ℕ ↦
      (if α = 0 then C₀ else 0) + 9 * (twoN α : ℝ) ^ (-2 : ℝ)) :=
    hc0.add ((summable_twoN_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 9)
  refine hdom.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg le_rfl α))
    fun α ↦ ?_
  by_cases hα : α = 0
  · subst hα
    simp only [C₀, hidaDualWeight_zero, mul_one, ↓reduceIte]
    linarith [(twoN_rpow_pos (0 : ℕ →₀ ℕ) (-2)).le]
  · have hs1 : supNormOn 1 (witnessForcing α) ≤ 2 * (twoN α : ℝ) ^ (-2 : ℝ) := by
      refine supNormOn_le_of_forall zero_le_one fun t ht ↦ ?_
      simp only [witnessForcing, hα, ↓reduceIte, norm_smul, Real.norm_eq_abs, norm_one, mul_one]
      rw [abs_mul, abs_of_nonneg (twoN_rpow_pos _ _).le, abs_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, (twoN_rpow_pos α (-2)).le]
    have hs2 : supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1)) ≤
        (twoN α : ℝ) ^ (-2 : ℝ) := by
      refine supNormOn_le_of_forall zero_le_one fun t ht ↦ ?_
      have heq_f : witnessForcing α = fun τ : ℝ ↦
          ((twoN α : ℝ) ^ (-2 : ℝ) * (1 + τ)) • (1 : WitnessAlg) := by
        ext τ ξ; simp [witnessForcing, hα]
      have hd : HasDerivWithinAt (witnessForcing α) (((twoN α : ℝ) ^ (-2 : ℝ)) • (1 : WitnessAlg))
          (Set.Icc 0 1) t := by
        have hd1 : HasDerivAt (fun τ : ℝ ↦ (twoN α : ℝ) ^ (-2 : ℝ) * (1 + τ))
            ((twoN α : ℝ) ^ (-2 : ℝ)) t := by
          simpa using ((hasDerivAt_id t).const_add 1).const_mul ((twoN α : ℝ) ^ (-2 : ℝ))
        rw [heq_f]; exact (hd1.smul_const (1 : WitnessAlg)).hasDerivWithinAt
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
      rw [hd.derivWithin huniq, norm_smul, Real.norm_of_nonneg (twoN_rpow_pos _ _).le, norm_one,
        mul_one]
    have hsq : (supNormOn 1 (witnessForcing α) +
        supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2 ≤
        9 * (twoN α : ℝ) ^ (-4 : ℝ) := by
      have hsum_le : supNormOn 1 (witnessForcing α) +
          supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1)) ≤
          3 * (twoN α : ℝ) ^ (-2 : ℝ) := by linarith
      have h1 := pow_le_pow_left₀
        (add_nonneg (supNormOn_nonneg 1 _) (supNormOn_nonneg 1 _)) hsum_le 2
      have hrpow : ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 = (twoN α : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; norm_num
      nlinarith [hrpow]
    have hw : hidaDualWeight 2 2 α ≤ (twoN α : ℝ) ^ (-2 : ℝ) := by
      rw [hidaDualWeight_apply]
      have hf1 : (miFact α : ℝ) * (Real.Gamma ((2 : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ ≤ 1 := by
        rw [show (2 : ℝ) ^ (miLen α ^ 3) + 1 = (((2 ^ (miLen α ^ 3) : ℕ) : ℝ)) + 1 by
            push_cast; rfl, Real.Gamma_nat_eq_factorial, ← div_eq_mul_inv,
          div_le_one (by positivity)]
        exact_mod_cast miFact_le_pow_cube_factorial le_rfl α
      calc (miFact α : ℝ) * (Real.Gamma ((2 : ℝ) ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-2 : ℝ)
          ≤ 1 * (twoN α : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hf1 (twoN_rpow_pos _ _).le
        _ = _ := one_mul _
    have hpow4 : (twoN α : ℝ) ^ (-4 : ℝ) ≤ 1 := twoN_rpow_le_one (by norm_num)
    calc (supNormOn 1 (witnessForcing α) +
          supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2 * hidaDualWeight 2 2 α
        ≤ (9 * 1) * (twoN α : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul (by linarith) hw (hidaDualWeight_nonneg le_rfl α) (by positivity)
      _ = 9 * (twoN α : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ _ := by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), zero_add]

theorem witness_zeroModeSol :
    IsZeroModeClassicalSol (witnessSemigroups 0) witnessCoeffA (witnessForcing 0) 1
      (witnessInit 0) witnessZeroMode := by
  rw [isZeroModeClassicalSol_iff]
  refine ⟨by simp [witnessInit],
    ⟨witnessZeroModeDeriv, continuous_witnessZeroModeDeriv.continuousOn,
      fun t _ ↦ (hasDerivAt_witnessZeroMode t).hasDerivWithinAt⟩,
    fun t ht ↦ ?_⟩
  have hdom : witnessZeroMode t ∈ (witnessSemigroups 0).generator.domain := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
    simp [witnessSemigroups, StronglyContinuousSemigroup.ofBounded_domain_eq_top]
  refine ⟨hdom, ?_⟩
  rw [witnessSemigroups_generator_apply 0 (witnessZeroMode t) hdom]
  have hfor : witnessForcing 0 t =
      witnessZeroModeDeriv t - witnessMulGen 0 (witnessZeroMode t) -
        entireEval witnessCoeffA (witnessZeroMode t) := by
    simp [witnessForcing]
  rw [hfor, show witnessMulGen 0 (witnessZeroMode t) +
        entireEval witnessCoeffA (witnessZeroMode t) +
      (witnessZeroModeDeriv t - witnessMulGen 0 (witnessZeroMode t) -
        entireEval witnessCoeffA (witnessZeroMode t)) = witnessZeroModeDeriv t by abel]
  exact (hasDerivAt_witnessZeroMode t).hasDerivWithinAt

theorem witness_assumptionA4 :
    AssumptionA4 witnessSemigroups witnessCoeffA witnessForcing 1 witnessInit := by
  rw [assumptionA4_iff]
  refine ⟨witnessZeroMode, witness_zeroModeSol, fun v₀ hv₀ ↦ ?_⟩
  have hv₀_cont : ContinuousOn v₀ (Set.Icc 0 1) := hv₀.continuousOn
  have hu₀_cont : ContinuousOn witnessZeroMode (Set.Icc 0 1) := witness_zeroModeSol.continuousOn
  let R : ℝ := max (supNormOn 1 v₀) (supNormOn 1 witnessZeroMode)
  have hR0 : 0 ≤ R := le_max_of_le_left (supNormOn_nonneg 1 _)
  let M_Φ : ℝ := majorantDeriv witnessCoeffA 1 R
  have hMΦ0 : 0 ≤ M_Φ := majorantDeriv_nonneg _ 1 hR0
  let L : ℝ := 2 + M_Φ
  have hlips : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖entireEval witnessCoeffA (v₀ t) - entireEval witnessCoeffA (witnessZeroMode t)‖ ≤
        M_Φ * ‖v₀ t - witnessZeroMode t‖ := fun t ht ↦ by
    have hv_ball : v₀ t ∈ Metric.closedBall (0 : WitnessAlg) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_supNormOn_of_continuousOn hv₀_cont ht).trans (le_max_left _ _)
    have hu_ball : witnessZeroMode t ∈ Metric.closedBall (0 : WitnessAlg) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_supNormOn_of_continuousOn hu₀_cont ht).trans (le_max_right _ _)
    have hdiff : ∀ z ∈ Metric.closedBall (0 : WitnessAlg) R,
        HasFDerivAt (entireEval witnessCoeffA)
          ((ContinuousLinearMap.mul ℝ WitnessAlg).flip (entireDeriv witnessCoeffA 1 z)) z :=
      fun z _ ↦ (hasAlgebraDerivAt_entireEval witness_entireCoeffs z).hasFDerivAt
    have hbd : ∀ z ∈ Metric.closedBall (0 : WitnessAlg) R,
        ‖fderiv ℝ (entireEval witnessCoeffA) z‖ ≤ M_Φ := fun z hz ↦ by
      rw [(hdiff z hz).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hMΦ0 fun y ↦ ?_
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      have hz_norm : ‖z‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
      have hd1 : ‖entireDeriv witnessCoeffA 1 z‖ ≤ M_Φ :=
        (norm_entireDeriv_le_majorantDeriv witness_entireCoeffs 1 z).trans
          (majorantDeriv_mono witness_entireCoeffs 1 (norm_nonneg z) hz_norm)
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hd1 (norm_nonneg y)).trans_eq
        (mul_comm _ _))
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hdiff z hz).differentiableAt) hbd (convex_closedBall (0 : WitnessAlg) R)
      hu_ball hv_ball
  let w : ℝ → WitnessAlg := fun t ↦ v₀ t - witnessZeroMode t
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := hv₀_cont.sub hu₀_cont
  have hw0 : w 0 = 0 := by
    simp [w, (isZeroModeClassicalSol_iff.mp hv₀).1,
      (isZeroModeClassicalSol_iff.mp witness_zeroModeSol).1]
  have hw_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt w
        (witnessMulGen 0 (w t) +
          (entireEval witnessCoeffA (v₀ t) - entireEval witnessCoeffA (witnessZeroMode t)))
        (Set.Ici t) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · obtain ⟨v₀', hv₀'_cont, hv₀'_deriv⟩ := hv₀.exists_c1Deriv
      let rhs : ℝ → WitnessAlg := fun τ ↦
        witnessMulGen 0 (v₀ τ) + entireEval witnessCoeffA (v₀ τ) + witnessForcing 0 τ
      have hfor_cont : ContinuousOn (witnessForcing 0) (Set.Icc 0 1) := by
        have hfor_eq : witnessForcing 0 = fun τ ↦
            witnessZeroModeDeriv τ - witnessMulGen 0 (witnessZeroMode τ) -
              entireEval witnessCoeffA (witnessZeroMode τ) := by
          ext τ ξ; simp [witnessForcing]
        rw [hfor_eq]
        exact ((continuous_witnessZeroModeDeriv.continuousOn).sub
          ((witnessMulGen 0).continuous.comp_continuousOn hu₀_cont)).sub
          ((continuous_entireEval witness_entireCoeffs).comp_continuousOn hu₀_cont)
      have hrhs_cont : ContinuousOn rhs (Set.Icc 0 1) :=
        (((witnessMulGen 0).continuous.comp_continuousOn hv₀_cont).add
          ((continuous_entireEval witness_entireCoeffs).comp_continuousOn hv₀_cont)).add
          hfor_cont
      have h_eq_Ioo : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, v₀' τ = rhs τ := fun τ hτ ↦ by
        obtain ⟨hvt, hdv⟩ := (isZeroModeClassicalSol_iff.mp hv₀).2.2 τ ⟨hτ.1, hτ.2.le⟩
        rw [witnessSemigroups_generator_apply 0 (v₀ τ) hvt] at hdv
        have hd1 : HasDerivAt v₀ (rhs τ) τ := hdv.hasDerivAt (Ioc_mem_nhds hτ.1 hτ.2)
        have hd2 : HasDerivAt v₀ (v₀' τ) τ :=
          (hv₀'_deriv τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
        exact hd2.unique hd1
      have : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (closure_Ioo (zero_ne_one' ℝ) ▸ left_mem_Icc.mpr zero_le_one)
      have hv0_eq : v₀' 0 = rhs 0 := tendsto_nhds_unique
        (((hv₀'_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr'
            (eventually_nhdsWithin_of_forall h_eq_Ioo))
        ((hrhs_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self))
      have hdv0 : HasDerivWithinAt v₀ (rhs 0) (Set.Ici 0) 0 := by
        have h0 := (hv₀'_deriv 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one,
            fun τ (hτ : τ ∈ Set.Iio 1 ∩ Set.Ici 0) ↦ ⟨hτ.2, hτ.1.le⟩⟩)
        rwa [hv0_eq] at h0
      have hdu0 := (hasDerivAt_witnessZeroMode 0).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
      have hfor0 : witnessForcing 0 0 = witnessZeroModeDeriv 0 -
          witnessMulGen 0 (witnessZeroMode 0) - entireEval witnessCoeffA (witnessZeroMode 0) := by
        simp [witnessForcing]
      convert hdv0.sub hdu0 using 1
      dsimp [rhs, w]; rw [hfor0, map_sub]; abel
    · obtain ⟨hvt, hdv⟩ := (isZeroModeClassicalSol_iff.mp hv₀).2.2 t ⟨ht_pos, ht.2.le⟩
      rw [witnessSemigroups_generator_apply 0 (v₀ t) hvt] at hdv
      have hfor : witnessForcing 0 t =
          witnessZeroModeDeriv t - witnessMulGen 0 (witnessZeroMode t) -
            entireEval witnessCoeffA (witnessZeroMode t) := by
        simp [witnessForcing]
      have hdv' : HasDerivWithinAt v₀
          (witnessMulGen 0 (v₀ t) + entireEval witnessCoeffA (v₀ t) + witnessForcing 0 t)
          (Set.Ioi t) t :=
        (hdv.hasDerivAt (Ioc_mem_nhds ht_pos ht.2)).hasDerivWithinAt
      have hdu' := (hasDerivAt_witnessZeroMode t).hasDerivWithinAt (s := Set.Ioi t)
      have hdiff_Ioi : HasDerivWithinAt w
          (witnessMulGen 0 (w t) + (entireEval witnessCoeffA (v₀ t) -
            entireEval witnessCoeffA (witnessZeroMode t))) (Set.Ioi t) t := by
        convert hdv'.sub hdu' using 1
        rw [hfor, map_sub]; abel
      exact (hasDerivWithinAt_Ioi_iff_Ici.mp hdiff_Ioi)
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t‖ ≤ gronwallBound 0 L 0 (t - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le hw_cont hw_deriv (by simp [hw0]) ?_
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have h1 : ‖witnessMulGen 0 (w t)‖ ≤ 2 * ‖w t‖ :=
      ((witnessMulGen 0).le_opNorm (w t)).trans
        (mul_le_mul_of_nonneg_right (norm_witnessMulGen_le 0) (norm_nonneg _))
    have h2 : ‖entireEval witnessCoeffA (v₀ t) - entireEval witnessCoeffA (witnessZeroMode t)‖ ≤
        M_Φ * ‖w t‖ := hlips t ht_icc
    calc ‖witnessMulGen 0 (w t) +
            (entireEval witnessCoeffA (v₀ t) - entireEval witnessCoeffA (witnessZeroMode t))‖
        ≤ ‖witnessMulGen 0 (w t)‖ +
            ‖entireEval witnessCoeffA (v₀ t) - entireEval witnessCoeffA (witnessZeroMode t)‖ :=
          norm_add_le _ _
      _ ≤ 2 * ‖w t‖ + M_Φ * ‖w t‖ := add_le_add h1 h2
      _ = L * ‖w t‖ + 0 := by dsimp [L]; ring
  intro t ht
  have h0 : ‖w t‖ ≤ 0 := (hgron t ht).trans_eq (gronwallBound_ε0_δ0 L (t - 0))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Non-degeneracy of the joint witness on `WitnessAlg = C([0, 1], ℝ)`: non-zero generators,
nonlinear `Φ`, non-zero chaos initial data across all modes, time-varying zero-mode trajectory,
and non-zero forcing across all modes. -/
theorem witness_nondegenerate :
    (∀ α : ℕ →₀ ℕ, witnessMulGen α ≠ 0) ∧
      witnessCoeffA 2 ≠ 0 ∧
      (∀ α : ℕ →₀ ℕ, witnessInit α ≠ 0) ∧
      witnessZeroMode 0 ≠ witnessZeroMode 1 ∧
      (∀ α : ℕ →₀ ℕ, witnessForcing α 0 ≠ 0) := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨fun α h ↦ ?_, fun h ↦ ?_, fun α h ↦ ?_, fun h ↦ ?_, fun α h ↦ ?_⟩
  · have hv := congrArg (fun op : WitnessAlg →L[ℝ] WitnessAlg ↦ op 1 x₀) h
    have hne : -((1 + (x₀ : ℝ)) / ((miLen α : ℝ) + 1)) ≠ 0 :=
      neg_ne_zero.mpr (by dsimp [x₀]; positivity)
    exact hne (by simpa [witnessMulGen] using hv)
  · have hv := congrArg (fun f : WitnessAlg ↦ f x₀) h
    simp [witnessCoeffA, expLinearCoeff_succ, x₀] at hv
  · have hv := congrArg (fun f : WitnessAlg ↦ f x₀) h
    by_cases hα : α = 0
    · subst hα; simp [witnessInit, witnessZeroMode, x₀] at hv
    · have hpos : (0 : ℝ) < (twoN α : ℝ) ^ (-2 : ℝ) := twoN_rpow_pos α (-2)
      have hv0 : (twoN α : ℝ) ^ (-2 : ℝ) = 0 := by
        simpa only [witnessInit, ite_eq_right_iff.mpr (fun h ↦ absurd h hα),
          ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
          smul_eq_mul, mul_one] using hv
      linarith
  · have hv := congrArg (fun f : WitnessAlg ↦ f x₀) h
    simp [witnessZeroMode, x₀] at hv
    have hne : Real.exp (-1) ≠ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).ne
    exact hne hv.symm
  · have hv := congrArg (fun f : WitnessAlg ↦ f x₀) h
    by_cases hα : α = 0
    · subst hα
      have hev : entireEval witnessCoeffA (witnessZeroMode 0) x₀ = 2 - 2 * Real.exp 1 := by
        let ev : WitnessAlg →+* ℝ :=
          { toFun := fun f ↦ f x₀, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have hevc : Continuous ev := continuous_eval_const x₀
        have hsum := (witness_entireCoeffs.summable_mul_pow (witnessZeroMode 0)).hasSum
        have hmap := hsum.map ev.toAddMonoidHom hevc
        have hts : ev (entireEval witnessCoeffA (witnessZeroMode 0)) =
            ∑' n : ℕ, ev (witnessCoeffA n * witnessZeroMode 0 ^ n) := by
          rw [entireEval_apply]; exact hmap.tsum_eq.symm
        change ev (entireEval witnessCoeffA (witnessZeroMode 0)) = _
        rw [hts]
        have hterm : (fun n : ℕ ↦ ev (witnessCoeffA n * witnessZeroMode 0 ^ n)) =
            fun n : ℕ ↦ expLinearCoeff 2 (-2) n * (1 : ℝ) ^ n := by
          ext n
          simp [ev, witnessCoeffA, witnessZeroMode, x₀]
        rw [hterm, ← entireEval_apply, entireEval_expLinearCoeff]; ring
      have h0 : witnessForcing 0 0 x₀ = 2 * Real.exp 1 - 2 := by
        simp only [witnessForcing, ↓reduceIte, ContinuousMap.sub_apply]
        rw [hev]
        have hd0 : witnessZeroModeDeriv 0 x₀ = -1 := by simp [witnessZeroModeDeriv, x₀]
        have hm0 : witnessMulGen 0 (witnessZeroMode 0) x₀ = -1 := by
          simp [witnessMulGen, witnessZeroMode, x₀]
        rw [hd0, hm0]; ring
      rw [h0, ContinuousMap.zero_apply] at hv
      have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      linarith
    · have hpos : (0 : ℝ) < (twoN α : ℝ) ^ (-2 : ℝ) := twoN_rpow_pos α (-2)
      have hv0 : (twoN α : ℝ) ^ (-2 : ℝ) * (1 + 0) = 0 := by
        simpa only [witnessForcing, ite_eq_right_iff.mpr (fun h ↦ absurd h hα),
          ContinuousMap.smul_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
          smul_eq_mul, mul_one] using hv
      linarith

private lemma witness_classicalSol_aux (u : (ℕ →₀ ℕ) → ℝ → WitnessAlg)
    (hu : u = propagatorCoeff witnessSemigroups witnessCoeffA witnessInit witnessForcing 1
      witnessZeroMode)
    (U : (ℕ →₀ ℕ) → ℝ) (hU : ∀ β : ℕ →₀ ℕ, U β = supNormOn 1 (u β)) :
    IsClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 u ∧
      IsAlmostClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 u := by
  have halm :
      IsAlmostClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 u := by
    rw [hu]
    exact (exists_almostClassicalSol_of_zeroModeSol zero_le_one witness_entireCoeffs
      witness_assumptionA1 witness_assumptionA2 witness_assumptionA3 witness_zeroModeSol).1
  refine ⟨isClassicalSol_iff.mpr ⟨halm, ?_⟩, halm⟩
  obtain ⟨r_u, hr_u, p_u, hp_u, hc_u⟩ :=
    inGenProcessC0Union_iff.mp (theorem_2_1_inGenProcessC0 zero_le_one witness_entireCoeffs
      witness_assumptionA1 witness_assumptionA2 witness_assumptionA3 witness_zeroModeSol)
  rw [← hu] at hc_u
  have hU_nn : ∀ β : ℕ →₀ ℕ, 0 ≤ U β := fun β ↦ hU β ▸ supNormOn_nonneg 1 (u β)
  have hU_norm : ∀ β : ℕ →₀ ℕ, ‖U β‖ = U β := fun β ↦ Real.norm_of_nonneg (hU_nn β)
  have hU_mem : InBanachHidaDist r_u p_u U := by
    rw [inBanachHidaDist_iff]
    refine (inGenProcessC0_iff.mp hc_u).2.congr fun β ↦ ?_
    rw [hU_norm β, hU β]
  obtain ⟨s, hrs, q, hpq, hW_mem⟩ :=
    wickAnalyticCoeff_inBanachHidaDist witness_entireCoeffs.majorant hr_u hp_u hU_mem
  obtain ⟨r_f, hr_f, p_f, hp_f, hf_c1⟩ :=
    inGenProcessC1Union_iff.mp (assumptionA3_iff.mp witness_assumptionA3)
  let S : ℝ := max s r_f
  let Q : ℝ := max q p_f
  have hS2 : 2 ≤ S := (hr_u.trans hrs).trans (le_max_left _ _)
  have hQ0 : 0 ≤ Q := (hp_u.trans hpq.le).trans (le_max_left _ _)
  have hU_SQ : InBanachHidaDist S Q U :=
    (hU_mem.mono_r hr_u (hrs.trans (le_max_left _ _))).mono_p hS2
      (hpq.le.trans (le_max_left _ _))
  have hW_SQ : InBanachHidaDist S Q (wickAnalyticCoeff (majorantCoeff witnessCoeffA) U) :=
    (hW_mem.mono_r (hr_u.trans hrs) (le_max_left _ _)).mono_p hS2 (le_max_left _ _)
  have hf_SQ : InGenProcessC1 1 S Q witnessForcing :=
    inGenProcessC1_iff.mpr ⟨(inGenProcessC1_iff.mp hf_c1).1,
      (inGenProcessC1_iff.mp hf_c1).2.of_nonneg_of_le
        (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hS2 α)) fun α ↦
        mul_le_mul_of_nonneg_left
          (hidaDualWeight_anti hr_f (le_max_right _ _) (le_max_right _ _) α) (sq_nonneg _)⟩
  let M_Φ : ℝ := majorantDeriv witnessCoeffA 1 (U 0)
  have hMΦ0 : 0 ≤ M_Φ := majorantDeriv_nonneg _ 1 (hU_nn 0)
  have hu0_eq : u 0 = witnessZeroMode := by rw [hu, propagatorCoeff_zero]
  have hc1_u : ∀ α : ℕ →₀ ℕ, ∃ u' : ℝ → WitnessAlg, ContinuousOn u' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt (u α) (u' t) (Set.Icc 0 1) t := by
    intro α
    by_cases hα : α = 0
    · subst hα; rw [hu0_eq]; exact witness_zeroModeSol.exists_c1Deriv
    · have hsol0 := lemma_2_1_c1ClassicalSol zero_le_one witness_entireCoeffs witness_assumptionA1
        witness_assumptionA2 witness_assumptionA3 witness_zeroModeSol α hα
      rw [← hu] at hsol0
      obtain ⟨_, u', hu'c, hu'd⟩ := isC1PerturbedClassicalSolution_iff.mp hsol0
      exact ⟨u', hu'c, fun t ht ↦ (hu'd t ht).choose_spec.1⟩
  refine ⟨S, hS2, Q, hQ0, inGenProcessC1_iff.mpr ⟨hc1_u, ?_⟩⟩
  let C₀ : ℝ :=
    (supNormOn 1 (u 0) + supNormOn 1 (derivWithin (u 0) (Set.Icc 0 1))) ^ 2
  have hc0 : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then C₀ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp [Finset.mem_singleton.not.mp hα]
  let C_u : ℝ := 3 + 2 * M_Φ
  have hdom : Summable (fun α : ℕ →₀ ℕ ↦
      (if α = 0 then C₀ else 0) +
        3 * C_u ^ 2 * (‖U α‖ ^ 2 * hidaDualWeight S Q α) +
        3 * (‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ ^ 2 * hidaDualWeight S Q α) +
        3 * ((supNormOn 1 (witnessForcing α) +
          supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2 *
            hidaDualWeight S Q α)) :=
    ((hc0.add ((inBanachHidaDist_iff.mp hU_SQ).mul_left (3 * C_u ^ 2))).add
      ((inBanachHidaDist_iff.mp hW_SQ).mul_left 3)).add ((inGenProcessC1_iff.mp hf_SQ).2.mul_left 3)
  refine hdom.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hS2 α))
    fun α ↦ ?_
  by_cases hα : α = 0
  · subst hα
    simp only [C₀, hidaDualWeight_zero, mul_one, ↓reduceIte]
    have h1 : 0 ≤ 3 * C_u ^ 2 * (‖U 0‖ ^ 2 * 1) := by positivity
    have h2 : 0 ≤ 3 * (‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U 0‖ ^ 2 * 1) := by
      positivity
    have h3 : 0 ≤ 3 * ((supNormOn 1 (witnessForcing 0) +
        supNormOn 1 (derivWithin (witnessForcing 0) (Set.Icc 0 1))) ^ 2 * 1) := by positivity
    linarith
  · have hsol0 := lemma_2_1_c1ClassicalSol zero_le_one witness_entireCoeffs witness_assumptionA1
      witness_assumptionA2 witness_assumptionA3 witness_zeroModeSol α hα
    rw [← hu] at hsol0
    obtain ⟨_, _, _, hu'_d⟩ := isC1PerturbedClassicalSolution_iff.mp hsol0
    have hderiv_le : supNormOn 1 (derivWithin (u α) (Set.Icc 0 1)) ≤
        (2 + 2 * M_Φ) * U α + ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ +
          supNormOn 1 (witnessForcing α) := by
      refine supNormOn_le_of_forall zero_le_one fun t ht ↦ ?_
      obtain ⟨hut, hdt, heq⟩ := hu'_d t ht
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
      rw [hdt.derivWithin huniq, heq, witnessSemigroups_generator_apply α (u α t) hut]
      have hA_bd : ‖witnessMulGen α (u α t)‖ ≤ 2 * U α := by
        rw [hU α]
        exact ((witnessMulGen α).le_opNorm _).trans
          (mul_le_mul (norm_witnessMulGen_le α)
            (norm_le_supNormOn_of_continuousOn ((inGenProcessC0_iff.mp hc_u).1 α) ht)
            (norm_nonneg _) (by norm_num))
      have hB_bd : ‖pertMulOp witnessCoeffA witnessZeroMode t (u α t)‖ ≤ M_Φ * U α := by
        dsimp [M_Φ]
        rw [pertMulOp_apply, hU α, hU 0, hu0_eq]
        refine (norm_mul_le _ _).trans (mul_le_mul ?_
          (norm_le_supNormOn_of_continuousOn ((inGenProcessC0_iff.mp hc_u).1 α) ht)
          (norm_nonneg _) (majorantDeriv_nonneg _ 1 (supNormOn_nonneg 1 _)))
        have hu0_bd : ‖witnessZeroMode t‖ ≤ supNormOn 1 witnessZeroMode := by
          rw [← hu0_eq]
          exact norm_le_supNormOn_of_continuousOn ((inGenProcessC0_iff.mp hc_u).1 0) ht
        exact (norm_entireDeriv_le_majorantDeriv witness_entireCoeffs 1 _).trans
          (majorantDeriv_mono witness_entireCoeffs 1 (norm_nonneg _) hu0_bd)
      have hrem_bd : ‖wickRemainder witnessCoeffA (fun β ↦ u β t) α‖ ≤
          wickRemainder (majorantCoeff witnessCoeffA) U α := by
        refine (norm_wickRemainder_le witness_entireCoeffs (fun β ↦ u β t) α).trans ?_
        rw [wickRemainder_apply]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcoef : majorantDeriv witnessCoeffA k ‖u 0 t‖ / (Nat.factorial k : ℝ) ≤
            entireEval (divFactDerivCoeff (majorantCoeff witnessCoeffA) k) (U 0) := by
          rw [entireEval_divFactDerivCoeff, ← majorantDeriv_eq_entireDeriv, smul_eq_mul,
            inv_mul_eq_div, hU 0]
          exact div_le_div_of_nonneg_right
            (majorantDeriv_mono witness_entireCoeffs k (norm_nonneg _)
              (norm_le_supNormOn_of_continuousOn ((inGenProcessC0_iff.mp hc_u).1 0) ht))
            (Nat.cast_nonneg _)
        have hsum_δ : ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, ‖u (δ i) t‖ ≤
            ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, U (δ i) :=
          Finset.sum_le_sum fun δ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ (norm_le_supNormOn_of_continuousOn
              ((inGenProcessC0_iff.mp hc_u).1 (δ i)) ht).trans_eq (hU (δ i)).symm
        refine mul_le_mul hcoef hsum_δ
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) ?_
        rw [entireEval_divFactDerivCoeff, ← majorantDeriv_eq_entireDeriv, smul_eq_mul,
          inv_mul_eq_div]
        exact div_nonneg (majorantDeriv_nonneg _ k (hU_nn 0)) (Nat.cast_nonneg _)
      have hrem_eq : wickRemainder (majorantCoeff witnessCoeffA) U α =
          wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α -
            entireDeriv (majorantCoeff witnessCoeffA) 1 (U 0) * U α := by
        have hdec := wickAnalyticCoeff_eq_deriv_add_remainder witness_entireCoeffs.majorant U hα
        linarith only [hdec]
      have hf_bd : ‖witnessForcing α t‖ ≤ supNormOn 1 (witnessForcing α) :=
        norm_le_supNormOn_of_continuousOn
          ((inGenProcessC0_iff.mp (hf_c1.inGenProcessC0 hr_f)).1 α) ht
      have hW_abs : ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ =
          |wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α| := Real.norm_eq_abs _
      have hrem_bd2 : ‖wickRemainder witnessCoeffA (fun β ↦ u β t) α‖ ≤
          ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ + M_Φ * U α := by
        refine hrem_bd.trans ?_
        rw [hrem_eq, ← majorantDeriv_eq_entireDeriv, hW_abs]
        have hM_eq : majorantDeriv witnessCoeffA 1 (U 0) = M_Φ := rfl
        have h1 : wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α ≤
            |wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α| := le_abs_self _
        have h2 : -(M_Φ * U α) ≤ M_Φ * U α := by
          have hnn := mul_nonneg hMΦ0 (hU_nn α)
          linarith only [hnn]
        rw [hM_eq]; linarith only [h1, h2]
      calc ‖witnessMulGen α (u α t) + pertMulOp witnessCoeffA witnessZeroMode t (u α t) +
              (wickRemainder witnessCoeffA (fun β ↦ u β t) α + witnessForcing α t)‖
          ≤ ‖witnessMulGen α (u α t)‖ +
              ‖pertMulOp witnessCoeffA witnessZeroMode t (u α t)‖ +
              (‖wickRemainder witnessCoeffA (fun β ↦ u β t) α‖ + ‖witnessForcing α t‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ 2 * U α + M_Φ * U α +
              ((‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ + M_Φ * U α) +
                supNormOn 1 (witnessForcing α)) :=
            add_le_add (add_le_add hA_bd hB_bd) (add_le_add hrem_bd2 hf_bd)
        _ = (2 + 2 * M_Φ) * U α + ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ +
              supNormOn 1 (witnessForcing α) := by ring
    have hsum_le : supNormOn 1 (u α) + supNormOn 1 (derivWithin (u α) (Set.Icc 0 1)) ≤
        C_u * ‖U α‖ + ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ +
          (supNormOn 1 (witnessForcing α) +
            supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) := by
      have hfn : 0 ≤ supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1)) :=
        supNormOn_nonneg 1 _
      have hC_u : C_u = 3 + 2 * M_Φ := rfl
      calc supNormOn 1 (u α) + supNormOn 1 (derivWithin (u α) (Set.Icc 0 1))
          ≤ U α + ((2 + 2 * M_Φ) * U α + ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ +
              supNormOn 1 (witnessForcing α)) :=
            add_le_add (hU α).ge hderiv_le
        _ ≤ C_u * ‖U α‖ + ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ +
              (supNormOn 1 (witnessForcing α) +
                supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) := by
            rw [hU_norm α, hC_u]; linarith only [hfn]
    have hsq3 : (supNormOn 1 (u α) + supNormOn 1 (derivWithin (u α) (Set.Icc 0 1))) ^ 2 ≤
        3 * C_u ^ 2 * ‖U α‖ ^ 2 + 3 * ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ ^ 2 +
          3 * (supNormOn 1 (witnessForcing α) +
            supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2 := by
      have h1 := pow_le_pow_left₀ (add_nonneg (supNormOn_nonneg 1 _) (supNormOn_nonneg 1 _))
        hsum_le 2
      have h3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
        intro x y z
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      calc (supNormOn 1 (u α) + supNormOn 1 (derivWithin (u α) (Set.Icc 0 1))) ^ 2
          ≤ (C_u * ‖U α‖ + ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ +
              (supNormOn 1 (witnessForcing α) +
                supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1)))) ^ 2 := h1
        _ ≤ 3 * (C_u * ‖U α‖) ^ 2 +
              3 * ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ ^ 2 +
              3 * (supNormOn 1 (witnessForcing α) +
                supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2 := h3 _ _ _
        _ = _ := by ring
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), zero_add]
    calc (supNormOn 1 (u α) + supNormOn 1 (derivWithin (u α) (Set.Icc 0 1))) ^ 2 *
          hidaDualWeight S Q α
        ≤ (3 * C_u ^ 2 * ‖U α‖ ^ 2 +
            3 * ‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ ^ 2 +
            3 * (supNormOn 1 (witnessForcing α) +
              supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2) *
            hidaDualWeight S Q α :=
          mul_le_mul_of_nonneg_right hsq3 (hidaDualWeight_nonneg hS2 α)
      _ = 3 * C_u ^ 2 * (‖U α‖ ^ 2 * hidaDualWeight S Q α) +
            3 * (‖wickAnalyticCoeff (majorantCoeff witnessCoeffA) U α‖ ^ 2 *
              hidaDualWeight S Q α) +
            3 * ((supNormOn 1 (witnessForcing α) +
              supNormOn 1 (derivWithin (witnessForcing α) (Set.Icc 0 1))) ^ 2 *
                hidaDualWeight S Q α) := by ring

/-- The propagator solution of the concrete witness belongs to `C^1([0, 1], X) ⊗ (FS)'` and is
a full classical solution `IsClassicalSol` (as well as `IsAlmostClassicalSol`). -/
theorem witness_classicalSol :
    let u := propagatorCoeff witnessSemigroups witnessCoeffA witnessInit witnessForcing 1
      witnessZeroMode
    IsClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 u ∧
      IsAlmostClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 u :=
  witness_classicalSol_aux _ rfl _ fun _ ↦ rfl

/-- **Joint non-vacuity witness for Theorem 2.1**: all standing hypotheses (`0 ≤ T_end`,
`IsEntireCoeffSeq`, `(A1)–(A4)`) hold simultaneously and non-degenerately on
`WitnessAlg = C([0, 1], ℝ)`, and `theorem_2_1` yields the unique almost classical (and classical)
solution. -/
theorem nonvacuity_theorem_2_1 :
    (0 : ℝ) ≤ 1 ∧
      IsEntireCoeffSeq witnessCoeffA ∧
      AssumptionA1 witnessSemigroups ∧
      AssumptionA2 witnessSemigroups witnessInit ∧
      AssumptionA3 (1 : ℝ) witnessForcing ∧
      AssumptionA4 witnessSemigroups witnessCoeffA witnessForcing 1 witnessInit ∧
      (∃ u : (ℕ →₀ ℕ) → ℝ → WitnessAlg,
        IsAlmostClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 u ∧
        (∀ v : (ℕ →₀ ℕ) → ℝ → WitnessAlg,
          IsAlmostClassicalSol witnessSemigroups witnessCoeffA witnessInit witnessForcing 1 v →
          ∀ α : ℕ →₀ ℕ, Set.EqOn (v α) (u α) (Set.Icc 0 1)) ∧
        (∃ (r : ℝ) (hr : 2 ≤ r) (p : ℝ) (hp : 0 ≤ p) (hc : InGenProcessC0 1 r p u),
          ContinuousOn
            (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 1 then
              banachHidaDistOfCoeff (fun α ↦ u α t) hr hp (hc.inBanachHidaDist hr ht) else 0)
            (Set.Icc 0 1))) :=
  ⟨zero_le_one, witness_entireCoeffs, witness_assumptionA1, witness_assumptionA2,
    witness_assumptionA3, witness_assumptionA4,
    theorem_2_1 zero_le_one witness_entireCoeffs witness_assumptionA1 witness_assumptionA2
      witness_assumptionA3 witness_assumptionA4⟩

end ConcreteWitness

end Papers.arxiv_2303_07348
