module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.FedCOMV

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexamples and Errata Disproofs for FedCOM-V in `arXiv:2301.04430v1`

Formal counterexamples demonstrating the exact schedule and bound discrepancies in the literal
FedCOM-V formal statement `th:fedcom_nonconvex_formal` of `arXiv:2301.04430v1` (documented in
`README.md#formalization-notes`), constructed on genuine canonical carriers
(`EuclideanSpace ℝ (Fin 2)` quadratic loss
with a Rademacher unbiased stochastic-gradient oracle) under standard Lean axioms.

## Main declarations

- **Non-integer local step count and step-size instability**:
  `erratum_fedcom_noninteger_tau_and_step_instability`.
- **Stray variance factor `σ` in Eq. (23)**:
  `erratum_fedcom_eq23_stray_sigma`.

## Source correspondence

- `th:fedcom_nonconvex_formal`, `eq:fedcom_round_bound`, `eq:fedcom_round_bound_1`
  (`main.tex` L2514–2586): `erratum_fedcom_noninteger_tau_and_step_instability`,
  `erratum_fedcom_eq23_stray_sigma`.

## Formalization notes

Both theorems exhibit explicit counterexamples to the unrepaired `τ_n` integrality, `η_0`
step-size stability, and Eq. (23) variance-branch formulas in `arXiv:2301.04430v1`; see
`README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-- Counterexample demonstrating two issues in the literal schedule of `th:fedcom_nonconvex_formal`
(`main.tex` L2514–2534): (1) for all initial rounds `n < 287`, the prescribed local step count
`(n + 1) / (2 c_η)` lies in `(0, 1)` and is not an integer; (2) keeping the literal learning rate
`η₀ = c_η / (L · 1) = 144` violates the `th:fedcom_nonconvex_2` step-size condition for every
integer `τ ≥ 1` and every `q ∈ CompVecSet 2 4`, and causes a single FedCOM-V round (`τ = 1`,
`q = 0`) to increase expected loss from `f(w₀) = 2` to `≥ 1058`. -/
theorem erratum_fedcom_noninteger_tau_and_step_instability :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ : EuclideanSpace ℝ (Fin 2))
      (sg : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      SmoothLowerBoundedAssump 1 0 f grad_f ∧
      0 < f w₀ ∧
      UnbiasedBoundedVarSGOracle Optimization.fairCoinMeasure grad_f 1 sg ∧
      AdaptiveCompressorFamily (qsgdMeasure 2) 4 (adaptiveQsgdQuantizer 2) ∧
      let Δ_f := fedcomDeltaF 1 (f w₀) 0
      let c_η := fedcomCEta 1 Δ_f 2 1 4
      c_η = 144 ∧
      (∀ n : ℕ, n < 287 →
        (((n + 1 : ℕ) : ℝ) / (2 * c_η) ∈ Set.Ioo (0 : ℝ) 1 ∧
          ((n + 1 : ℕ) : ℝ) / (2 * c_η) ∉ Set.range ((↑) : ℕ → ℝ))) ∧
      (let η₀ := c_η / (1 * ((0 + 1 : ℕ) : ℝ))
       ∀ (τ : ℕ), 1 ≤ τ → ∀ q ∈ CompVecSet 2 4,
         let γ₀ := fedcomGammaSched 4 (fun _ ↦ q) 0
         1 < 2 * (τ : ℝ) ^ 2 * 1 ^ 2 * η₀ ^ 2 +
           2 * ((4 : ℝ) / (2 : ℝ) + 1) * η₀ * γ₀ * 1 * (τ : ℝ)) ∧
      (let η₀ := c_η / (1 * ((0 + 1 : ℕ) : ℝ))
       let γ₀ := fedcomGammaSched 4 (fun _ : ℕ ↦ (0 : Fin 2 → ℝ)) 0
       let P := fedcomRoundMeasure Optimization.fairCoinMeasure (qsgdMeasure 2) 2 1
       f w₀ = 2 ∧
       1058 ≤ ∫ ω, f (fedcomNextModel sg (adaptiveQsgdQuantizer 2) η₀ γ₀ 0 w₀ ω) ∂P) := by
  let f (w : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖w‖ ^ 2 / 2
  let grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hw₀_norm : ‖w₀‖ = 2 := by simp [w₀]
  have hw₀_eq : f w₀ = 2 := by dsimp only [f]; rw [hw₀_norm]; norm_num
  have hs : SmoothLowerBoundedAssump 1 0 f grad_f :=
    ⟨one_pos, TauCeti.hasLipschitzGrad_half_norm_sq, fun w ↦ by dsimp only [f]; positivity⟩
  let sg (z : Bool) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    w + (Optimization.rademacherCompressor z e₀ - e₀)
  have hC := Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hsg_meas : StronglyMeasurable (Function.uncurry sg) := by
    have hm1 : StronglyMeasurable (fun p : Bool × EuclideanSpace ℝ (Fin 2) ↦ p.2) :=
      stronglyMeasurable_id.comp_measurable measurable_snd
    have hm2 : StronglyMeasurable
        (fun p : Bool × EuclideanSpace ℝ (Fin 2) ↦
          Optimization.rademacherCompressor p.1 e₀ - e₀) :=
      ((Optimization.stronglyMeasurable_uncurry_rademacherCompressor.comp_measurable
        (measurable_fst.prodMk measurable_const)).sub stronglyMeasurable_const)
    exact hm1.add hm2
  have hsg : UnbiasedBoundedVarSGOracle Optimization.fairCoinMeasure grad_f 1 sg :=
    ⟨zero_le_one, hsg_meas,
      fun w ↦ (memLp_const w).add (hC.memLp_sub e₀),
      fun w ↦ by
        dsimp only [sg, grad_f]
        rw [integral_add (integrable_const w) (hC.integrable_sub e₀),
          integral_const, probReal_univ, one_smul, hC.integral_sub_eq_zero e₀, add_zero]; rfl,
      fun w ↦ by
        have hsub : ∀ z, sg z w - grad_f w = Optimization.rademacherCompressor z e₀ - e₀ :=
          fun z ↦ by simp [sg, grad_f]
        simp_rw [hsub]
        rw [Optimization.integral_norm_rademacherCompressor_sub_sq e₀, he₀_norm, one_pow]⟩
  have hquant := adaptiveCompressorFamily_adaptiveQsgdQuantizer 2 4
  refine ⟨f, grad_f, w₀, sg, hs, by linarith, hsg, hquant, ?_⟩
  dsimp only
  have hΔ : fedcomDeltaF 1 (f w₀) 0 = 2 := by
    rw [hw₀_eq, fedcomDeltaF_def]
    rw [show (2 : ℝ) * (2 - 0) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hc_η : fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4 = 144 := by
    rw [hΔ, fedcomCEta_def]
    rw [div_one, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnonint : ∀ n : ℕ, n < 287 →
      (((n + 1 : ℕ) : ℝ) / (2 * fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4) ∈
          Set.Ioo (0 : ℝ) 1 ∧
        ((n + 1 : ℕ) : ℝ) / (2 * fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4) ∉
          Set.range ((↑) : ℕ → ℝ)) := fun n hn ↦ by
    rw [hc_η]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (2 * 144) := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) / (2 * 144) < 1 := by
      rw [div_lt_one (by norm_num)]
      have : (n + 1 : ℕ) < 288 := by omega
      exact_mod_cast this
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro ⟨k, hk⟩
    rw [← hk] at h1 h2
    have hk0 : 0 < k := Nat.cast_pos.mp h1
    have hk1 : k = 0 := Nat.cast_lt_one.mp h2
    omega
  have hη₀ : fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4 / (1 * ((0 + 1 : ℕ) : ℝ)) = 144 := by
    rw [hc_η]; norm_num
  have hstep_bad : ∀ (τ : ℕ), 1 ≤ τ → ∀ q ∈ CompVecSet 2 4,
      1 < 2 * (τ : ℝ) ^ 2 * 1 ^ 2 *
          (fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4 / (1 * ((0 + 1 : ℕ) : ℝ))) ^ 2 +
        2 * ((4 : ℝ) / (2 : ℝ) + 1) *
          (fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4 / (1 * ((0 + 1 : ℕ) : ℝ))) *
          fedcomGammaSched 4 (fun _ ↦ q) 0 * 1 * (τ : ℝ) := fun τ hτ q hq ↦ by
    rw [hη₀]
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
    have hq_pos : 0 < Real.sqrt (avgNormVariance q + 1) :=
      Real.sqrt_pos.mpr (by linarith [(avgNormVariance_mem_compInterval (by decide : 0 < 2) hq).1])
    have hγ_nn : 0 ≤ fedcomGammaSched 4 (fun _ ↦ q) 0 := by
      rw [fedcomGammaSched_def, fedcomCGamma_def]
      exact div_nonneg (by norm_num) hq_pos.le
    nlinarith [hτ1, hγ_nn]
  have hblowup :
      1058 ≤ ∫ ω, f (fedcomNextModel sg (adaptiveQsgdQuantizer 2)
          (fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4 / (1 * ((0 + 1 : ℕ) : ℝ)))
          (fedcomGammaSched 4 (fun _ : ℕ ↦ (0 : Fin 2 → ℝ)) 0) 0 w₀ ω)
        ∂(fedcomRoundMeasure Optimization.fairCoinMeasure (qsgdMeasure 2) 2 1) := by
    set P := fedcomRoundMeasure Optimization.fairCoinMeasure (qsgdMeasure 2) 2 1
    set η₀ := fedcomCEta 1 (fedcomDeltaF 1 (f w₀) 0) 2 1 4 / (1 * ((0 + 1 : ℕ) : ℝ))
    set γ₀ := fedcomGammaSched 4 (fun _ : ℕ ↦ (0 : Fin 2 → ℝ)) 0
    have hγ₀ : γ₀ = 1 / 6 := by
      dsimp only [γ₀]
      rw [fedcomGammaSched_def, fedcomCGamma_def, avgNormVariance_apply]
      norm_num
    have hηγ : η₀ * γ₀ = 24 := by rw [hη₀, hγ₀]; norm_num
    let u : EuclideanSpace ℝ (Fin 2) := (-23 : ℝ) • w₀
    let ξ (ω : (Fin 2 → Fin 1 → Bool) × (Fin 2 → Fin 2 → ℝ)) : EuclideanSpace ℝ (Fin 2) :=
      (-12 : ℝ) • ∑ j : Fin 2, (Optimization.rademacherCompressor (ω.1 j 0) e₀ - e₀)
    have hW_eq (ω : (Fin 2 → Fin 1 → Bool) × (Fin 2 → Fin 2 → ℝ)) :
        fedcomNextModel sg (adaptiveQsgdQuantizer 2) η₀ γ₀ 0 w₀ ω = u + ξ ω := by
      have hsrv : fedcomServerComp sg (adaptiveQsgdQuantizer 2) η₀ 0 w₀ ω =
          w₀ + (1 / 2 : ℝ) • ∑ j : Fin 2,
            (Optimization.rademacherCompressor (ω.1 j 0) e₀ - e₀) := by
        rw [fedcomServerComp_def]
        simp_rw [fedcomClientComp_def, fedcomClientPreComp_def, fedcomStochStepGrad_def,
          Pi.zero_apply, adaptiveQsgdQuantizer_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          Fin.sum_univ_one, Fin.castSucc_zero, fedcomLocalModel_zero]
        ext i
        simp only [sg, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [fedcomNextModel_apply, hsrv, hηγ]
      ext i
      simp only [u, ξ, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    have hmp (j : Fin 2) :
        MeasurePreserving (fun ω : (Fin 2 → Fin 1 → Bool) × (Fin 2 → Fin 2 → ℝ) ↦ ω.1 j 0)
          P Optimization.fairCoinMeasure :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ Optimization.fairCoinMeasure) (0 : Fin 1)).comp
        ((measurePreserving_eval
          (fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ Optimization.fairCoinMeasure) j).comp
          (measurePreserving_fst_prod _ _))
    have herr_lp (j : Fin 2) :
        MemLp (fun ω : (Fin 2 → Fin 1 → Bool) × (Fin 2 → Fin 2 → ℝ) ↦
          Optimization.rademacherCompressor (ω.1 j 0) e₀ - e₀) 2 P :=
      (hC.memLp_sub e₀).comp_measurePreserving (hmp j)
    have hξ_lp : MemLp ξ 2 P := (memLp_finsetSum _ fun j _ ↦ herr_lp j).const_smul (-12 : ℝ)
    have hξ_int : Integrable ξ P := hξ_lp.integrable one_le_two
    have hξ_zero : ∫ ω, ξ ω ∂P = 0 := by
      dsimp only [ξ]
      rw [integral_smul, integral_finsetSum _ fun j _ ↦ (herr_lp j).integrable one_le_two]
      have hterm (j : Fin 2) :
          ∫ ω : (Fin 2 → Fin 1 → Bool) × (Fin 2 → Fin 2 → ℝ),
            (Optimization.rademacherCompressor (ω.1 j 0) e₀ - e₀) ∂P = 0 :=
        (integral_comp_measurePreserving (hmp j)
          (hC.memLp_sub e₀).aestronglyMeasurable).trans (hC.integral_sub_eq_zero e₀)
      simp [hterm]
    have hf_int : Integrable
        (fun ω ↦ f (fedcomNextModel sg (adaptiveQsgdQuantizer 2) η₀ γ₀ 0 w₀ ω)) P :=
      hs.integrable_comp (stronglyMeasurable_and_memLp_fedcomNextModel (τ := 1) hs hsg hquant η₀ γ₀
        (zero_mem_compVecSet (by norm_num)) w₀).2
    have hlin_int : Integrable (fun ω ↦ (1058 : ℝ) + ⟪u, ξ ω⟫) P :=
      (integrable_const (1058 : ℝ)).add ((innerSL ℝ u).integrable_comp hξ_int)
    have hfu_eq : ‖u‖ ^ 2 / 2 = 1058 := by
      have hu_n : ‖u‖ = 46 := by
        dsimp only [u]
        rw [norm_smul, hw₀_norm, Real.norm_eq_abs]; norm_num
      rw [hu_n]; norm_num
    have hpt (ω : (Fin 2 → Fin 1 → Bool) × (Fin 2 → Fin 2 → ℝ)) :
        (1058 : ℝ) + ⟪u, ξ ω⟫ ≤ f (fedcomNextModel sg (adaptiveQsgdQuantizer 2) η₀ γ₀ 0 w₀ ω) := by
      rw [hW_eq ω]
      dsimp only [f]
      rw [norm_add_sq_real]
      nlinarith [sq_nonneg ‖ξ ω‖, hfu_eq]
    have hmono := integral_mono hlin_int hf_int hpt
    have hlin_eval : ∫ ω, ((1058 : ℝ) + ⟪u, ξ ω⟫) ∂P = 1058 := by
      rw [integral_add (f := fun _ ↦ (1058 : ℝ)) (g := fun ω ↦ ⟪u, ξ ω⟫)
          (integrable_const _) ((innerSL ℝ u).integrable_comp hξ_int),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_inner_const_left u hξ_int, hξ_zero, inner_zero_right, add_zero]
    linarith only [hmono, hlin_eval]
  exact ⟨hc_η, hnonint, hstep_bad, hw₀_eq, hblowup⟩

/-- Counterexample showing that the literal round condition Eq. (23) (`main.tex` L2525, with the
stray factor `σ` in its second branch) fails to imply Eq. (25) (`eq:fedcom_round_bound_1`,
`main.tex` L2577) and the repaired `hround` condition of `fedcom_nonconvex_formal_bound` when
`0 < σ < 1` (refuting `main.tex` L2585). -/
theorem erratum_fedcom_eq23_stray_sigma :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ : EuclideanSpace ℝ (Fin 2))
      (sg : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (quant : Unit → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q_seq : ℕ → Fin 1 → ℝ) (ε : ℝ) (r : ℕ),
      SmoothLowerBoundedAssump 1 0 f grad_f ∧
      0 < f w₀ ∧
      UnbiasedBoundedVarSGOracle Optimization.fairCoinMeasure grad_f (1 / 100) sg ∧
      AdaptiveCompressorFamily (Measure.dirac ()) 0 quant ∧
      (∀ n, q_seq n ∈ CompVecSet 1 0) ∧
      0 < ε ∧ 1 ≤ r ∧
      let Δ_f := fedcomDeltaF 1 (f w₀) 0
      let avgQ := (∑ n : Fin r, Real.sqrt (avgNormVariance (q_seq n.1) + 1)) / (r : ℝ)
      max (((0 : ℝ) / (1 : ℝ) + 1) ^ 2 *
            (4 * 1 ^ 2 * Δ_f ^ 2 * (1 : ℝ) * Real.sqrt ((0 : ℝ) + 1) / ε))
          (((0 : ℝ) / (1 : ℝ) + 1) * (12 * 1 ^ 2 * Δ_f ^ 2 * (1 / 100 : ℝ) / ε) * avgQ) ≤
        (r : ℝ) / (1 + Real.log (r : ℝ)) ∧
      ε / 2 < 6 * 1 ^ 2 * Δ_f ^ 2 * ((0 : ℝ) / (1 : ℝ) + 1) *
        ((1 + Real.log (r : ℝ)) / (r : ℝ)) * avgQ ∧
      (r : ℝ) / (1 + Real.log (r : ℝ)) <
        max (((0 : ℝ) / (1 : ℝ) + 1) ^ 2 *
              (4 * 1 ^ 2 * Δ_f ^ 2 * (1 : ℝ) * Real.sqrt ((0 : ℝ) + 1) / ε))
            (((0 : ℝ) / (1 : ℝ) + 1) * (12 * 1 ^ 2 * Δ_f ^ 2 / ε) * avgQ) := by
  let f (w : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖w‖ ^ 2 / 2
  let grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hw₀_eq : f w₀ = 1 / 2 := by
    have hw_n : ‖w₀‖ = 1 := by simp [w₀]
    dsimp only [f]; rw [hw_n]; norm_num
  have hs : SmoothLowerBoundedAssump 1 0 f grad_f :=
    ⟨one_pos, TauCeti.hasLipschitzGrad_half_norm_sq, fun w ↦ by dsimp only [f]; positivity⟩
  let sg (z : Bool) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    w + (1 / 100 : ℝ) • (Optimization.rademacherCompressor z e₀ - e₀)
  have hC := Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hsg_meas : StronglyMeasurable (Function.uncurry sg) := by
    have hm1 : StronglyMeasurable (fun p : Bool × EuclideanSpace ℝ (Fin 2) ↦ p.2) :=
      stronglyMeasurable_id.comp_measurable measurable_snd
    have hm2_base : StronglyMeasurable
        (fun p : Bool × EuclideanSpace ℝ (Fin 2) ↦
          Optimization.rademacherCompressor p.1 e₀ - e₀) :=
      (Optimization.stronglyMeasurable_uncurry_rademacherCompressor.comp_measurable
        (measurable_fst.prodMk measurable_const)).sub stronglyMeasurable_const
    exact hm1.add (hm2_base.const_smul (1 / 100 : ℝ))
  have hsg : UnbiasedBoundedVarSGOracle Optimization.fairCoinMeasure grad_f (1 / 100) sg :=
    ⟨by norm_num, hsg_meas,
      fun w ↦ (memLp_const w).add ((hC.memLp_sub e₀).const_smul (1 / 100 : ℝ)),
      fun w ↦ by
        have hint_sub : Integrable
            (fun z ↦ (1 / 100 : ℝ) • (Optimization.rademacherCompressor z e₀ - e₀))
            Optimization.fairCoinMeasure :=
          (hC.integrable_sub e₀).smul (1 / 100 : ℝ)
        dsimp only [sg, grad_f, id_eq]
        rw [integral_add (f := fun _ ↦ w)
            (g := fun z ↦ (1 / 100 : ℝ) • (Optimization.rademacherCompressor z e₀ - e₀))
            (integrable_const w) hint_sub,
          integral_const, probReal_univ, one_smul,
          integral_smul (1 / 100 : ℝ) (fun z ↦ Optimization.rademacherCompressor z e₀ - e₀),
          hC.integral_sub_eq_zero e₀, smul_zero, add_zero],
      fun w ↦ by
        have hsub : ∀ z, ‖sg z w - grad_f w‖ ^ 2 =
            (1 / 100 : ℝ) ^ 2 * ‖Optimization.rademacherCompressor z e₀ - e₀‖ ^ 2 := fun z ↦ by
          dsimp only [sg, grad_f, id_eq]
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [hsub]
        rw [integral_const_mul, Optimization.integral_norm_rademacherCompressor_sub_sq e₀,
          he₀_norm, one_pow, mul_one]⟩
  let quant : Unit → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ x ↦ x
  have hquant : AdaptiveCompressorFamily (Measure.dirac ()) 0 quant :=
    ⟨fun q _ ↦ by
      rw [show (Function.uncurry fun ξ x ↦ quant ξ q x) = Prod.snd from rfl]
      exact continuous_snd.stronglyMeasurable,
     fun q hq ↦ by
      obtain rfl : q = 0 := le_antisymm hq.2 hq.1
      exact Optimization.isUnbiasedCompressor_id (H := EuclideanSpace ℝ (Fin 2)) (Measure.dirac ())⟩
  let q_seq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hq : ∀ n, q_seq n ∈ CompVecSet 1 0 := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  refine ⟨f, grad_f, w₀, sg, quant, q_seq, 1, 32, hs, by linarith, hsg, hquant, hq,
    one_pos, by decide, ?_⟩
  dsimp only
  have hΔ : fedcomDeltaF 1 (f w₀) 0 = 1 := by
    rw [hw₀_eq, fedcomDeltaF_def]; norm_num
  have havgQ :
      (∑ n : Fin 32, Real.sqrt (avgNormVariance (q_seq n.1) + 1)) / ((32 : ℕ) : ℝ) = 1 := by
    simp [q_seq, avgNormVariance_apply]
  have hexp5 : Real.exp 5 < (32 : ℝ) ^ 3 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
      _ < (32 : ℝ) ^ 3 := by norm_num
  have hlog_lo : (5 / 3 : ℝ) < Real.log 32 := by
    have h := Real.log_lt_log (Real.exp_pos 5) hexp5
    rw [Real.log_exp, Real.log_pow] at h
    norm_num at h; linarith
  have hexp7 : (32 : ℝ) < Real.exp 7 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (32 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
      _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
  have hlog_hi : Real.log 32 < 7 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 32) hexp7
    rwa [Real.log_exp] at h
  have h1log_pos : 0 < 1 + Real.log 32 := by linarith
  rw [hΔ, havgQ]
  norm_num
  refine ⟨(le_div_iff₀ h1log_pos).mpr (by linarith), by linarith,
    (div_lt_iff₀ h1log_pos).mpr (by linarith)⟩

end Papers.arxiv_2301_04430
