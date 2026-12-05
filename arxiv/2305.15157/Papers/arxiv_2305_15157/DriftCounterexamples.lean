/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Yingqi Liu, Yan Sun, Zihao Lin,
   Li Shen, Xueqian Wang, Dacheng Tao, "Towards More Suitable Personalization in Federated
   Learning via Decentralized Partial Model Training", arXiv:2305.15157 (v1),
   https://arxiv.org/abs/2305.15157v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15157.LocalUDrift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples Refuting Literal Drift and Consensus-Shift Claims

Provides 0-`sorry`, standard-Lean-axioms-only counterexamples disproving the literal compiled
statements in `content/09_appendix.tex`:

* `not_literal_lemma3_u_drift_alt`: fails without a stepsize cap on
  `η_u`.
* `not_literal_lemma4_u_drift_salt`: fails even with
  `6 K_u L_u η_u ≤ 1` and `IsPerSampleUSmooth` due to the missing `K_u` factor in `K_u^2 L_u^2 ρ^2`.
* `not_literal_lemma5_consensus_shift_alt`,
  `not_literal_lemma5_consensus_shift_alt_of_consensus_init`: fails at
  `t = 0` under non-consensus initialization even with `6 K_u L_u η_u ≤ 1`, and fails at `t = 1`
  even with consensus initialization.
* `not_literal_lemma6_consensus_shift_salt`,
  `not_literal_lemma6_consensus_shift_salt_of_consensus_init`: fails at
  `t = 0` under non-consensus initialization even with `6 K_u L_u η_u ≤ 1` and
  `IsPerSampleUSmooth`, and fails at `t = 1` even with consensus initialization and
  `IsPerSampleUSmooth`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset PaperLib
open scoped BigOperators Topology

namespace Papers.arxiv_2305_15157

section CounterexampleHelpers

private def unitP : Measure Unit := Measure.dirac ()

private def unitXi (m : ℕ) : ∀ _idx : ℕ × Bool × ℕ × Fin m, Unit → Unit :=
  fun _ _ ↦ ()

private lemma isProbabilityMeasure_unitP : IsProbabilityMeasure unitP := by
  dsimp only [unitP]
  infer_instance

private lemma measurable_unitXi (m : ℕ) (idx : ℕ × Bool × ℕ × Fin m) :
    Measurable (unitXi m idx) :=
  measurable_const

private lemma map_unitXi (m : ℕ) (idx : ℕ × Bool × ℕ × Fin m) :
    unitP.map (unitXi m idx) = unitP := by
  have : IsProbabilityMeasure unitP := isProbabilityMeasure_unitP
  change unitP.map (fun _ : Unit ↦ ()) = unitP
  rw [Measure.map_const, measure_univ, one_smul]
  rfl

private lemma iIndepFun_unitXi (m : ℕ) : iIndepFun (unitXi m) unitP := by
  have : IsProbabilityMeasure unitP := isProbabilityMeasure_unitP
  rw [iIndepFun_iff]
  intro s f _
  have hunit : ∀ i : ℕ × Bool × ℕ × Fin m, f i = ∅ ∨ f i = Set.univ := by
    intro i
    rcases Set.eq_empty_or_nonempty (f i) with h | ⟨u, hu⟩
    · exact Or.inl h
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      simpa [Subsingleton.elim x u] using hu
  by_cases hempty : ∃ i ∈ s, f i = ∅
  · rcases hempty with ⟨i0, hi0, hfi0⟩
    have hinter : (⋂ i ∈ s, f i) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i0, hi0, by simp [hfi0]⟩
    rw [hinter, measure_empty, Finset.prod_eq_zero hi0 (by simp [hfi0])]
  · push Not at hempty
    have hall : ∀ i ∈ s, f i = Set.univ := fun i hi ↦ (hunit i).resolve_left (hempty i hi).ne_empty
    have hinter : (⋂ i ∈ s, f i) = Set.univ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro i hi
      rw [hall i hi]
      trivial
    rw [hinter, measure_univ]
    symm
    exact Finset.prod_eq_one fun i hi ↦ by rw [hall i hi, measure_univ]

private lemma integral_unitP (f : Unit → ℝ) : ∫ ω, f ω ∂unitP = f () := by
  rw [unitP, integral_dirac]

private lemma hasLipschitzGrad_real {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    TauCeti.HasLipschitzGrad L f g := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ by simpa [Real.norm_eq_abs] using hg x y⟩
  refine (hf x).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp [smul_eq_mul]

private lemma isBoundedStocGradVar_unit {m : ℕ} {σu σv : ℝ} (hσu : 0 ≤ σu) (hσv : 0 ≤ σv)
    (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ) :
    IsBoundedStocGradVar σu σv gradU gradV
      (fun i u v (_ : Unit) ↦ gradU i u v) (fun i u v (_ : Unit) ↦ gradV i u v)
      (fun _ ↦ unitP) := by
  have : IsProbabilityMeasure unitP := isProbabilityMeasure_unitP
  rw [isBoundedStocGradVar_iff]
  refine ⟨hσu, hσv, fun _ _ _ ↦ memLp_const _, fun _ _ _ ↦ memLp_const _, ?_, ?_, ?_, ?_⟩
  · intro i u v
    rw [integral_unitP]
  · intro i u v
    rw [integral_unitP]
  · intro i u v
    rw [integral_unitP]
    simp [sq_nonneg σu]
  · intro i u v
    rw [integral_unitP]
    simp [sq_nonneg σv]

private lemma stronglyMeasurable_constUnit {m : ℕ} {Lu Lv Luv Lvu : ℝ}
    {F : (i : Fin m) → ℝ → ℝ → ℝ}
    {gradU : (i : Fin m) → ℝ → ℝ → ℝ} {gradV : (i : Fin m) → ℝ → ℝ → ℝ}
    (hSmooth : IsPartialSmooth Lu Lv Luv Lvu F gradU gradV) :
    (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ gradU i p.1.1 p.1.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ gradV i p.1.1 p.1.2)) :=
  ⟨fun i ↦ ((hSmooth.continuous_gradU i).comp continuous_fst).stronglyMeasurable,
    fun i ↦ ((hSmooth.continuous_gradV i).comp continuous_fst).stronglyMeasurable⟩

end CounterexampleHelpers

section QuadraticModels

private def quadF (_ : Fin 2) (u v : ℝ) : ℝ := u ^ 2 / 2 + v ^ 2 / 2
private def quadGradU (_ : Fin 2) (u _ : ℝ) : ℝ := u
private def quadGradV (_ : Fin 2) (_ v : ℝ) : ℝ := v

private lemma isPartialSmooth_quadF :
    IsPartialSmooth 1 1 0 0 quadF quadGradU quadGradV := by
  rw [isPartialSmooth_iff]
  refine ⟨zero_le_one, zero_le_one, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro _ v
    refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) (fun x y ↦ by simp [quadGradU])
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + v ^ 2 / 2) x x := by
      have h0 := ((hasDerivAt_pow 2 x).div_const 2).add_const (v ^ 2 / 2)
      exact h0.congr_deriv (by norm_num)
    simpa [quadGradU, quadF] using hd
  · intro _ u
    refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) (fun x y ↦ by simp [quadGradV])
    have hd : HasDerivAt (fun t : ℝ ↦ u ^ 2 / 2 + t ^ 2 / 2) x x := by
      have h0 := (hasDerivAt_const x (u ^ 2 / 2)).add ((hasDerivAt_pow 2 x).div_const 2)
      exact h0.congr_deriv (by norm_num)
    exact hd
  · intro _ u v₁ v₂
    simp [quadGradU]
  · intro _ u₁ u₂ v
    simp [quadGradV]

private lemma isPartialGradDiversity_quad {δ : ℝ} (hδ : 0 ≤ δ) :
    IsPartialGradDiversity δ quadGradU := by
  rw [isPartialGradDiversity_iff]
  refine ⟨hδ, fun u v ↦ ?_⟩
  have havg : ∀ x : ℝ, avgGradU quadGradU x v = x := fun x ↦ by
    simp [avgGradU_apply, quadGradU]
  simp_rw [havg]
  simp [quadGradU, sq_nonneg δ]

private lemma isPerSampleUSmooth_quad :
    IsPerSampleUSmooth 1 (fun i u v (_ : Unit) ↦ quadGradU i u v) := by
  rw [isPerSampleUSmooth_iff]
  exact ⟨zero_le_one, fun _ u₁ u₂ _ _ ↦ by simp [quadGradU]⟩

private lemma dfedV_quad_zero {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ}
    {W : Matrix (Fin 2) (Fin 2) ℝ} (u0 : Fin 2 → ℝ) (t : ℕ) (ht : t = 0) :
    ∀ i ω, dfedV useSAM ρ ηu ηv Ku Kv W (Ωs := fun _ ↦ Unit)
      (fun i u v (_ : Unit) ↦ quadGradU i u v) (fun i u v (_ : Unit) ↦ quadGradV i u v)
      u0 (fun _ ↦ 0) (unitXi 2) (t + 1) i ω = 0 := by
  subst ht
  intro i ω
  rw [dfedV_succ]
  have hiter : ∀ k, dfedVLocal useSAM ρ ηu ηv Ku Kv W (Ωs := fun _ ↦ Unit)
      (fun i u v (_ : Unit) ↦ quadGradU i u v) (fun i u v (_ : Unit) ↦ quadGradV i u v)
      u0 (fun _ ↦ 0) (unitXi 2) 0 k i ω = 0 := fun k ↦ by
    induction k with
    | zero => rw [dfedVLocal_zero, dfedV_zero]
    | succ k ih => rw [dfedVLocal_succ, ih]; simp [quadGradV]
  exact hiter Kv

end QuadraticModels

section SaltDriftModel

private def saltF (_ : Fin 2) (u v : ℝ) : ℝ := -(1 / 1000 : ℝ) * u - u * |u| / 2 + v ^ 2 / 2
private def saltGradU (_ : Fin 2) (u _ : ℝ) : ℝ := -(1 / 1000 : ℝ) - |u|
private def saltGradV (_ : Fin 2) (_ v : ℝ) : ℝ := v

private lemma hasDerivAt_mul_abs (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun x : ℝ ↦ x * |x|) =ᶠ[𝓝 u] fun x : ℝ ↦ -(x ^ 2) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun x (hx : x < 0) ↦ by
        dsimp only
        rw [abs_of_neg hx]
        ring
    have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * u)) u := by
      have hneg := (hasDerivAt_pow 2 u).neg
      exact (hneg.congr_deriv (by norm_num)).congr_of_eventuallyEq (EventuallyEq.rfl)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hu]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|)) =ᶠ[𝓝[≠] (0 : ℝ)] abs := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≠ 0) ↦ ?_
      simp [smul_eq_mul, ht]
    have hcont : Tendsto (abs : ℝ → ℝ) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * |0|)) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hcont.congr' hsl.symm
  · have hev : (fun x : ℝ ↦ x * |x|) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x (hx : 0 < x) ↦ by
        dsimp only
        rw [abs_of_pos hx]
        ring
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hu]

private lemma isPartialSmooth_saltF :
    IsPartialSmooth 1 1 0 0 saltF saltGradU saltGradV := by
  rw [isPartialSmooth_iff]
  refine ⟨zero_le_one, zero_le_one, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro _ v
    refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) fun x y ↦ ?_
    · have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 1000 : ℝ) * t) (-(1 / 1000 : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(1 / 1000 : ℝ))
      have h2 : HasDerivAt (fun t : ℝ ↦ t * |t| / 2) |x| x := by
        have hmul := (hasDerivAt_mul_abs x).div_const 2
        refine hmul.congr_deriv ?_
        ring
      have h3 := (h1.sub h2).add_const (v ^ 2 / 2)
      simpa [saltF, saltGradU] using h3
    · have hab := abs_abs_sub_abs_le_abs_sub x y
      simp only [saltGradU]
      rw [show -(1 / 1000 : ℝ) - |x| - (-(1 / 1000 : ℝ) - |y|) = |y| - |x| by ring, abs_sub_comm]
      simpa using hab
  · intro _ u
    refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) (fun x y ↦ by simp [saltGradV])
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 / 1000 : ℝ) * u - u * |u| / 2 + t ^ 2 / 2) x x := by
      have h0 := (hasDerivAt_const x (-(1 / 1000 : ℝ) * u - u * |u| / 2)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      exact h0.congr_deriv (by norm_num)
    exact hd
  · intro _ u v₁ v₂
    simp [saltGradU]
  · intro _ u₁ u₂ v
    simp [saltGradV]

private lemma isPartialGradDiversity_salt {δ : ℝ} (hδ : 0 ≤ δ) :
    IsPartialGradDiversity δ saltGradU := by
  rw [isPartialGradDiversity_iff]
  refine ⟨hδ, fun u v ↦ ?_⟩
  have havg : ∀ x : ℝ, avgGradU saltGradU x v = -(1 / 1000 : ℝ) - |x| := fun x ↦ by
    simp [avgGradU_apply, saltGradU]
    ring
  simp_rw [havg]
  simp [saltGradU, sq_nonneg δ]

private lemma isPerSampleUSmooth_salt :
    IsPerSampleUSmooth 1 (fun i u v (_ : Unit) ↦ saltGradU i u v) := by
  rw [isPerSampleUSmooth_iff]
  refine ⟨zero_le_one, fun _ u₁ u₂ _ _ ↦ ?_⟩
  simp only [saltGradU, Real.norm_eq_abs]
  rw [show -(1 / 1000 : ℝ) - |u₁| - (-(1 / 1000 : ℝ) - |u₂|) = |u₂| - |u₁| by ring, abs_sub_comm]
  simpa using abs_abs_sub_abs_le_abs_sub u₁ u₂

private lemma dfedV_salt_one (i : Fin 2) (ω : Unit) :
    dfedV true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip (Ωs := fun _ ↦ Unit)
      (fun i u v (_ : Unit) ↦ saltGradU i u v) (fun i u v (_ : Unit) ↦ saltGradV i u v)
      (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 1 i ω = 0 := by
  rw [dfedV_succ, dfedVLocal_succ, dfedVLocal_zero, dfedV_zero]
  simp [saltGradV]

private lemma dfedULocal_salt_bounds (s : ℕ) (hs : s ≤ 100) (i : Fin 2) :
    (2 / 15 : ℝ) * s ≤
        dfedULocal true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip (Ωs := fun _ ↦ Unit)
          (fun i u v (_ : Unit) ↦ saltGradU i u v) (fun i u v (_ : Unit) ↦ saltGradV i u v)
          (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 0 s i () ∧
      dfedULocal true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip (Ωs := fun _ ↦ Unit)
          (fun i u v (_ : Unit) ↦ saltGradU i u v) (fun i u v (_ : Unit) ↦ saltGradV i u v)
          (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 0 s i () ≤
        (s : ℝ) / 5 := by
  induction s with
  | zero =>
    rw [dfedULocal_zero, dfedU_zero]
    norm_num
  | succ s ih =>
    have hs1 : s ≤ 100 := Nat.le_of_succ_le hs
    obtain ⟨hlo, hhi⟩ := ih hs1
    set u : ℝ := dfedULocal true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ saltGradU i u v)
      (fun i u v (_ : Unit) ↦ saltGradV i u v) (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 0 s i ()
    have hs99 : (s : ℝ) ≤ 99 := by
      have : s ≤ 99 := Nat.le_pred_of_lt hs
      exact_mod_cast this
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hu_nn : 0 ≤ u := by linarith
    have hu_lt : u < 100 := by linarith
    have hg_neg : saltGradU i u 0 < 0 := by
      simp only [saltGradU, abs_of_nonneg hu_nn]
      linarith
    have hpert : samPerturb (100 : ℝ) (saltGradU i u 0) = (-100 : ℝ) := by
      rw [samPerturb_def, Real.norm_eq_abs, abs_of_neg hg_neg, smul_eq_mul]
      have hne : saltGradU i u 0 ≠ 0 := hg_neg.ne
      field_simp [hne]
    have hstep_eq : dfedULocal true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip
        (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ saltGradU i u v)
        (fun i u v (_ : Unit) ↦ saltGradV i u v) (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 0 (s + 1) i
        () = (599 / 600 : ℝ) * u + 100001 / 600000 := by
      rw [dfedULocal_succ, uLocalStep_true, dfedV_salt_one]
      change u - (1 / 600 : ℝ) * saltGradU i (u + samPerturb (100 : ℝ) (saltGradU i u 0)) 0 = _
      rw [hpert]
      simp only [saltGradU, abs_of_neg (by linarith : u + (-100 : ℝ) < 0)]
      ring
    rw [hstep_eq]
    push_cast
    constructor <;> linarith

end SaltDriftModel

section HingeConsensusModel

private def hingeF (i : Fin 2) (u v : ℝ) : ℝ :=
  500 * (max 0 (u - 10)) ^ 2 + (if i = 0 then u else -u) + v ^ 2 / 2

private def hingeGradU (i : Fin 2) (u _ : ℝ) : ℝ :=
  1000 * max 0 (u - 10) + (if i = 0 then 1 else -1)

private def hingeGradV (_ : Fin 2) (_ v : ℝ) : ℝ := v

private lemma hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun x (hx : x < 0) ↦ by
        dsimp only
        simp [max_eq_left hx.le]
    refine ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    simp [max_eq_left hu.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero, max_self, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (max 0 (0 + t) ^ 2 - (0 : ℝ) ^ 2)‖ ≤ |t| := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≠ 0) ↦ ?_
      simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        smul_eq_mul, Real.norm_eq_abs]
      rcases le_total t 0 with ht_le | ht_ge
      · simp [max_eq_left ht_le]
      · rw [max_eq_right ht_ge, abs_mul, abs_inv, abs_pow, pow_two, ← mul_assoc,
          inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    have hzero : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x (hx : 0 < x) ↦ by
        dsimp only
        simp [max_eq_right hx.le]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [max_eq_right hu.le]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_left ha, max_eq_left hb]

private lemma isPartialSmooth_hingeF :
    IsPartialSmooth 1000 1 0 0 hingeF hingeGradU hingeGradV := by
  rw [isPartialSmooth_iff]
  refine ⟨by norm_num, zero_le_one, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i v
    refine hasLipschitzGrad_real (by norm_num) (fun x ↦ ?_) fun x y ↦ ?_
    · have hsub : HasDerivAt (fun t : ℝ ↦ t - 10) 1 x := (hasDerivAt_id x).sub_const 10
      have hsq : HasDerivAt (fun t : ℝ ↦ 500 * (max 0 (t - 10)) ^ 2)
          (1000 * max 0 (x - 10)) x := by
        have hcomp := ((hasDerivAt_max_zero_sq (x - 10)).comp x hsub).const_mul (500 : ℝ)
        refine hcomp.congr_deriv ?_
        ring
      have hlin : HasDerivAt (fun t : ℝ ↦ if i = 0 then t else -t)
          (if i = 0 then (1 : ℝ) else -1) x := by
        split_ifs
        · exact hasDerivAt_id x
        · exact (hasDerivAt_id x).neg
      have htot := (hsq.add hlin).add_const (v ^ 2 / 2)
      simpa [hingeF, hingeGradU] using htot
    · rw [show hingeGradU i x v - hingeGradU i y v =
          1000 * (max 0 (x - 10) - max 0 (y - 10)) by simp [hingeGradU]; ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]
      have hlip := abs_max_zero_sub_le (x - 10) (y - 10)
      rw [show (x - 10) - (y - 10) = x - y by ring] at hlip
      exact mul_le_mul_of_nonneg_left hlip (by norm_num)
  · intro i u
    refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) (fun x y ↦ by simp [hingeGradV])
    have hd : HasDerivAt
        (fun t : ℝ ↦ 500 * (max 0 (u - 10)) ^ 2 + (if i = 0 then u else -u) + t ^ 2 / 2)
        x x := by
      have h0 := (hasDerivAt_const x (500 * (max 0 (u - 10)) ^ 2 +
        if i = 0 then u else -u)).add ((hasDerivAt_pow 2 x).div_const 2)
      exact h0.congr_deriv (by norm_num)
    exact hd
  · intro _ u v₁ v₂
    simp [hingeGradU]
  · intro _ u₁ u₂ v
    simp [hingeGradV]

private lemma isPartialGradDiversity_hinge :
    IsPartialGradDiversity 1 hingeGradU := by
  rw [isPartialGradDiversity_iff]
  refine ⟨zero_le_one, fun u v ↦ ?_⟩
  have havg : ∀ x : ℝ, avgGradU hingeGradU x v = 1000 * max 0 (x - 10) := fun x ↦ by
    simp [avgGradU_apply, hingeGradU]
    ring
  simp_rw [havg]
  simp [hingeGradU]

private lemma isPerSampleUSmooth_hinge :
    IsPerSampleUSmooth 1000 (fun i u v (_ : Unit) ↦ hingeGradU i u v) := by
  rw [isPerSampleUSmooth_iff]
  refine ⟨by norm_num, fun i u₁ u₂ _ _ ↦ ?_⟩
  simp only [hingeGradU, Real.norm_eq_abs]
  rw [show (1000 * max 0 (u₁ - 10) + if i = 0 then (1 : ℝ) else -1) -
      (1000 * max 0 (u₂ - 10) + if i = 0 then (1 : ℝ) else -1) =
      1000 * (max 0 (u₁ - 10) - max 0 (u₂ - 10)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]
  have hlip := abs_max_zero_sub_le (u₁ - 10) (u₂ - 10)
  rw [show (u₁ - 10) - (u₂ - 10) = u₁ - u₂ by ring] at hlip
  exact mul_le_mul_of_nonneg_left hlip (by norm_num)

private lemma dfedV_hinge_zero_init {useSAM : Bool} {ρ : ℝ} (t : ℕ) (i : Fin 2) (ω : Unit) :
    dfedV useSAM ρ 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2)) (Ωs := fun _ ↦ Unit)
      (fun i u v (_ : Unit) ↦ hingeGradU i u v) (fun i u v (_ : Unit) ↦ hingeGradV i u v)
      (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) t i ω = 0 := by
  induction t generalizing i with
  | zero => rw [dfedV_zero]
  | succ t ih =>
    rw [dfedV_succ, dfedVLocal_succ, dfedVLocal_zero, ih]
    simp [hingeGradV]

end HingeConsensusModel

section Counterexamples

/-- Counterexample refuting the literal DFedAlt local `u`-drift bound when the stepsize cap
`4 K_u L_u η_u ≤ 1` is omitted. -/
theorem not_literal_lemma3_u_drift_alt :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ : ℝ)
      (F : (i : Fin m) → ℝ → ℝ → ℝ)
      (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (stocGradV : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (P : Measure Unit) (μ : (i : Fin m) → Measure Unit)
      (u0 : Fin m → ℝ) (v0 : Fin m → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → Unit → Unit)
      (t k : ℕ),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧
      IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧
      iIndepFun ξ P ∧
      (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 0 < ηu ∧ 0 < ηv ∧ 2 * (Kv : ℝ) * Lv * ηv ≤ 1) ∧
      (∀ i j : Fin m, u0 i = u0 j) ∧
      k < Ku ∧
      ¬ ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedULocal false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
        18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (fun j ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
            ∂P)) := by
  refine ⟨2, 1, 100, 1 / 2, 3, 1, ⊤, twoClientAvgGossip, 1, 1, 0, 0, 1, 1, 1,
    quadF, quadGradU, quadGradV, (fun i u v _ ↦ quadGradU i u v),
    (fun i u v _ ↦ quadGradV i u v), unitP, (fun _ ↦ unitP), (fun _ ↦ 1), (fun _ ↦ 0),
    unitXi 2, 0, 2, ?_⟩
  have hsm := stronglyMeasurable_constUnit isPartialSmooth_quadF
  refine ⟨inferInstance, isProbabilityMeasure_unitP, fun _ ↦ isProbabilityMeasure_unitP,
    isPaperGossipMatrix_twoClientAvgGossip, isPartialSmooth_quadF,
    isBoundedStocGradVar_unit zero_le_one zero_le_one quadGradU quadGradV,
    isPartialGradDiversity_quad zero_le_one, hsm.1, hsm.2,
    measurable_unitXi 2, map_unitXi 2, iIndepFun_unitXi 2,
    ⟨one_pos, one_pos, le_rfl, le_rfl⟩, ⟨one_pos, one_pos, one_pos⟩,
    ⟨by omega, by omega, by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ rfl, by omega, ?_⟩
  have hv1 : ∀ i (ω : Unit), dfedV false 1 100 (1 / 2) 3 1 twoClientAvgGossip
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ quadGradU i u v)
      (fun i u v (_ : Unit) ↦ quadGradV i u v) (fun _ ↦ 1) (fun _ ↦ 0) (unitXi 2) 1 i ω = 0 :=
    dfedV_quad_zero (fun _ ↦ 1) 0 rfl
  have hu0 : ∀ i (ω : Unit), dfedU false 1 100 (1 / 2) 3 1 twoClientAvgGossip
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ quadGradU i u v)
      (fun i u v (_ : Unit) ↦ quadGradV i u v) (fun _ ↦ 1) (fun _ ↦ 0) (unitXi 2) 0 i ω = 1 :=
    fun i ω ↦ by rw [dfedU_zero]
  have hu2 : ∀ i (ω : Unit), dfedULocal false 1 100 (1 / 2) 3 1 twoClientAvgGossip
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ quadGradU i u v)
      (fun i u v (_ : Unit) ↦ quadGradV i u v) (fun _ ↦ 1) (fun _ ↦ 0) (unitXi 2) 0 2 i ω =
      9801 := fun i ω ↦ by
    rw [dfedULocal_succ, uLocalStep_false, dfedULocal_succ, uLocalStep_false,
      dfedULocal_zero, dfedU_zero, hv1]
    simp [quadGradU]
    norm_num
  simp only [integral_unitP, hu2, hu0, avgGradU_apply, Fin.sum_univ_two]
  simp only [quadGradU]
  norm_num

/-- Counterexample refuting the literal DFedSalt local `u`-drift bound
even with `6 K_u L_u η_u ≤ 1` and `IsPerSampleUSmooth`, due to the missing `K_u` factor in the
SAM perturbation term `6 η_u^2 K_u L_u^2 ρ^2`. -/
theorem not_literal_lemma4_u_drift_salt :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ : ℝ)
      (F : (i : Fin m) → ℝ → ℝ → ℝ)
      (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (stocGradV : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (P : Measure Unit) (μ : (i : Fin m) → Measure Unit)
      (u0 : Fin m → ℝ) (v0 : Fin m → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → Unit → Unit)
      (t k : ℕ),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧
      IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧
      IsPerSampleUSmooth Lu stocGradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧
      iIndepFun ξ P ∧
      (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 0 < ρ ∧ 0 < ηu ∧ 0 < ηv ∧
        6 * (Ku : ℝ) * Lu * ηu ≤ 1 ∧ 2 * (Kv : ℝ) * Lv * ηv ≤ 1) ∧
      (∀ i j : Fin m, u0 i = u0 j) ∧
      k < Ku ∧
      ¬ ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedULocal true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
            dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω‖ ^ 2 ∂P ≤
        6 * ηu ^ 2 * (Ku : ℝ) * Lu ^ 2 * ρ ^ 2 +
          18 * ηu ^ 2 * (Ku : ℝ) ^ 2 * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (fun j ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
              ∂P)) := by
  refine ⟨2, 100, 1 / 600, 1 / 2, 100, 1, ⊤, twoClientAvgGossip, 1, 1, 0, 0,
    1 / 100, 1 / 100, 1 / 100, saltF, saltGradU, saltGradV,
    (fun i u v _ ↦ saltGradU i u v), (fun i u v _ ↦ saltGradV i u v),
    unitP, (fun _ ↦ unitP), (fun _ ↦ 0), (fun _ ↦ 0), unitXi 2, 0, 99, ?_⟩
  have hsm := stronglyMeasurable_constUnit isPartialSmooth_saltF
  refine ⟨inferInstance, isProbabilityMeasure_unitP, fun _ ↦ isProbabilityMeasure_unitP,
    isPaperGossipMatrix_twoClientAvgGossip, isPartialSmooth_saltF,
    isBoundedStocGradVar_unit (by norm_num) (by norm_num) saltGradU saltGradV,
    isPartialGradDiversity_salt (by norm_num), isPerSampleUSmooth_salt, hsm.1, hsm.2,
    measurable_unitXi 2, map_unitXi 2, iIndepFun_unitXi 2,
    ⟨one_pos, one_pos, le_rfl, le_rfl⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ rfl, by omega, ?_⟩
  have h0_lo := (dfedULocal_salt_bounds 99 (by omega) 0).1
  have h1_lo := (dfedULocal_salt_bounds 99 (by omega) 1).1
  have hsq0 : (4356 / 25 : ℝ) ≤
      ‖dfedULocal true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip (Ωs := fun _ ↦ Unit)
        (fun i u v (_ : Unit) ↦ saltGradU i u v) (fun i u v (_ : Unit) ↦ saltGradV i u v)
        (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 0 99 0 ()‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h0_lo]
  have hsq1 : (4356 / 25 : ℝ) ≤
      ‖dfedULocal true 100 (1 / 600) (1 / 2) 100 1 twoClientAvgGossip (Ωs := fun _ ↦ Unit)
        (fun i u v (_ : Unit) ↦ saltGradU i u v) (fun i u v (_ : Unit) ↦ saltGradV i u v)
        (fun _ ↦ 0) (fun _ ↦ 0) (unitXi 2) 0 99 1 ()‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h1_lo]
  simp only [integral_unitP, dfedU_zero, sub_zero, avgGradU_apply, Fin.sum_univ_two]
  simp only [saltGradU] at hsq0 hsq1 ⊢
  norm_num at hsq0 hsq1 ⊢
  linarith

/-- Counterexample refuting the literal DFedAlt consensus-shift bound at
`t = 0` under non-consensus initialization, even when `6 K_u L_u η_u ≤ 1`. -/
theorem not_literal_lemma5_consensus_shift_alt :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ : ℝ)
      (F : (i : Fin m) → ℝ → ℝ → ℝ)
      (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (stocGradV : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (P : Measure Unit) (μ : (i : Fin m) → Measure Unit)
      (u0 : Fin m → ℝ) (v0 : Fin m → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → Unit → Unit)
      (t : ℕ),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧
      IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧
      iIndepFun ξ P ∧
      (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 0 < ηu ∧ 0 < ηv ∧
        6 * (Ku : ℝ) * Lu * ηu ≤ 1 ∧ 2 * (Kv : ℝ) * Lv * ηv ≤ 1) ∧
      spectralMixingParam W < 1 ∧
      ¬ ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
        18 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - spectralMixingParam W) ^ 2 *
          (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (fun j ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
              ∂P)) := by
  let u0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  refine ⟨2, 1, 1 / 12, 1 / 2, 1, 1, ⊤, Optimization.twoNodeGossip (1 / 2), 1, 1, 0, 0,
    1 / 10, 1 / 10, 1 / 10, quadF, quadGradU, quadGradV,
    (fun i u v _ ↦ quadGradU i u v), (fun i u v _ ↦ quadGradV i u v),
    unitP, (fun _ ↦ unitP), u0, (fun _ ↦ 0), unitXi 2, 0, ?_⟩
  have hsm := stronglyMeasurable_constUnit isPartialSmooth_quadF
  have hlam : spectralMixingParam (Optimization.twoNodeGossip (1 / 2 : ℝ)) = 1 / 2 :=
    spectralMixingParam_twoNodeGossip (by norm_num) (by norm_num)
  refine ⟨inferInstance, isProbabilityMeasure_unitP, fun _ ↦ isProbabilityMeasure_unitP,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_quadF,
    isBoundedStocGradVar_unit (by norm_num) (by norm_num) quadGradU quadGradV,
    isPartialGradDiversity_quad (by norm_num), hsm.1, hsm.2,
    measurable_unitXi 2, map_unitXi 2, iIndepFun_unitXi 2,
    ⟨one_pos, one_pos, le_rfl, le_rfl⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by rw [hlam]; norm_num, ?_⟩
  rw [hlam]
  simp only [integral_unitP, dfedUBar_def, dfedU_zero, avgGradU_apply, quadGradU,
    Fin.sum_univ_two, u0]
  norm_num

/-- Counterexample refuting the literal DFedAlt consensus-shift bound at
`t = 1` even with consensus initialization `∀ i j, u0 i = u0 j`. -/
theorem not_literal_lemma5_consensus_shift_alt_of_consensus_init :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ : ℝ)
      (F : (i : Fin m) → ℝ → ℝ → ℝ)
      (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (stocGradV : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (P : Measure Unit) (μ : (i : Fin m) → Measure Unit)
      (u0 : Fin m → ℝ) (v0 : Fin m → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → Unit → Unit)
      (t : ℕ),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧
      IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧
      iIndepFun ξ P ∧
      (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 0 < ηu ∧ 0 < ηv ∧ 2 * (Kv : ℝ) * Lv * ηv ≤ 1) ∧
      (∀ i j : Fin m, u0 i = u0 j) ∧
      spectralMixingParam W < 1 ∧
      ¬ ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
        18 * ηu ^ 2 * (Ku : ℝ) ^ 2 / (1 - spectralMixingParam W) ^ 2 *
          (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (fun j ↦ dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
              ∂P)) := by
  refine ⟨2, 1, 1, 1 / 2, 2, 1, ⊤, Optimization.twoNodeGossip (1 / 2), 1000, 1, 0, 0,
    1 / 10, 1 / 10, 1, hingeF, hingeGradU, hingeGradV,
    (fun i u v _ ↦ hingeGradU i u v), (fun i u v _ ↦ hingeGradV i u v),
    unitP, (fun _ ↦ unitP), (fun _ ↦ 10), (fun _ ↦ 0), unitXi 2, 1, ?_⟩
  have hsm := stronglyMeasurable_constUnit isPartialSmooth_hingeF
  have hlam : spectralMixingParam (Optimization.twoNodeGossip (1 / 2 : ℝ)) = 1 / 2 :=
    spectralMixingParam_twoNodeGossip (by norm_num) (by norm_num)
  refine ⟨inferInstance, isProbabilityMeasure_unitP, fun _ ↦ isProbabilityMeasure_unitP,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_hingeF,
    isBoundedStocGradVar_unit (by norm_num) (by norm_num) hingeGradU hingeGradV,
    isPartialGradDiversity_hinge, hsm.1, hsm.2,
    measurable_unitXi 2, map_unitXi 2, iIndepFun_unitXi 2,
    ⟨by norm_num, one_pos, le_rfl, le_rfl⟩, ⟨by norm_num, by norm_num, one_pos⟩,
    ⟨by omega, by omega, one_pos, by norm_num, by norm_num⟩,
    fun _ _ ↦ rfl, by rw [hlam]; norm_num, ?_⟩
  have hv1 : ∀ i (ω : Unit), dfedV false 1 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 1 i ω =
      0 :=
    dfedV_hinge_zero_init 1
  have hz0 : dfedULocal false 1 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 0 2 0 () =
      8 := by
    rw [dfedULocal_succ, uLocalStep_false, dfedULocal_succ, uLocalStep_false,
      dfedULocal_zero, dfedU_zero, hv1]
    simp [hingeGradU]
    norm_num
  have hz1 : dfedULocal false 1 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 0 2 1 () =
      -988 := by
    rw [dfedULocal_succ, uLocalStep_false, dfedULocal_succ, uLocalStep_false,
      dfedULocal_zero, dfedU_zero, hv1]
    simp [hingeGradU]
    norm_num
  have hu1_0 : dfedU false 1 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 1 0 () =
      -241 := by
    rw [dfedU_succ, Fin.sum_univ_two, hz0, hz1]
    simp [Optimization.twoNodeGossip_apply]
    norm_num
  have hu1_1 : dfedU false 1 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 1 1 () =
      -739 := by
    rw [dfedU_succ, Fin.sum_univ_two, hz0, hz1]
    simp [Optimization.twoNodeGossip_apply]
    norm_num
  rw [hlam]
  simp only [integral_unitP, dfedUBar_def, Fin.sum_univ_two, hu1_0, hu1_1, avgGradU_apply]
  simp only [hingeGradU]
  norm_num

/-- Counterexample refuting the literal DFedSalt consensus-shift bound at
`t = 0` under non-consensus initialization, even when `6 K_u L_u η_u ≤ 1` and
`IsPerSampleUSmooth` hold. -/
theorem not_literal_lemma6_consensus_shift_salt :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ : ℝ)
      (F : (i : Fin m) → ℝ → ℝ → ℝ)
      (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (stocGradV : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (P : Measure Unit) (μ : (i : Fin m) → Measure Unit)
      (u0 : Fin m → ℝ) (v0 : Fin m → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → Unit → Unit)
      (t : ℕ),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧
      IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧
      IsPerSampleUSmooth Lu stocGradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧
      iIndepFun ξ P ∧
      (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 0 < ρ ∧ 0 < ηu ∧ 0 < ηv ∧
        6 * (Ku : ℝ) * Lu * ηu ≤ 1 ∧ 2 * (Kv : ℝ) * Lv * ηv ≤ 1) ∧
      spectralMixingParam W < 1 ∧
      ¬ ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
        6 * ηu ^ 2 * (Ku : ℝ) / (1 - spectralMixingParam W) ^ 2 *
          (Lu ^ 2 * ρ ^ 2 + 3 * (Ku : ℝ) * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (fun j ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
              ∂P))) := by
  let u0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  refine ⟨2, 1 / 100, 1 / 12, 1 / 2, 1, 1, ⊤, Optimization.twoNodeGossip (1 / 2), 1, 1, 0, 0,
    1 / 10, 1 / 10, 1 / 10, quadF, quadGradU, quadGradV,
    (fun i u v _ ↦ quadGradU i u v), (fun i u v _ ↦ quadGradV i u v),
    unitP, (fun _ ↦ unitP), u0, (fun _ ↦ 0), unitXi 2, 0, ?_⟩
  have hsm := stronglyMeasurable_constUnit isPartialSmooth_quadF
  have hlam : spectralMixingParam (Optimization.twoNodeGossip (1 / 2 : ℝ)) = 1 / 2 :=
    spectralMixingParam_twoNodeGossip (by norm_num) (by norm_num)
  refine ⟨inferInstance, isProbabilityMeasure_unitP, fun _ ↦ isProbabilityMeasure_unitP,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_quadF,
    isBoundedStocGradVar_unit (by norm_num) (by norm_num) quadGradU quadGradV,
    isPartialGradDiversity_quad (by norm_num), isPerSampleUSmooth_quad, hsm.1, hsm.2,
    measurable_unitXi 2, map_unitXi 2, iIndepFun_unitXi 2,
    ⟨one_pos, one_pos, le_rfl, le_rfl⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by rw [hlam]; norm_num, ?_⟩
  rw [hlam]
  simp only [integral_unitP, dfedUBar_def, dfedU_zero, avgGradU_apply, quadGradU,
    Fin.sum_univ_two, u0]
  norm_num

/-- Counterexample refuting the literal DFedSalt consensus-shift bound at
`t = 1` even with `IsPerSampleUSmooth` and consensus initialization `∀ i j, u0 i = u0 j`. -/
theorem not_literal_lemma6_consensus_shift_salt_of_consensus_init :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ : ℝ)
      (F : (i : Fin m) → ℝ → ℝ → ℝ)
      (gradU : (i : Fin m) → ℝ → ℝ → ℝ) (gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (stocGradV : (i : Fin m) → ℝ → ℝ → Unit → ℝ)
      (P : Measure Unit) (μ : (i : Fin m) → Measure Unit)
      (u0 : Fin m → ℝ) (v0 : Fin m → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → Unit → Unit)
      (t : ℕ),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧
      IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧
      IsPerSampleUSmooth Lu stocGradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Unit ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧
      iIndepFun ξ P ∧
      (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 0 < ρ ∧ 0 < ηu ∧ 0 < ηv ∧ 2 * (Kv : ℝ) * Lv * ηv ≤ 1) ∧
      (∀ i j : Fin m, u0 i = u0 j) ∧
      spectralMixingParam W < 1 ∧
      ¬ ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω -
            dfedUBar true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω‖ ^ 2 ∂P ≤
        6 * ηu ^ 2 * (Ku : ℝ) / (1 - spectralMixingParam W) ^ 2 *
          (Lu ^ 2 * ρ ^ 2 + 3 * (Ku : ℝ) * (σu ^ 2 + δ ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m,
            ∫ ω, ‖avgGradU gradU (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
              (fun j ↦ dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2
              ∂P))) := by
  refine ⟨2, 1 / 1000, 1, 1 / 2, 2, 1, ⊤, Optimization.twoNodeGossip (1 / 2), 1000, 1, 0, 0,
    1 / 10, 1 / 10, 1, hingeF, hingeGradU, hingeGradV,
    (fun i u v _ ↦ hingeGradU i u v), (fun i u v _ ↦ hingeGradV i u v),
    unitP, (fun _ ↦ unitP), (fun _ ↦ 10), (fun _ ↦ 0), unitXi 2, 1, ?_⟩
  have hsm := stronglyMeasurable_constUnit isPartialSmooth_hingeF
  have hlam : spectralMixingParam (Optimization.twoNodeGossip (1 / 2 : ℝ)) = 1 / 2 :=
    spectralMixingParam_twoNodeGossip (by norm_num) (by norm_num)
  refine ⟨inferInstance, isProbabilityMeasure_unitP, fun _ ↦ isProbabilityMeasure_unitP,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_hingeF,
    isBoundedStocGradVar_unit (by norm_num) (by norm_num) hingeGradU hingeGradV,
    isPartialGradDiversity_hinge, isPerSampleUSmooth_hinge, hsm.1, hsm.2,
    measurable_unitXi 2, map_unitXi 2, iIndepFun_unitXi 2,
    ⟨by norm_num, one_pos, le_rfl, le_rfl⟩, ⟨by norm_num, by norm_num, one_pos⟩,
    ⟨by omega, by omega, by norm_num, one_pos, by norm_num, by norm_num⟩,
    fun _ _ ↦ rfl, by rw [hlam]; norm_num, ?_⟩
  have hv1 : ∀ i (ω : Unit), dfedV true (1 / 1000) 1 (1 / 2) 2 1
      (Optimization.twoNodeGossip (1 / 2)) (Ωs := fun _ ↦ Unit)
      (fun i u v (_ : Unit) ↦ hingeGradU i u v) (fun i u v (_ : Unit) ↦ hingeGradV i u v)
      (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 1 i ω = 0 :=
    dfedV_hinge_zero_init 1
  have hu01_0 : dfedULocal true (1 / 1000) 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 0 1 0 () =
      8 := by
    rw [dfedULocal_succ, uLocalStep_true, dfedULocal_zero, dfedU_zero, hv1]
    have hp : samPerturb (1 / 1000 : ℝ) (hingeGradU 0 10 0) = 1 / 1000 := by
      rw [samPerturb_def]
      simp [hingeGradU]
    change (10 : ℝ) - 1 • hingeGradU 0 (10 + samPerturb (1 / 1000) (hingeGradU 0 10 0)) 0 = 8
    rw [hp]
    simp [hingeGradU]
    norm_num
  have hu01_1 : dfedULocal true (1 / 1000) 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 0 1 1 () =
      11 := by
    rw [dfedULocal_succ, uLocalStep_true, dfedULocal_zero, dfedU_zero, hv1]
    have hp : samPerturb (1 / 1000 : ℝ) (hingeGradU 1 10 0) = -(1 / 1000) := by
      rw [samPerturb_def]
      simp [hingeGradU]
    change (10 : ℝ) - 1 • hingeGradU 1 (10 + samPerturb (1 / 1000) (hingeGradU 1 10 0)) 0 = 11
    rw [hp]
    simp [hingeGradU]
    norm_num
  have hz0 : dfedULocal true (1 / 1000) 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 0 2 0 () =
      7 := by
    rw [dfedULocal_succ, uLocalStep_true, hu01_0, hv1]
    have hp : samPerturb (1 / 1000 : ℝ) (hingeGradU 0 8 0) = 1 / 1000 := by
      rw [samPerturb_def]
      simp [hingeGradU]
      norm_num
    change (8 : ℝ) - 1 • hingeGradU 0 (8 + samPerturb (1 / 1000) (hingeGradU 0 8 0)) 0 = 7
    rw [hp]
    simp [hingeGradU]
    norm_num
  have hz1 : dfedULocal true (1 / 1000) 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 0 2 1 () =
      -989 := by
    rw [dfedULocal_succ, uLocalStep_true, hu01_1, hv1]
    have hp : samPerturb (1 / 1000 : ℝ) (hingeGradU 1 11 0) = 1 / 1000 := by
      rw [samPerturb_def]
      simp [hingeGradU]
      norm_num
    change (11 : ℝ) - 1 • hingeGradU 1 (11 + samPerturb (1 / 1000) (hingeGradU 1 11 0)) 0 = -989
    rw [hp]
    simp [hingeGradU]
    norm_num
  have hu1_0 : dfedU true (1 / 1000) 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 1 0 () =
      -242 := by
    rw [dfedU_succ, Fin.sum_univ_two, hz0, hz1]
    simp [Optimization.twoNodeGossip_apply]
    norm_num
  have hu1_1 : dfedU true (1 / 1000) 1 (1 / 2) 2 1 (Optimization.twoNodeGossip (1 / 2))
      (Ωs := fun _ ↦ Unit) (fun i u v (_ : Unit) ↦ hingeGradU i u v)
      (fun i u v (_ : Unit) ↦ hingeGradV i u v) (fun _ ↦ 10) (fun _ ↦ 0) (unitXi 2) 1 1 () =
      -740 := by
    rw [dfedU_succ, Fin.sum_univ_two, hz0, hz1]
    simp [Optimization.twoNodeGossip_apply]
    norm_num
  rw [hlam]
  simp only [integral_unitP, dfedUBar_def, Fin.sum_univ_two, hu1_0, hu1_1, avgGradU_apply]
  simp only [hingeGradU]
  norm_num

end Counterexamples

end Papers.arxiv_2305_15157
