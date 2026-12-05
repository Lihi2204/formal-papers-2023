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

public import Papers.arxiv_2305_15157.ConsensusShift
public import Papers.arxiv_2305_15157.UPhaseDescent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Standing-Hypothesis Non-Vacuity and Literal Theorem 1–2 Counterexamples

Proves `dfed_hypotheses_nonvacuous` (joint satisfiability of all standing and repaired convergence
hypotheses on a coupled smooth model) and `not_literal_theorem1_conver_alt` /
`not_literal_theorem2_conver_salt`, refuting the literal convergence bounds in
`content/06_theory.tex` for all `C > 0` due to the omitted `Θ(σ_u² / (L_u K_u √T))` variance floor.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti.Probability PaperLib
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2305_15157

section BernoulliAndRademacher

private def rad (b : Bool) : ℝ := if b then 1 else -1
private lemma rad_sq (b : Bool) : rad b ^ 2 = 1 := by cases b <;> norm_num [rad]
private lemma abs_rad (b : Bool) : |rad b| = 1 := by cases b <;> norm_num [rad]
private lemma measurable_rad : Measurable rad := measurable_from_top

private def bernoulliHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliHalf : IsProbabilityMeasure bernoulliHalf := by
  rw [isProbabilityMeasure_iff]; simp only [bernoulliHalf, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]; exact ENNReal.add_halves 1

private lemma integral_bernoulliHalf (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliHalf = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  rw [bernoulliHalf, integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hne)
      ((integrable_dirac eNorm_lt_top).smul_measure hne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private def radP (m : ℕ) : Measure ((ℕ × Bool × ℕ × Fin m) → Bool) :=
  let _ := isProbabilityMeasure_bernoulliHalf; Measure.infinitePi (fun _ ↦ bernoulliHalf)
private def radXi (m : ℕ) (idx : ℕ × Bool × ℕ × Fin m)
    (ω : (ℕ × Bool × ℕ × Fin m) → Bool) : Bool := ω idx
private lemma isProbabilityMeasure_radP (m : ℕ) : IsProbabilityMeasure (radP m) := by
  have := isProbabilityMeasure_bernoulliHalf; dsimp only [radP]; infer_instance
private lemma measurable_radXi (m : ℕ) (idx : ℕ × Bool × ℕ × Fin m) :
    Measurable (radXi m idx) := measurable_pi_apply idx
private lemma map_radXi (m : ℕ) (idx : ℕ × Bool × ℕ × Fin m) :
    (radP m).map (radXi m idx) = bernoulliHalf :=
  let _ := isProbabilityMeasure_bernoulliHalf
  Measure.infinitePi_map_eval (fun _ ↦ bernoulliHalf) idx
private lemma iIndepFun_radXi (m : ℕ) : iIndepFun (radXi m) (radP m) :=
  let _ := isProbabilityMeasure_bernoulliHalf
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ bernoulliHalf)

private lemma hasLipschitzGrad_real {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    TauCeti.HasLipschitzGrad L f g := by
  rw [TauCeti.hasLipschitzGrad_iff]
  exact ⟨hL, fun x ↦ (hf x).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun y ↦ by simp [smul_eq_mul]),
    fun x y ↦ by simpa [Real.norm_eq_abs] using hg x y⟩

private lemma memLp_bernoulliHalf (f : Bool → ℝ) : MemLp f 2 bernoulliHalf := by
  have := isProbabilityMeasure_bernoulliHalf
  exact MemLp.of_bound (measurable_from_top (f := f)).aestronglyMeasurable
    (max |f true| |f false|) (Eventually.of_forall fun b ↦ by cases b <;> simp [Real.norm_eq_abs])

private lemma isBoundedStocGradVar_rad {m : ℕ} {σu σv c : ℝ} (hσu : 1 ≤ σu)
    (hσv : |c| ≤ σv) (gradU gradV : (i : Fin m) → ℝ → ℝ → ℝ) :
    IsBoundedStocGradVar σu σv gradU gradV
      (fun i u v b ↦ gradU i u v + rad b) (fun i u v b ↦ gradV i u v + c * rad b)
      (fun _ ↦ bernoulliHalf) := by
  have := isProbabilityMeasure_bernoulliHalf; rw [isBoundedStocGradVar_iff]
  refine ⟨by linarith, (abs_nonneg c).trans hσv, fun _ _ _ ↦ memLp_bernoulliHalf _,
    fun _ _ _ ↦ memLp_bernoulliHalf _,
    fun _ _ _ ↦ by rw [integral_bernoulliHalf]; simp [rad]; ring,
    fun _ _ _ ↦ by rw [integral_bernoulliHalf]; simp [rad]; ring, fun i u v ↦ ?_, fun i u v ↦ ?_⟩
  · rw [show (fun b : Bool ↦ ‖gradU i u v + rad b - gradU i u v‖ ^ 2) = fun _ ↦ (1 : ℝ) from
      funext fun b ↦ by rw [add_sub_cancel_left, Real.norm_eq_abs, abs_rad, one_pow],
      integral_const, probReal_univ, one_smul]; nlinarith
  · rw [show (fun b : Bool ↦ ‖gradV i u v + c * rad b - gradV i u v‖ ^ 2) = fun _ ↦ c ^ 2 from
      funext fun b ↦ by
        rw [add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_rad, mul_one, sq_abs],
      integral_const, probReal_univ, one_smul, ← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) hσv 2

end BernoulliAndRademacher

section NonVacuity

private def nonvacF (i : Fin 2) (u v : ℝ) : ℝ :=
  u ^ 2 / 2 + v ^ 2 / 2 + (1 / 4 : ℝ) * Real.sin u * Real.sin v + (if i = 0 then 0 else u) + 2
private def nonvacGradU (i : Fin 2) (u v : ℝ) : ℝ :=
  u + (1 / 4 : ℝ) * Real.cos u * Real.sin v + (if i = 0 then 0 else 1)
private def nonvacGradV (_ : Fin 2) (u v : ℝ) : ℝ := v + (1 / 4 : ℝ) * Real.sin u * Real.cos v

private lemma isPartialSmooth_nonvacF :
    IsPartialSmooth 2 2 (1 / 4) (1 / 4) nonvacF nonvacGradU nonvacGradV := by
  have hq : ∀ a b : ℝ, |a| ≤ 1 → |(1 / 4 : ℝ) * (a * b)| ≤ 1 / 4 * |b| := fun a b ha ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_mul]
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg b)]
  rw [isPartialSmooth_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i v; refine hasLipschitzGrad_real (by norm_num) (fun x ↦ ?_) fun x y ↦ ?_
    · change HasDerivAt (fun t ↦ nonvacF i t v) (nonvacGradU i x v) x
      have h3 : HasDerivAt (fun t : ℝ ↦ if i = 0 then (0 : ℝ) else t)
          (if i = 0 then (0 : ℝ) else 1) x := by
        split_ifs <;> [exact hasDerivAt_const x 0; exact hasDerivAt_id x]
      simpa [nonvacF, nonvacGradU] using (((((hasDerivAt_pow 2 x).div_const 2).add_const
        (v ^ 2 / 2)).add (((Real.hasDerivAt_sin x).const_mul (1 / 4 : ℝ)).mul_const
        (Real.sin v))).add h3).add_const 2 |>.congr_deriv (by ring)
    · rw [show nonvacGradU i x v - nonvacGradU i y v =
          x - y + (1 / 4 : ℝ) * (Real.sin v * (Real.cos x - Real.cos y)) by
        simp only [nonvacGradU]; ring]
      linarith [abs_add_le (x - y) ((1 / 4 : ℝ) * (Real.sin v * (Real.cos x - Real.cos y))),
        hq _ (Real.cos x - Real.cos y) (Real.abs_sin_le_one v),
        Real.abs_cos_sub_cos_le x y, abs_nonneg (x - y)]
  · intro i u; refine hasLipschitzGrad_real (by norm_num) (fun y ↦ ?_) fun x y ↦ ?_
    · change HasDerivAt (fun t ↦ nonvacF i u t) (nonvacGradV i u y) y
      simpa [nonvacF, nonvacGradV, mul_assoc] using
        (((((hasDerivAt_pow 2 y).div_const 2).const_add (u ^ 2 / 2)).add
          ((Real.hasDerivAt_sin y).const_mul ((1 / 4 : ℝ) * Real.sin u))).add_const
          (if i = 0 then (0 : ℝ) else u)).add_const 2 |>.congr_deriv (by ring)
    · rw [show nonvacGradV i u x - nonvacGradV i u y =
          x - y + (1 / 4 : ℝ) * (Real.sin u * (Real.cos x - Real.cos y)) by
        simp only [nonvacGradV]; ring]
      linarith [abs_add_le (x - y) ((1 / 4 : ℝ) * (Real.sin u * (Real.cos x - Real.cos y))),
        hq _ (Real.cos x - Real.cos y) (Real.abs_sin_le_one u),
        Real.abs_cos_sub_cos_le x y, abs_nonneg (x - y)]
  · intro i u v₁ v₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show nonvacGradU i u v₁ - nonvacGradU i u v₂ =
        (1 / 4 : ℝ) * (Real.cos u * (Real.sin v₁ - Real.sin v₂)) by simp only [nonvacGradU]; ring]
    exact (hq _ _ (Real.abs_cos_le_one u)).trans (by linarith [Real.abs_sin_sub_sin_le v₁ v₂])
  · intro i u₁ u₂ v
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show nonvacGradV i u₁ v - nonvacGradV i u₂ v =
        (1 / 4 : ℝ) * (Real.cos v * (Real.sin u₁ - Real.sin u₂)) by simp only [nonvacGradV]; ring]
    exact (hq _ _ (Real.abs_cos_le_one v)).trans (by linarith [Real.abs_sin_sub_sin_le u₁ u₂])

private lemma isPartialGradDiversity_nonvac : IsPartialGradDiversity 1 nonvacGradU := by
  rw [isPartialGradDiversity_iff]; refine ⟨zero_le_one, fun u v ↦ ?_⟩; rw [Fin.sum_univ_two]
  have hb : ∀ (k : Fin 2) (s : ℝ), s = 1 / 2 ∨ s = -1 / 2 →
      ∀ a b, ‖(1 / 8 : ℝ) * (Real.cos (u k) * (Real.sin a - Real.sin b)) + s‖ ^ 2 ≤ 1 := by
    intro k s hs a b; rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
    have hm := abs_le.mp (show |Real.cos (u k) * (Real.sin a - Real.sin b)| ≤ 2 by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) ((abs_sub _ _).trans
        (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)))
        (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
    rcases hs with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show nonvacGradU 0 (u 0) (v 0) - avgGradU nonvacGradU (u 0) v =
      (1 / 8 : ℝ) * (Real.cos (u 0) * (Real.sin (v 0) - Real.sin (v 1))) + (-1 / 2) by
    rw [avgGradU_apply, Fin.sum_univ_two, Nat.cast_ofNat, smul_eq_mul]; simp [nonvacGradU]; ring,
    show nonvacGradU 1 (u 1) (v 1) - avgGradU nonvacGradU (u 1) v =
      (1 / 8 : ℝ) * (Real.cos (u 1) * (Real.sin (v 1) - Real.sin (v 0))) + (1 / 2) by
    rw [avgGradU_apply, Fin.sum_univ_two, Nat.cast_ofNat, smul_eq_mul]; simp [nonvacGradU]; ring]
  linarith [hb 0 (-1 / 2) (Or.inr rfl) (v 0) (v 1), hb 1 (1 / 2) (Or.inl rfl) (v 1) (v 0)]

private lemma isPerSampleUSmooth_nonvac :
    IsPerSampleUSmooth 2 (fun i u v b ↦ nonvacGradU i u v + rad b) := by
  rw [isPerSampleUSmooth_iff]; exact ⟨by norm_num, fun i u₁ u₂ v _ ↦ by
    simpa [sub_add_sub_cancel] using (isPartialSmooth_nonvacF.smoothU i v).lipschitz u₁ u₂⟩

private lemma nonneg_avgObj_nonvacF (u : ℝ) (v : Fin 2 → ℝ) : 0 ≤ avgObj nonvacF u v := by
  rw [avgObj_apply, Fin.sum_univ_two, Nat.cast_ofNat, show (2 : ℝ)⁻¹ *
      (nonvacF 0 u (v 0) + nonvacF 1 u (v 1)) = (u + 1 / 2) ^ 2 / 2 + (v 0 ^ 2 + v 1 ^ 2) / 4 +
      (1 / 8 : ℝ) * (Real.sin u * (Real.sin (v 0) + Real.sin (v 1))) + 15 / 8 by
    simp only [nonvacF, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; ring]
  have hsin : |Real.sin u * (Real.sin (v 0) + Real.sin (v 1))| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one u)
      ((abs_add_le _ _).trans (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)))
      (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  linarith [sq_nonneg (u + 1 / 2), sq_nonneg (v 0), sq_nonneg (v 1), (abs_le.mp hsin).1]

/-- Non-vacuity of ALL standing assumptions and repaired convergence hypotheses on a
non-degenerate coupled smooth model (`L_uv, L_vu, δ, σ_u, σ_v > 0`, `0 < λ < 1`, `K_u = K_v = 2`).
-/
theorem dfed_hypotheses_nonvacuous :
    ∃ (m : ℕ) (ρ ηu ηv : ℝ) (Ku Kv T : ℕ) (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
      (Lu Lv Luv Lvu σu σv δ FStar : ℝ) (F gradU gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU stocGradV : (i : Fin m) → ℝ → ℝ → Bool → ℝ)
      (P : Measure ((ℕ × Bool × ℕ × Fin m) → Bool)) (μ : (i : Fin m) → Measure Bool)
      (u0 : Fin m → ℝ) (ξ : (ℕ × Bool × ℕ × Fin m) → ((ℕ × Bool × ℕ × Fin m) → Bool) → Bool),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧ IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧ IsPerSampleUSmooth Lu stocGradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧ iIndepFun ξ P ∧
      (∀ u v, FStar ≤ avgObj F u v) ∧ (0 < Lu ∧ 0 < Lv ∧ 0 < Luv ∧ 0 < Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧ (0 < spectralMixingParam W ∧ spectralMixingParam W < 1) ∧
      (1 ≤ Ku ∧ 1 ≤ Kv ∧ 1 ≤ T ∧ 0 < ρ ∧ 0 < ηu ∧ 0 < ηv) ∧ (∀ i j : Fin m, u0 i = u0 j) ∧
      48 * (Ku : ℝ) * Lu * ηu ≤ 1 - spectralMixingParam W ∧ 40 * (Kv : ℝ) * Lv * ηv ≤ 1 ∧
      576 * (Ku : ℝ) * (Kv : ℝ) * Lvu ^ 2 * ηu * ηv ≤ (1 - spectralMixingParam W) ^ 2 ∧
      1 ≤ (1 - spectralMixingParam W) * Real.sqrt T := by
  refine ⟨2, 1 / 10, 1 / 400, 1 / 200, 2, 2, 100, ⊤, Optimization.twoNodeGossip (1 / 2),
    2, 2, 1 / 4, 1 / 4, 1, 1, 1, 0, nonvacF, nonvacGradU, nonvacGradV,
    (fun i u v b ↦ nonvacGradU i u v + rad b), (fun i u v b ↦ nonvacGradV i u v + rad b),
    radP 2, (fun _ ↦ bernoulliHalf), (fun _ ↦ 0), radXi 2, ?_⟩
  have hlam : spectralMixingParam (Optimization.twoNodeGossip (1 / 2 : ℝ)) = 1 / 2 :=
    spectralMixingParam_twoNodeGossip (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (100 : ℕ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcr : Continuous rad := continuous_of_discreteTopology
  refine ⟨inferInstance, isProbabilityMeasure_radP 2, fun _ ↦ isProbabilityMeasure_bernoulliHalf,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_nonvacF,
    (by simpa using isBoundedStocGradVar_rad (σu := 1) (σv := 1) (c := 1) le_rfl (by norm_num)
          nonvacGradU nonvacGradV),
    isPartialGradDiversity_nonvac, isPerSampleUSmooth_nonvac,
    fun i ↦ (((isPartialSmooth_nonvacF.continuous_gradU i).comp continuous_fst).add
      (hcr.comp continuous_snd)).stronglyMeasurable,
    fun i ↦ (((isPartialSmooth_nonvacF.continuous_gradV i).comp continuous_fst).add
      (hcr.comp continuous_snd)).stronglyMeasurable,
    measurable_radXi 2, map_radXi 2, iIndepFun_radXi 2, nonneg_avgObj_nonvacF,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨one_pos, one_pos, one_pos⟩,
    by rw [hlam]; norm_num, ⟨by omega, by omega, by omega, by norm_num, by norm_num, by norm_num⟩,
    fun _ _ ↦ rfl, by rw [hlam]; norm_num, by norm_num, by rw [hlam]; norm_num,
    by rw [hlam, hsqrt]; norm_num⟩

end NonVacuity

section RademacherCounterexample

private def ceF (_ : Fin 2) (u v : ℝ) : ℝ := u ^ 2 / 2 + v ^ 2 / 2
private def ceGradU (_ : Fin 2) (u _ : ℝ) : ℝ := u
private def ceGradV (_ : Fin 2) (_ v : ℝ) : ℝ := v
private def ceStocGradU (_ : Fin 2) (u _ : ℝ) (b : Bool) : ℝ := u + rad b
private def ceStocGradV (_ : Fin 2) (_ v : ℝ) (_ : Bool) : ℝ := v
private def ceW : Matrix (Fin 2) (Fin 2) ℝ := Optimization.twoNodeGossip (1 / 2)

private def ceU (useSAM : Bool) (ρ ηu ηv : ℝ) :=
  dfedU useSAM ρ ηu ηv 1 1 ceW ceStocGradU ceStocGradV (fun _ ↦ 0) (fun _ ↦ 0) (radXi 2)
private def ceV (useSAM : Bool) (ρ ηu ηv : ℝ) :=
  dfedV useSAM ρ ηu ηv 1 1 ceW ceStocGradU ceStocGradV (fun _ ↦ 0) (fun _ ↦ 0) (radXi 2)
private def ceUBar (useSAM : Bool) (ρ ηu ηv : ℝ) :=
  dfedUBar useSAM ρ ηu ηv 1 1 ceW ceStocGradU ceStocGradV (fun _ ↦ 0) (fun _ ↦ 0) (radXi 2)

private lemma isPartialSmooth_ceF : IsPartialSmooth 1 1 0 0 ceF ceGradU ceGradV := by
  rw [isPartialSmooth_iff]
  refine ⟨zero_le_one, zero_le_one, le_rfl, le_rfl, ?_, ?_, fun _ _ _ _ ↦ by simp [ceGradU],
    fun _ _ _ _ ↦ by simp [ceGradV]⟩
  · intro _ v; refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) (fun _ _ ↦ by simp [ceGradU])
    simpa [ceGradU, ceF] using
      (((hasDerivAt_pow 2 x).div_const 2).add_const (v ^ 2 / 2)).congr_deriv (by norm_num)
  · intro _ u; refine hasLipschitzGrad_real zero_le_one (fun x ↦ ?_) (fun _ _ ↦ by simp [ceGradV])
    change HasDerivAt (fun t ↦ ceF _ u t) (ceGradV _ u x) x
    simpa [ceGradV, ceF] using
      (((hasDerivAt_pow 2 x).div_const 2).const_add (u ^ 2 / 2)).congr_deriv (by norm_num)

private lemma isPartialGradDiversity_ce {δ : ℝ} (hδ : 0 ≤ δ) :
    IsPartialGradDiversity δ ceGradU := by
  rw [isPartialGradDiversity_iff]; refine ⟨hδ, fun u v ↦ ?_⟩
  have havg : ∀ x : ℝ, avgGradU ceGradU x v = x := fun x ↦ by simp [avgGradU_apply, ceGradU]
  simp_rw [havg]; simp [ceGradU, sq_nonneg δ]

private lemma isPerSampleUSmooth_ce : IsPerSampleUSmooth 1 ceStocGradU := by
  rw [isPerSampleUSmooth_iff]; exact ⟨zero_le_one, fun _ _ _ _ _ ↦ by simp [ceStocGradU]⟩

private lemma isBoundedStocGradVar_ce {σv : ℝ} (hσv : 0 ≤ σv) :
    IsBoundedStocGradVar 1 σv ceGradU ceGradV ceStocGradU ceStocGradV (fun _ ↦ bernoulliHalf) :=
  (show (fun i u v b ↦ ceGradV i u v + 0 * rad b) = ceStocGradV by
    funext _ _ v _; simp [ceGradV, ceStocGradV]) ▸
    isBoundedStocGradVar_rad (σu := 1) (σv := σv) (c := 0) le_rfl (abs_zero.trans_le hσv)
      ceGradU ceGradV

private lemma stronglyMeasurable_ceStocU (i : Fin 2) :
    StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ ceStocGradU i p.1.1 p.1.2 p.2) :=
  (continuous_fst.fst.add ((continuous_of_discreteTopology (f := rad)).comp
    continuous_snd)).stronglyMeasurable

private lemma stronglyMeasurable_ceStocV (i : Fin 2) :
    StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ ceStocGradV i p.1.1 p.1.2 p.2) :=
  continuous_fst.snd.stronglyMeasurable

private lemma ce_dfedV_eq_zero (useSAM : Bool) (ρ ηu ηv : ℝ) (t : ℕ) (i : Fin 2)
    (ω : (ℕ × Bool × ℕ × Fin 2) → Bool) : ceV useSAM ρ ηu ηv t i ω = 0 := by
  dsimp only [ceV]; induction t generalizing i with
  | zero => rw [dfedV_zero]
  | succ t ih => rw [dfedV_succ, dfedVLocal_succ, dfedVLocal_zero, ih]; simp [ceStocGradV]

private lemma ce_rad_integral (idx : ℕ × Bool × ℕ × Fin 2) :
    ∫ ω, rad (radXi 2 idx ω) ∂(radP 2) = 0 := by
  have := isProbabilityMeasure_radP 2; rw [← integral_map (measurable_radXi 2 idx).aemeasurable
    measurable_rad.aestronglyMeasurable, map_radXi, integral_bernoulliHalf]; norm_num [rad]

private lemma ce_step_sq_bounds {η a s : ℝ} (hη : 0 < η) :
    (a - s) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * s ^ 2 ∧
    (1 - η) * a ^ 2 - η⁻¹ * s ^ 2 ≤ (a - s) ^ 2 := by
  have h1 : (1 + η) * a ^ 2 + (1 + 1 / η) * s ^ 2 - (a - s) ^ 2 = (η * a + s) ^ 2 / η := by
    field_simp [hη.ne']; ring
  have h2 : (a - s) ^ 2 - ((1 - η) * a ^ 2 - η⁻¹ * s ^ 2) = (η * a - s) ^ 2 / η + s ^ 2 := by
    field_simp [hη.ne']; ring
  exact ⟨by linarith [div_nonneg (sq_nonneg (η * a + s)) hη.le],
    by linarith [div_nonneg (sq_nonneg (η * a - s)) hη.le, sq_nonneg s]⟩

private lemma ce_uBar_step (useSAM : Bool) (ρ ηu ηv : ℝ) (t : ℕ)
    (ω : (ℕ × Bool × ℕ × Fin 2) → Bool) :
    let R := (ηu / 2) * (rad (radXi 2 (t, true, 0, 0) ω) + rad (radXi 2 (t, true, 0, 1) ω))
    let S := if useSAM then (ηu / 2) *
      (samPerturb ρ (ceU true ρ ηu ηv t 0 ω + rad (radXi 2 (t, true, 0, 0) ω)) +
       samPerturb ρ (ceU true ρ ηu ηv t 1 ω + rad (radXi 2 (t, true, 0, 1) ω))) else 0
    ceUBar useSAM ρ ηu ηv (t + 1) ω = (1 - ηu) * ceUBar useSAM ρ ηu ηv t ω - R - S := by
  intro R S
  have hW := isPaperGossipMatrix_twoNodeGossip (lam2 := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only [ceUBar, ceU, ceW]; rw [dfedUBar_succ hW, Fin.sum_univ_two]
  simp_rw [dfedULocal_succ, dfedULocal_zero]
  rw [show dfedUBar useSAM ρ ηu ηv 1 1 (Optimization.twoNodeGossip (1 / 2)) ceStocGradU
      ceStocGradV (fun _ ↦ 0) (fun _ ↦ 0) (radXi 2) t ω =
      (2 : ℝ)⁻¹ * (ceU useSAM ρ ηu ηv t 0 ω + ceU useSAM ρ ηu ηv t 1 ω) by
    rw [dfedUBar_def, Fin.sum_univ_two, Nat.cast_ofNat, smul_eq_mul]; rfl, Nat.cast_ofNat]
  cases useSAM
  · simp only [uLocalStep_false, ceStocGradU, smul_eq_mul, S, Bool.false_eq_true, ↓reduceIte, R]
    dsimp only [ceU, ceW]; ring
  · simp only [uLocalStep_true, ceStocGradU, smul_eq_mul, S, ↓reduceIte, R]
    dsimp only [ceU, ceW]; ring

private lemma ce_lower_bound (useSAM : Bool) {K : ℕ} (hK : 200 ≤ K) :
    let T := K * K; let ηu := 1 / (12 * (K : ℝ)); let ηv := 1 / (40 * (K : ℝ))
    let ρ := if useSAM then 1 / (K : ℝ) else 0
    1 / (576 * (K : ℝ)) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
      ‖avgGradU ceGradU (ceUBar useSAM ρ ηu ηv t ω) (fun j ↦ ceV useSAM ρ ηu ηv (t + 1) j ω)‖
        ^ 2 ∂(radP 2) := by
  intro T ηu ηv ρ
  have := isProbabilityMeasure_radP 2; have := isProbabilityMeasure_bernoulliHalf
  obtain ⟨hK_pos, hK_ge⟩ : (0 : ℝ) < K ∧ (200 : ℝ) ≤ K := ⟨by positivity, by exact_mod_cast hK⟩
  have hηu_pos : 0 < ηu := by positivity
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; split_ifs <;> positivity
  have hηu_le : ηu ≤ 1 / 2400 := by
    dsimp only [ηu]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ_le : ρ ≤ 12 * ηu := by
    dsimp only [ρ, ηu]; split_ifs <;> [exact le_of_eq (by field_simp [hK_pos.ne']); positivity]
  let U : ℕ → ((ℕ × Bool × ℕ × Fin 2) → Bool) → ℝ := ceUBar useSAM ρ ηu ηv
  let R : ℕ → ((ℕ × Bool × ℕ × Fin 2) → Bool) → ℝ := fun t ω ↦
    (ηu / 2) * (rad (radXi 2 (t, true, 0, 0) ω) + rad (radXi 2 (t, true, 0, 1) ω))
  let S : ℕ → ((ℕ × Bool × ℕ × Fin 2) → Bool) → ℝ := fun t ω ↦ if useSAM then (ηu / 2) *
    (samPerturb ρ (ceU true ρ ηu ηv t 0 ω + rad (radXi 2 (t, true, 0, 0) ω)) +
     samPerturb ρ (ceU true ρ ηu ηv t 1 ω + rad (radXi 2 (t, true, 0, 1) ω))) else 0
  have hrad_mem : ∀ idx, MemLp (fun ω ↦ rad (radXi 2 idx ω)) 2 (radP 2) := fun idx ↦
    MemLp.of_bound (measurable_rad.comp (measurable_radXi 2 idx)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simp [abs_rad])
  have hU_L2 : ∀ t, MemLp (U t) 2 (radP 2) := fun t ↦
    dfedUBar_memLp (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := 1) (Kv := 1)
      (W := ceW) isPartialSmooth_ceF (isBoundedStocGradVar_ce le_rfl)
      (fun _ ↦ isPerSampleUSmooth_ce) stronglyMeasurable_ceStocU stronglyMeasurable_ceStocV
      (fun _ ↦ 0) (fun _ ↦ 0) (measurable_radXi 2) (map_radXi 2) (iIndepFun_radXi 2) t
  have hR_L2 : ∀ t, MemLp (R t) 2 (radP 2) := fun t ↦
    ((hrad_mem (t, true, 0, 0)).add (hrad_mem (t, true, 0, 1))).const_mul (ηu / 2)
  have hS_bd : ∀ t ω, |S t ω| ≤ ηu * ρ := fun t ω ↦ by
    dsimp only [S]; split_ifs
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      have htri : ∀ x y : ℝ, |samPerturb ρ x + samPerturb ρ y| ≤ 2 * ρ := fun x y ↦ by
        have hx := norm_samPerturb_le hρ_nn x; have hy := norm_samPerturb_le hρ_nn y
        rw [Real.norm_eq_abs] at hx hy; linarith [abs_add_le (samPerturb ρ x) (samPerturb ρ y)]
      exact (mul_le_mul_of_nonneg_left (htri _ _) (by positivity)).trans_eq (by ring)
    · rw [abs_zero]; exact mul_nonneg hηu_pos.le hρ_nn
  have hS_L2 : ∀ t, MemLp (S t) 2 (radP 2) := fun t ↦ by
    have hS_sm : StronglyMeasurable (S t) := by
      dsimp only [S]; split_ifs
      · have hu : ∀ i, StronglyMeasurable (ceU true ρ ηu ηv t i) := fun i ↦
          stronglyMeasurable_of_blockSigma (measurable_radXi 2) ((dfedRound_stronglyMeasurable
            (useSAM := true) (ρ := ρ) (ηu := ηu) (ηv := ηv) (Ku := 1) (Kv := 1) (W := ceW)
            stronglyMeasurable_ceStocU stronglyMeasurable_ceStocV
            (fun _ ↦ 0) (fun _ ↦ 0) (radXi 2) t).1 i)
        have hr : ∀ i : Fin 2, StronglyMeasurable (fun ω ↦ rad (radXi 2 (t, true, 0, i) ω)) :=
          fun i ↦ (measurable_rad.comp (measurable_radXi 2 (t, true, 0, i))).stronglyMeasurable
        exact ((stronglyMeasurable_samPerturb ((hu 0).add (hr 0)) ρ).add
          (stronglyMeasurable_samPerturb ((hu 1).add (hr 1)) ρ)).const_mul (ηu / 2)
      · exact stronglyMeasurable_const
    exact MemLp.of_bound hS_sm.aestronglyMeasurable (ηu * ρ)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hS_bd t ω)
  have hsq_int : ∀ {f : ((ℕ × Bool × ℕ × Fin 2) → Bool) → ℝ},
      MemLp f 2 (radP 2) → Integrable (fun ω ↦ f ω ^ 2) (radP 2) := fun {f} hf ↦
    (hf.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun _ ↦ by
      simp [Real.norm_eq_abs])
  have hS_int : ∀ t, ∫ ω, (S t ω) ^ 2 ∂(radP 2) ≤ 144 * ηu ^ 4 := fun t ↦ by
    have hm : ∫ ω, (S t ω) ^ 2 ∂(radP 2) ≤ (ηu * ρ) ^ 2 := by
      simpa using integral_mono (hsq_int (hS_L2 t)) (integrable_const ((ηu * ρ) ^ 2)) fun ω ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (S t ω)) (hS_bd t ω) 2
    have := mul_le_mul_of_nonneg_left hρ_le hηu_pos.le; nlinarith [mul_nonneg hηu_pos.le hρ_nn]
  have hUR_zero : ∀ t, ∫ ω, U t ω * R t ω ∂(radP 2) = 0 := fun t ↦ by
    let idxSet : Set (ℕ × Bool × ℕ × Fin 2) := {(t, true, 0, 0), (t, true, 0, 1)}
    have hdisj : Disjoint (beforeRound 2 t) idxSet := Set.disjoint_left.mpr fun idx h1 h2 ↦ by
      rw [beforeRound_def] at h1; rcases h2 with rfl | rfl <;> simp at h1
    have hU_blk : Measurable[blockSigma (radXi 2) (beforeRound 2 t)] (U t) :=
      (dfedUBar_stronglyMeasurable (useSAM := useSAM) (ρ := ρ) (ηu := ηu) (ηv := ηv)
        (Ku := 1) (Kv := 1) (W := ceW) stronglyMeasurable_ceStocU stronglyMeasurable_ceStocV
        (fun _ ↦ 0) (fun _ ↦ 0) (radXi 2) t).measurable
    have hR_blk : Measurable[blockSigma (radXi 2) idxSet] (R t) :=
      ((measurable_rad.comp (measurable_blockSigma_of_mem (by simp [idxSet]))).add
        (measurable_rad.comp (measurable_blockSigma_of_mem (by simp [idxSet])))).const_mul _
    have hind : IndepFun (U t) (R t) (radP 2) :=
      indepFun_of_blockSigma (measurable_radXi 2) (iIndepFun_radXi 2) hdisj hU_blk hR_blk
    have hR_int : ∫ ω, R t ω ∂(radP 2) = 0 := by
      dsimp only [R]; rw [integral_const_mul, integral_add
        ((hrad_mem _).integrable one_le_two) ((hrad_mem _).integrable one_le_two),
        ce_rad_integral, ce_rad_integral]; norm_num
    rw [show (fun ω ↦ U t ω * R t ω) = U t * R t from rfl, hind.integral_mul_eq_mul_integral
      (hU_L2 t).aestronglyMeasurable (hR_L2 t).aestronglyMeasurable, hR_int, mul_zero]
  have hR_sq : ∀ t, ∫ ω, (R t ω) ^ 2 ∂(radP 2) = ηu ^ 2 / 2 := fun t ↦ by
    let X0 := rad ∘ radXi 2 (t, true, 0, 0); let X1 := rad ∘ radXi 2 (t, true, 0, 1)
    have hprod_int : ∫ ω, X0 ω * X1 ω ∂(radP 2) = 0 := by
      have hind := ((iIndepFun_radXi 2).indepFun (by intro h; simp at h :
        (t, true, 0, (0 : Fin 2)) ≠ (t, true, 0, 1))).comp measurable_rad measurable_rad
      rw [show (fun ω ↦ X0 ω * X1 ω) = X0 * X1 from rfl, hind.integral_mul_eq_mul_integral
        (hrad_mem _).aestronglyMeasurable (hrad_mem _).aestronglyMeasurable]
      dsimp only [X0, X1, Function.comp_apply]; rw [ce_rad_integral, ce_rad_integral, mul_zero]
    have hpt : (fun ω ↦ (R t ω) ^ 2) = fun ω ↦ (ηu ^ 2 / 4) * (2 + 2 * (X0 ω * X1 ω)) := by
      ext ω; dsimp only [R, X0, X1, Function.comp_apply]; linear_combination (ηu ^ 2 / 4) *
        (rad_sq (radXi 2 (t, true, 0, 0) ω) + rad_sq (radXi 2 (t, true, 0, 1) ω))
    have hint_prod : Integrable (fun ω ↦ 2 * (X0 ω * X1 ω)) (radP 2) :=
      ((hrad_mem _).integrable_mul (hrad_mem _)).const_mul 2
    rw [hpt, integral_const_mul, integral_add (integrable_const _) hint_prod, integral_const,
      probReal_univ, one_smul, integral_const_mul, hprod_int]; ring
  let x : ℕ → ℝ := fun t ↦ ∫ ω, (U t ω) ^ 2 ∂(radP 2)
  have hx0 : x 0 = 0 := by simp [x, U, ceUBar, dfedUBar_def, dfedU_zero]
  have hA_sq : ∀ t, ∫ ω, ((1 - ηu) * U t ω - R t ω) ^ 2 ∂(radP 2) =
      (1 - ηu) ^ 2 * x t + ηu ^ 2 / 2 := fun t ↦ by
    have h1 := (hsq_int (hU_L2 t)).const_mul ((1 - ηu) ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * (1 - ηu) * (U t ω * R t ω)) (radP 2) :=
      ((hU_L2 t).integrable_mul (hR_L2 t)).const_mul (2 * (1 - ηu))
    have hi1 := integral_add (h1.sub h2) (hsq_int (hR_L2 t)); have hi2 := integral_sub h1 h2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2
    rw [show (fun ω ↦ ((1 - ηu) * U t ω - R t ω) ^ 2) = fun ω ↦ (1 - ηu) ^ 2 * (U t ω) ^ 2 -
        2 * (1 - ηu) * (U t ω * R t ω) + (R t ω) ^ 2 from funext fun _ ↦ by ring,
      hi1, hi2, integral_const_mul, integral_const_mul, hUR_zero, hR_sq]; dsimp only [x]; ring
  have hA_L2 : ∀ t, MemLp (fun ω ↦ (1 - ηu) * U t ω - R t ω) 2 (radP 2) := fun t ↦
    ((hU_L2 t).const_mul (1 - ηu)).sub (hR_L2 t)
  have hx_up : ∀ t, x (t + 1) ≤ (1 - ηu) * x t + ηu ^ 2 := fun t ↦ by
    have h1 := (hsq_int (hA_L2 t)).const_mul (1 + ηu)
    have h2 := (hsq_int (hS_L2 t)).const_mul (1 + 1 / ηu)
    have hm := integral_mono (hsq_int (hU_L2 (t + 1))) (h1.add h2) fun ω ↦ by
      dsimp only [U]; rw [ce_uBar_step]; exact (ce_step_sq_bounds hηu_pos).1
    have hi := integral_add h1 h2; dsimp only [Pi.add_apply] at hm hi
    rw [hi, integral_const_mul, integral_const_mul, hA_sq] at hm
    have ht1 : (1 + ηu) * (1 - ηu) ^ 2 * x t ≤ (1 - ηu) * x t := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ηu, mul_nonneg (sq_nonneg ηu) (by linarith : 0 ≤ 1 - ηu)])
      (integral_nonneg fun _ ↦ sq_nonneg _)
    have ht2 : (1 + ηu) * (ηu ^ 2 / 2) ≤ (3 / 4 : ℝ) * ηu ^ 2 := by nlinarith
    have ht3 : (1 + 1 / ηu) * ∫ ω, (S t ω) ^ 2 ∂(radP 2) ≤ (1 / 4 : ℝ) * ηu ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hS_int t) (by positivity : 0 ≤ 1 + 1 / ηu)
      have heq : (1 + 1 / ηu) * (144 * ηu ^ 4) = (144 * ηu ^ 2 + 144 * ηu) * ηu ^ 2 := by
        field_simp [hηu_pos.ne']
      linarith [mul_nonneg (by nlinarith : 0 ≤ 1 / 4 - (144 * ηu ^ 2 + 144 * ηu)) (sq_nonneg ηu)]
    dsimp only [x] at hm ⊢; linarith
  have hx_le : ∀ t, x t ≤ ηu := Nat.rec (by rw [hx0]; exact hηu_pos.le) fun t ih ↦ by
    linarith [hx_up t, mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - ηu)]
  have hx_lo : ∀ t, (1 - 3 * ηu) * x t + ηu ^ 2 / 8 ≤ x (t + 1) := fun t ↦ by
    have h1 := (hsq_int (hA_L2 t)).const_mul (1 - ηu)
    have h2 := (hsq_int (hS_L2 t)).const_mul ηu⁻¹
    have hm := integral_mono (h1.sub h2) (hsq_int (hU_L2 (t + 1))) fun ω ↦ by
      dsimp only [U]; rw [ce_uBar_step]; exact (ce_step_sq_bounds hηu_pos).2
    have hi := integral_sub h1 h2; dsimp only [Pi.sub_apply] at hm hi
    rw [hi, integral_const_mul, integral_const_mul, hA_sq] at hm
    have hS_div : ηu⁻¹ * ∫ ω, (S t ω) ^ 2 ∂(radP 2) ≤ (1 / 8 : ℝ) * ηu ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hS_int t) (by positivity : 0 ≤ ηu⁻¹)
      have heq : ηu⁻¹ * (144 * ηu ^ 4) = (144 * ηu) * ηu ^ 2 := by field_simp [hηu_pos.ne']
      linarith [mul_nonneg (by nlinarith : 0 ≤ 1 / 8 - 144 * ηu) (sq_nonneg ηu)]
    have ht1 : (1 - 3 * ηu) * x t ≤ (1 - ηu) * (1 - ηu) ^ 2 * x t := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ηu, mul_nonneg (sq_nonneg ηu) (by linarith : 0 ≤ 3 - ηu)])
      (integral_nonneg fun _ ↦ sq_nonneg _)
    have ht2 : (1 / 4 : ℝ) * ηu ^ 2 ≤ (1 - ηu) * (ηu ^ 2 / 2) := by nlinarith [sq_nonneg ηu]
    dsimp only [x] at hm ⊢; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ show
      x t - x (t + 1) + ηu ^ 2 / 8 ≤ 3 * ηu * x t by linarith [hx_lo t]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' x T, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, hx0, zero_sub] at hsum
  have hTη : (T : ℝ) * (ηu ^ 2 / 8) = 1 / 1152 := by
    dsimp only [T, ηu]; push_cast; field_simp [hK_pos.ne']; norm_num
  have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, x t =
      (4 / (K : ℝ)) * (3 * ηu * ∑ t ∈ Finset.range T, x t) := by
    dsimp only [T, ηu]; push_cast; field_simp [hK_pos.ne']; ring
  have hfinal : 1 / (576 * (K : ℝ)) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, x t := by
    have hlow : 1 / 2304 ≤ 3 * ηu * ∑ t ∈ Finset.range T, x t := by
      linarith [(hx_le T).trans hηu_le]
    rw [hdiv]; exact (mul_le_mul_of_nonneg_left hlow (by positivity)).trans_eq'
      (by field_simp [hK_pos.ne']; norm_num)
  refine hfinal.trans_eq (congr_arg ((T : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦
    (integral_congr_ae (Eventually.of_forall fun _ ↦
      by simp [U, avgGradU_apply, ceGradU, Real.norm_eq_abs, sq_abs])).symm))

end RademacherCounterexample

section Disproofs

private lemma exists_large_nat (C : ℝ) : ∃ K : ℕ, 200 ≤ K ∧ 10000 * C ≤ (K : ℝ) :=
  ⟨max 200 (Nat.ceil (10000 * C)), le_max_left _ _,
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 200 (Nat.ceil (10000 * C)))⟩

private lemma ce_bundle_valid (useSAM : Bool) {C : ℝ} (hC : 0 < C) {K : ℕ}
    (hK : 200 ≤ K) (hKC : 10000 * C ≤ (K : ℝ)) :
    let T := K * K; let ρ := if useSAM then 1 / (K : ℝ) else 0
    let ηu := 1 / (12 * (K : ℝ)); let ηv := 1 / (40 * (K : ℝ))
    (0 : ℝ) < K ∧ 1 ≤ T ∧ Real.sqrt T = (K : ℝ) ∧ spectralMixingParam ceW = 1 / 2 ∧
    (∀ u v, (0 : ℝ) ≤ avgObj ceF u v) ∧ ηu = 1 / (12 * 1 * ((1 : ℕ) : ℝ) * Real.sqrt T) ∧
    ηv = 1 / (40 * 1 * ((1 : ℕ) : ℝ) * Real.sqrt T) ∧
    48 * ((1 : ℕ) : ℝ) * 1 * ηu ≤ 1 - spectralMixingParam ceW ∧ 40 * ((1 : ℕ) : ℝ) * 1 * ηv ≤ 1 ∧
    576 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (0 : ℝ) ^ 2 * ηu * ηv ≤
      (1 - spectralMixingParam ceW) ^ 2 ∧
    1 ≤ (1 - spectralMixingParam ceW) * Real.sqrt T ∧ spectralMixingParam ceW < 1 ∧
    1 / (576 * (K : ℝ)) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ((1 / (1 : ℝ)) * ∫ ω, ‖avgGradU ceGradU (ceUBar useSAM ρ ηu ηv t ω)
          (fun j ↦ ceV useSAM ρ ηu ηv (t + 1) j ω)‖ ^ 2 ∂(radP 2) +
       (1 / (1 : ℝ)) * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∫ ω, ‖ceGradV i (ceU useSAM ρ ηu ηv t i ω)
          (ceV useSAM ρ ηu ηv t i ω)‖ ^ 2 ∂(radP 2))) ∧
    C * (2 / (K : ℝ) ^ 3 + 5 / (K : ℝ) ^ 2 + 8 / (K : ℝ) ^ 4) < 1 / (576 * (K : ℝ)) ∧
    C * (2 / (K : ℝ) ^ 3 + 4 / (K : ℝ) ^ 2 + 4 / (K : ℝ) ^ 4) ≤
      C * (2 / (K : ℝ) ^ 3 + 5 / (K : ℝ) ^ 2 + 8 / (K : ℝ) ^ 4) := by
  intro T ρ ηu ηv
  obtain ⟨hK_pos, hK_ge⟩ : (0 : ℝ) < K ∧ (200 : ℝ) ≤ K := ⟨by positivity, by exact_mod_cast hK⟩
  have hsqrt : Real.sqrt T = (K : ℝ) := by
    rw [show (T : ℝ) = (K : ℝ) ^ 2 by dsimp only [T]; push_cast; ring, Real.sqrt_sq hK_pos.le]
  have hlam : spectralMixingParam ceW = 1 / 2 :=
    spectralMixingParam_twoNodeGossip (by norm_num) (by norm_num)
  have hF0 : ∀ (u : ℝ) (v : Fin 2 → ℝ), (0 : ℝ) ≤ avgObj ceF u v := fun u v ↦ by
    rw [avgObj_apply, Fin.sum_univ_two]; simp only [ceF]; positivity
  refine ⟨hK_pos, by dsimp only [T]; nlinarith, hsqrt, hlam, hF0, by rw [hsqrt]; push_cast; ring,
    by rw [hsqrt]; push_cast; ring, ?_, ?_, by rw [hlam]; norm_num, by rw [hlam, hsqrt]; linarith,
    by rw [hlam]; norm_num, ?_, ?_, mul_le_mul_of_nonneg_left (by gcongr <;> norm_num) hC.le⟩
  · rw [hlam, show 48 * ((1 : ℕ) : ℝ) * 1 * ηu = 4 / (K : ℝ) by
      dsimp only [ηu]; push_cast; field_simp [hK_pos.ne']; ring, div_le_iff₀ hK_pos]; linarith
  · rw [show 40 * ((1 : ℕ) : ℝ) * 1 * ηv = 1 / (K : ℝ) by
      dsimp only [ηv]; push_cast; field_simp [hK_pos.ne'], div_le_one hK_pos]; linarith
  · refine (ce_lower_bound useSAM hK).trans_eq (congr_arg ((T : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun t _ ↦ ?_))
    dsimp only [ρ, ηu, ηv]; simp only [ceGradV, ce_dfedV_eq_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), integral_zero, Finset.sum_const_zero, mul_zero, add_zero,
      div_one, one_mul]
  · have : 2 / (K : ℝ) ^ 3 ≤ 2 / (K : ℝ) ^ 2 := by gcongr <;> linarith
    have : 8 / (K : ℝ) ^ 4 ≤ 8 / (K : ℝ) ^ 2 := by gcongr <;> linarith
    have h3 : 2 / (K : ℝ) ^ 2 + 5 / (K : ℝ) ^ 2 + 8 / (K : ℝ) ^ 2 = 15 / (K : ℝ) ^ 2 := by ring
    have hs := mul_le_mul (by linarith : C ≤ (K : ℝ) / 10000) (by linarith : 2 / (K : ℝ) ^ 3 +
      5 / (K : ℝ) ^ 2 + 8 / (K : ℝ) ^ 4 ≤ 15 / (K : ℝ) ^ 2) (by positivity) (by positivity)
    have : 15 / (10000 * (K : ℝ)) < 1 / (576 * (K : ℝ)) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    linarith [show (K : ℝ) / 10000 * (15 / (K : ℝ) ^ 2) = 15 / (10000 * (K : ℝ)) by
      field_simp [hK_pos.ne']]

/-- Counterexample refuting the literal DFedAlt convergence rate (`\label{th:conver_alt1}`,
`content/06_theory.tex:78`) for ALL `C > 0`, even under consensus
initialization, per-sample smoothness, and the repaired stepsize/horizon conditions, due to the
omitted `Θ(σ_u² / (L_u K_u √T))` variance floor. -/
theorem not_literal_theorem1_conver_alt :
    ∀ C : ℝ, 0 < C → ∃ (m : ℕ) (hm : 0 < m) (ρ ηu ηv : ℝ) (Ku Kv T : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) (Lu Lv Luv Lvu σu σv δ FStar : ℝ)
      (F gradU gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU stocGradV : (i : Fin m) → ℝ → ℝ → Bool → ℝ)
      (P : Measure ((ℕ × Bool × ℕ × Fin m) → Bool)) (μ : (i : Fin m) → Measure Bool)
      (u0 : Fin m → ℝ) (v0 : (i : Fin m) → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → ((ℕ × Bool × ℕ × Fin m) → Bool) → Bool),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧ IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧ IsPerSampleUSmooth Lu stocGradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧ iIndepFun ξ P ∧
      (∀ u v, FStar ≤ avgObj F u v) ∧ (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧ (1 ≤ Ku ∧ 1 ≤ Kv ∧ 1 ≤ T ∧ 0 < ηu ∧ 0 < ηv) ∧
      ηu = 1 / (12 * Lu * (Ku : ℝ) * Real.sqrt T) ∧
      ηv = 1 / (40 * Lv * (Kv : ℝ) * Real.sqrt T) ∧
      48 * (Ku : ℝ) * Lu * ηu ≤ 1 - spectralMixingParam W ∧ 40 * (Kv : ℝ) * Lv * ηv ≤ 1 ∧
      576 * (Ku : ℝ) * (Kv : ℝ) * Lvu ^ 2 * ηu * ηv ≤ (1 - spectralMixingParam W) ^ 2 ∧
      1 ≤ (1 - spectralMixingParam W) * Real.sqrt T ∧ (∀ i j : Fin m, u0 i = u0 j) ∧
      spectralMixingParam W < 1 ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((1 / Lu) * ∫ ω, ‖avgGradU gradU
          (dfedUBar false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω) (fun j ↦
          dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P +
          (1 / Lv) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
          (dfedU false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedV false ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P)) ≤
        C * ((avgObj F (u0 ⟨0, hm⟩) v0 - FStar) / Real.sqrt T +
          (σv ^ 2 * (Lv + 1) / Lv ^ 2 + Lvu ^ 2 * (σu ^ 2 + δ ^ 2) / Lu ^ 2) / Real.sqrt T +
          (σu ^ 2 + δ ^ 2) / (Lu * (T : ℝ) * (1 - spectralMixingParam W) ^ 2))) := by
  intro C hC; obtain ⟨K, hK, hKC⟩ := exists_large_nat C
  obtain ⟨hK_pos, hT_pos, hsqrt, hlam, hF0, hηu, hηv, h48, h40, h576, hT1, hlam1, hLHS, hRHS_lt,
    hcmp⟩ := ce_bundle_valid false hC hK hKC
  refine ⟨2, by omega, 0, 1 / (12 * (K : ℝ)), 1 / (40 * (K : ℝ)), 1, 1, K * K, ⊤, ceW, 1, 1, 0,
    0, 1, 1 / (K : ℝ), 1 / (K : ℝ), 0, ceF, ceGradU, ceGradV, ceStocGradU, ceStocGradV, radP 2,
    (fun _ ↦ bernoulliHalf), (fun _ ↦ 0), (fun _ ↦ 0), radXi 2, inferInstance,
    isProbabilityMeasure_radP 2, fun _ ↦ isProbabilityMeasure_bernoulliHalf,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_ceF,
    isBoundedStocGradVar_ce (by positivity), isPartialGradDiversity_ce (by positivity),
    isPerSampleUSmooth_ce, stronglyMeasurable_ceStocU, stronglyMeasurable_ceStocV,
    measurable_radXi 2, map_radXi 2, iIndepFun_radXi 2, hF0, ⟨one_pos, one_pos, le_rfl, le_rfl⟩,
    ⟨one_pos, by positivity, by positivity⟩,
    ⟨le_rfl, le_rfl, hT_pos, by positivity, by positivity⟩,
    hηu, hηv, h48, h40, h576, hT1, fun _ _ ↦ rfl, hlam1, ?_⟩
  intro hle; simp only [Nat.cast_ofNat] at hle; dsimp only [ceUBar, ceV, ceU] at hLHS
  simp only [Bool.false_eq_true, ↓reduceIte] at hLHS
  have hK2 : ((K * K : ℕ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; ring
  rw [hK2] at hLHS; rw [hsqrt, hK2, hlam, show avgObj ceF (0 : ℝ) (fun _ ↦ 0) = 0 by
    simp [avgObj_apply, ceF]] at hle
  rw [show ((0 - 0) / (K : ℝ) + ((1 / (K : ℝ)) ^ 2 * (1 + 1) / 1 ^ 2 + 0 ^ 2 * (1 ^ 2 +
      (1 / (K : ℝ)) ^ 2) / 1 ^ 2) / (K : ℝ) + (1 ^ 2 + (1 / (K : ℝ)) ^ 2) /
      (1 * (K : ℝ) ^ 2 * (1 - 1 / 2) ^ 2)) = 2 / (K : ℝ) ^ 3 + 4 / (K : ℝ) ^ 2 +
      4 / (K : ℝ) ^ 4 by field_simp [hK_pos.ne']; ring] at hle; linarith

/-- Counterexample refuting the literal DFedSalt convergence rate (`\label{th:conver_salt1}`,
`content/06_theory.tex:109`) for ALL `C > 0`, even under consensus
initialization, `IsPerSampleUSmooth`, `ρ = 1 / √T`, and the repaired stepsize/horizon conditions,
due to the omitted `Θ(σ_u² / (L_u K_u √T))` variance floor. -/
theorem not_literal_theorem2_conver_salt :
    ∀ C : ℝ, 0 < C → ∃ (m : ℕ) (hm : 0 < m) (ρ ηu ηv : ℝ) (Ku Kv T : ℕ)
      (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) (Lu Lv Luv Lvu σu σv δ FStar : ℝ)
      (F gradU gradV : (i : Fin m) → ℝ → ℝ → ℝ)
      (stocGradU stocGradV : (i : Fin m) → ℝ → ℝ → Bool → ℝ)
      (P : Measure ((ℕ × Bool × ℕ × Fin m) → Bool)) (μ : (i : Fin m) → Measure Bool)
      (u0 : Fin m → ℝ) (v0 : (i : Fin m) → ℝ)
      (ξ : (ℕ × Bool × ℕ × Fin m) → ((ℕ × Bool × ℕ × Fin m) → Bool) → Bool),
      NeZero m ∧ IsProbabilityMeasure P ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      IsPaperGossipMatrix G W ∧ IsPartialSmooth Lu Lv Luv Lvu F gradU gradV ∧
      IsBoundedStocGradVar σu σv gradU gradV stocGradU stocGradV μ ∧
      IsPartialGradDiversity δ gradU ∧ IsPerSampleUSmooth Lu stocGradU ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ stocGradU i p.1.1 p.1.2 p.2)) ∧
      (∀ i, StronglyMeasurable (fun p : (ℝ × ℝ) × Bool ↦ stocGradV i p.1.1 p.1.2 p.2)) ∧
      (∀ idx, Measurable (ξ idx)) ∧ (∀ idx, P.map (ξ idx) = μ idx.2.2.2) ∧ iIndepFun ξ P ∧
      (∀ u v, FStar ≤ avgObj F u v) ∧ (0 < Lu ∧ 0 < Lv ∧ 0 ≤ Luv ∧ 0 ≤ Lvu) ∧
      (0 < σu ∧ 0 < σv ∧ 0 < δ) ∧ (1 ≤ Ku ∧ 1 ≤ Kv ∧ 1 ≤ T ∧ 0 < ρ ∧ 0 < ηu ∧ 0 < ηv) ∧
      ρ = 1 / Real.sqrt T ∧ ηu = 1 / (12 * Lu * (Ku : ℝ) * Real.sqrt T) ∧
      ηv = 1 / (40 * Lv * (Kv : ℝ) * Real.sqrt T) ∧
      48 * (Ku : ℝ) * Lu * ηu ≤ 1 - spectralMixingParam W ∧ 40 * (Kv : ℝ) * Lv * ηv ≤ 1 ∧
      576 * (Ku : ℝ) * (Kv : ℝ) * Lvu ^ 2 * ηu * ηv ≤ (1 - spectralMixingParam W) ^ 2 ∧
      1 ≤ (1 - spectralMixingParam W) * Real.sqrt T ∧ (∀ i j : Fin m, u0 i = u0 j) ∧
      spectralMixingParam W < 1 ∧
      ¬ (let sig2 := ρ ^ 2 / (Ku : ℝ) + (σu ^ 2 + δ ^ 2) / Lu ^ 2
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((1 / Lu) * ∫ ω, ‖avgGradU gradU
            (dfedUBar true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω) (fun j ↦
            dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) j ω)‖ ^ 2 ∂P +
            (1 / Lv) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gradV i
            (dfedU true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
            (dfedV true ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)‖ ^ 2 ∂P)) ≤
        C * ((avgObj F (u0 ⟨0, hm⟩) v0 - FStar) / Real.sqrt T +
          σv ^ 2 * (Lv + 1) / (Lv ^ 2 * Real.sqrt T) + Lu / (T : ℝ) +
          sig2 * Lvu ^ 2 / (Real.sqrt T * (1 - spectralMixingParam W) ^ 2) +
          sig2 * Lu / ((T : ℝ) * (1 - spectralMixingParam W) ^ 2))) := by
  intro C hC; obtain ⟨K, hK, hKC⟩ := exists_large_nat C
  obtain ⟨hK_pos, hT_pos, hsqrt, hlam, hF0, hηu, hηv, h48, h40, h576, hT1, hlam1, hLHS, hRHS_lt,
    _⟩ := ce_bundle_valid true hC hK hKC
  refine ⟨2, by omega, 1 / (K : ℝ), 1 / (12 * (K : ℝ)), 1 / (40 * (K : ℝ)), 1, 1, K * K, ⊤, ceW,
    1, 1, 0, 0, 1, 1 / (K : ℝ), 1 / (K : ℝ), 0, ceF, ceGradU, ceGradV, ceStocGradU, ceStocGradV,
    radP 2, (fun _ ↦ bernoulliHalf), (fun _ ↦ 0), (fun _ ↦ 0), radXi 2, inferInstance,
    isProbabilityMeasure_radP 2, fun _ ↦ isProbabilityMeasure_bernoulliHalf,
    isPaperGossipMatrix_twoNodeGossip (by norm_num) (by norm_num), isPartialSmooth_ceF,
    isBoundedStocGradVar_ce (by positivity), isPartialGradDiversity_ce (by positivity),
    isPerSampleUSmooth_ce, stronglyMeasurable_ceStocU, stronglyMeasurable_ceStocV,
    measurable_radXi 2, map_radXi 2, iIndepFun_radXi 2, hF0, ⟨one_pos, one_pos, le_rfl, le_rfl⟩,
    ⟨one_pos, by positivity, by positivity⟩,
    ⟨le_rfl, le_rfl, hT_pos, by positivity, by positivity, by positivity⟩,
    by rw [hsqrt], hηu, hηv, h48, h40, h576, hT1, fun _ _ ↦ rfl, hlam1, ?_⟩
  intro hle; simp only [Nat.cast_ofNat, Nat.cast_one] at hle
  dsimp only [ceUBar, ceV, ceU] at hLHS; simp only [↓reduceIte] at hLHS
  have hK2 : ((K * K : ℕ) : ℝ) = (K : ℝ) ^ 2 := by push_cast; ring
  rw [hK2] at hLHS; rw [hsqrt, hK2, hlam, show avgObj ceF (0 : ℝ) (fun _ ↦ 0) = 0 by
    simp [avgObj_apply, ceF]] at hle
  rw [show ((0 - 0) / (K : ℝ) + (1 / (K : ℝ)) ^ 2 * (1 + 1) / (1 ^ 2 * (K : ℝ)) +
      1 / (K : ℝ) ^ 2 + ((1 / (K : ℝ)) ^ 2 / 1 + (1 ^ 2 + (1 / (K : ℝ)) ^ 2) / 1 ^ 2) *
      0 ^ 2 / ((K : ℝ) * (1 - 1 / 2) ^ 2) + ((1 / (K : ℝ)) ^ 2 / 1 + (1 ^ 2 +
      (1 / (K : ℝ)) ^ 2) / 1 ^ 2) * 1 / ((K : ℝ) ^ 2 * (1 - 1 / 2) ^ 2)) = 2 / (K : ℝ) ^ 3 +
      5 / (K : ℝ) ^ 2 + 8 / (K : ℝ) ^ 4 by field_simp [hK_pos.ne']; ring] at hle; linarith

end Disproofs

end Papers.arxiv_2305_15157
