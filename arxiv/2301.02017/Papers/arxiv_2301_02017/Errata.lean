module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.MainTheorems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Discrepancies in `arXiv:2301.02017`

This module formalizes compiling, genuine-carrier counterexamples proving falsity of the two
un-repaired statements recorded in `README.md#formalization-notes`:

1. `erratum_theorem2_eq_counterexample`: refutes the un-repaired extremal equality
   `\eqref{Theorem2Eq}` (`main.tex`, lines 273–281) when
   `ψ n > 0` and `∀ k > n, ψ k = 0` (witnessed by `ψ k = if k = 1 then 1 else 0`, `β = 0`,
   `n = 1`, `φ(t) = cos t`).
2. `erratum_lebesgue_M_swapped_counterexample`: refutes the swapped parameter bounds
   `0 ≤ ξ₃ ≤ 4/(3π)` and `0 ≤ ξ₄ ≤ 1/π` in `\eqref{Theorem_Lebesgue_Inequality_M_Ineq1}`
   (`main.tex`, lines 1650–1660) on the explicit smooth convex
   sequence `psiCounterexample t = exp(-5 log t - 10⁻⁵ (log t)²) ∈ 𝔐` at `n = 1000`, `β = 0`.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`,  lines
  273–281,  lines 1650–1660).
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset Real

public section

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Counterexample to Un-repaired `\eqref{Theorem2Eq}` -/

/-- Finite-support multiplier `ψ(1) = 1`, `ψ(k) = 0` (`k ≠ 1`). -/
def psiFinSeq (k : ℕ) : ℝ := if k = 1 then 1 else 0

private lemma psiFinSeq_nonneg (k : ℕ) (_ : 1 ≤ k) : 0 ≤ psiFinSeq k := by
  dsimp only [psiFinSeq]; split_ifs <;> norm_num

private lemma psiFinSeq_summable_nat_mul : Summable fun k : ℕ ↦ (k : ℝ) * psiFinSeq k :=
  summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; simp [psiFinSeq, hk]

/-- Summability of `|psiFinSeq k|`. -/
theorem psiFinSeq_summable_abs : Summable fun k : ℕ ↦ |psiFinSeq k| :=
  summable_abs_of_nat_mul_summable psiFinSeq_nonneg psiFinSeq_summable_nat_mul

private lemma psiFinSeq_shift_sum : (∑' k : ℕ, psiFinSeq (k + 1)) = 1 := by
  rw [tsum_eq_single (0 : ℕ)]
  · simp [psiFinSeq]
  · intro k hk; simp [psiFinSeq, hk]

private lemma psiFinSeq_shift_nat_mul_sum :
    (∑' k : ℕ, (k : ℝ) * psiFinSeq (k + 1)) = 0 := by
  have hzero : (fun k : ℕ ↦ (k : ℝ) * psiFinSeq (k + 1)) = fun _ ↦ 0 := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · simp [psiFinSeq, hk]
  rw [hzero, tsum_zero]

private lemma psiFinSeq_tailKernel (t : AddCircle (2 * Real.pi)) :
    psiBetaTailKernel psiFinSeq 0 1 t = AddCircle.realFourierCos (2 * Real.pi) 1 t := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [psiBetaTailKernel_coe psiFinSeq 0 le_rfl s, realFourierCos_twoPi_coe]
  rw [tsum_eq_single (1 : ℕ)]
  · simp [psiFinSeq]
  · intro k hk
    by_cases hk1 : 1 ≤ k
    · simp [hk1, psiFinSeq, hk]
    · simp [hk1]

private lemma realTrigPolySubspace_zero_eq_const {P : C(AddCircle (2 * Real.pi), ℝ)}
    (hP : P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) 0) :
    ∃ c : ℝ, P = ContinuousMap.const (AddCircle (2 * Real.pi)) c := by
  rw [AddCircle.realTrigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem Q hQ =>
    rcases hQ with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      refine ⟨1, ?_⟩
      ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      simp [hk0]
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      refine ⟨0, ?_⟩
      ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      simp [hk0]
  | zero => exact ⟨0, rfl⟩
  | add P₁ P₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, rfl⟩; rcases ih₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by ext x; simp⟩
  | smul r Q _ ih =>
    rcases ih with ⟨c, rfl⟩
    exact ⟨r * c, by ext x; simp⟩

private lemma realFourierCos_one_add_pi (x : AddCircle (2 * Real.pi)) :
    AddCircle.realFourierCos (2 * Real.pi) 1 (x + (Real.pi : AddCircle (2 * Real.pi))) =
      -AddCircle.realFourierCos (2 * Real.pi) 1 x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, realFourierCos_twoPi_coe, realFourierCos_twoPi_coe,
    Nat.cast_one, one_mul, one_mul, Real.cos_add_pi]

private lemma realFourierCos_one_mean :
    (∫ x : AddCircle (2 * Real.pi), AddCircle.realFourierCos (2 * Real.pi) 1 x) = 0 := by
  have hshift := integral_add_right_eq_self
    (μ := (volume : Measure (AddCircle (2 * Real.pi))))
    (fun x : AddCircle (2 * Real.pi) ↦ AddCircle.realFourierCos (2 * Real.pi) 1 x)
    (Real.pi : AddCircle (2 * Real.pi))
  have hneg : (∫ x : AddCircle (2 * Real.pi),
      AddCircle.realFourierCos (2 * Real.pi) 1 (x + (Real.pi : AddCircle (2 * Real.pi)))) =
      -∫ x : AddCircle (2 * Real.pi), AddCircle.realFourierCos (2 * Real.pi) 1 x := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall realFourierCos_one_add_pi)
  linarith

private lemma integral_abs_realFourierCos_one_ge :
    Real.pi / 3 ≤
      ∫ x : AddCircle (2 * Real.pi), |AddCircle.realFourierCos (2 * Real.pi) 1 x| := by
  rw [← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) (-Real.pi)]
  have heq : ∫ t in (-Real.pi)..(-Real.pi + 2 * Real.pi),
      |AddCircle.realFourierCos (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))| =
      ∫ t in (-Real.pi)..Real.pi, |Real.cos t| := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
    rw [realFourierCos_twoPi_coe, Nat.cast_one, one_mul]
  rw [heq]
  let f : ℝ → ℝ := fun t ↦ |Real.cos t|
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (Real.continuous_cos.abs).intervalIntegrable a b
  have hsplit1 : ∫ t in (-Real.pi)..Real.pi, f t =
      (∫ t in (-Real.pi)..(-Real.pi / 3), f t) + ∫ t in (-Real.pi / 3)..Real.pi, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
  have hsplit2 : ∫ t in (-Real.pi / 3)..Real.pi, f t =
      (∫ t in (-Real.pi / 3)..(Real.pi / 3), f t) + ∫ t in (Real.pi / 3)..Real.pi, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
  have h01 : 0 ≤ ∫ t in (-Real.pi)..(-Real.pi / 3), f t :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ ↦ abs_nonneg _
  have h03 : 0 ≤ ∫ t in (Real.pi / 3)..Real.pi, f t :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ ↦ abs_nonneg _
  have hmid : Real.pi / 3 ≤ ∫ t in (-Real.pi / 3)..(Real.pi / 3), f t := by
    have hpt : ∀ t ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3), (1 / 2 : ℝ) ≤ f t := by
      intro t ht
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos t := by
        rcases le_total 0 t with ht0 | ht0
        · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi ht0
            (by linarith [Real.pi_pos]) ht.2
          rwa [Real.cos_pi_div_three] at h1
        · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (y := Real.pi / 3)
            (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos]) (by linarith [ht.1])
          rw [Real.cos_neg, Real.cos_pi_div_three] at h1
          exact h1
      exact hcos_ge.trans (le_abs_self _)
    calc Real.pi / 3 = ∫ _ in (-Real.pi / 3)..(Real.pi / 3), (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-Real.pi / 3)..(Real.pi / 3), f t :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            intervalIntegrable_const (hf_int _ _) hpt
  linarith

private lemma bestL1TrigError_realFourierCos_one_pos :
    0 < bestL1TrigError 1
      (ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
        (AddCircle.realFourierCos (2 * Real.pi) 1)) := by
  let c1 : C(AddCircle (2 * Real.pi), ℝ) := AddCircle.realFourierCos (2 * Real.pi) 1
  let φ₀ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ c1
  obtain ⟨P, hP, hP_norm⟩ := exists_bestL1TrigApprox (le_refl 1) φ₀
  obtain ⟨c, rfl⟩ := realTrigPolySubspace_zero_eq_const hP
  let cLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
      (ContinuousMap.const (AddCircle (2 * Real.pi)) c)
  have hae_sub : (fun x : AddCircle (2 * Real.pi) ↦ (φ₀ - cLp) x) =ᵐ[volume]
      fun x ↦ c1 x - c := by
    have h1 := Lp.coeFn_sub φ₀ cLp
    have h2 := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
      (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ) c1
    have h3 := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
      (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ)
      (ContinuousMap.const (AddCircle (2 * Real.pi)) c)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply]
    change φ₀ x - cLp x = _
    rw [hx2, hx3]
    rfl
  have hnorm_eq : ‖φ₀ - cLp‖ = ∫ x : AddCircle (2 * Real.pi), |c1 x - c| := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hae_sub] with x hx
    rw [Real.norm_eq_abs, hx]
  have hint_c : Integrable (fun x : AddCircle (2 * Real.pi) ↦ |c1 x - c|) :=
    (c1.continuous.sub continuous_const).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_shift : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      |c1 (x + (Real.pi : AddCircle (2 * Real.pi))) - c|) :=
    ((c1.continuous.comp (continuous_id.add continuous_const)).sub
      continuous_const).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_abs : Integrable (fun x : AddCircle (2 * Real.pi) ↦ |c1 x|) :=
    c1.continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hshift_eq : (∫ x : AddCircle (2 * Real.pi),
      |c1 (x + (Real.pi : AddCircle (2 * Real.pi))) - c|) =
      ∫ x : AddCircle (2 * Real.pi), |c1 x - c| :=
    integral_add_right_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
      (fun x ↦ |c1 x - c|) (Real.pi : AddCircle (2 * Real.pi))
  have hpt_avg : ∀ x : AddCircle (2 * Real.pi),
      2 * |c1 x| ≤ |c1 x - c| + |c1 (x + (Real.pi : AddCircle (2 * Real.pi))) - c| := by
    intro x
    rw [show c1 (x + (Real.pi : AddCircle (2 * Real.pi))) = -c1 x from realFourierCos_one_add_pi x]
    have h1 : 2 * |c1 x| = |(c1 x - c) + (c1 x + c)| := by
      have heq : (c1 x - c) + (c1 x + c) = 2 * c1 x := by ring
      rw [heq, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h2 : |-c1 x - c| = |c1 x + c| := by
      rw [show -c1 x - c = -(c1 x + c) by ring, abs_neg]
    rw [h1, h2]
    exact abs_add_le _ _
  have h2int : 2 * ∫ x : AddCircle (2 * Real.pi), |c1 x| ≤
      2 * ∫ x : AddCircle (2 * Real.pi), |c1 x - c| := by
    calc 2 * ∫ x : AddCircle (2 * Real.pi), |c1 x|
        = ∫ x : AddCircle (2 * Real.pi), 2 * |c1 x| := (integral_const_mul 2 _).symm
      _ ≤ ∫ x : AddCircle (2 * Real.pi), |c1 x - c| +
            |c1 (x + (Real.pi : AddCircle (2 * Real.pi))) - c| :=
          integral_mono (hint_abs.const_mul 2) (hint_c.add hint_shift) hpt_avg
      _ = (∫ x : AddCircle (2 * Real.pi), |c1 x - c|) +
            ∫ x : AddCircle (2 * Real.pi),
              |c1 (x + (Real.pi : AddCircle (2 * Real.pi))) - c| :=
          integral_add hint_c hint_shift
      _ = 2 * ∫ x : AddCircle (2 * Real.pi), |c1 x - c| := by rw [hshift_eq]; ring
  have hpi3 : Real.pi / 3 ≤ bestL1TrigError 1 φ₀ := by
    rw [← hP_norm]
    change Real.pi / 3 ≤ ‖φ₀ - cLp‖
    rw [hnorm_eq]
    linarith [integral_abs_realFourierCos_one_ge]
  exact lt_of_lt_of_le (by positivity) hpi3

private lemma addCircle_cos_abs_eq_one_ae_ne (x₀ : AddCircle (2 * Real.pi)) :
    ∀ᵐ t : AddCircle (2 * Real.pi), |AddCircle.realFourierCos (2 * Real.pi) 1 (x₀ - t)| ≠ 1 := by
  let S : Set (AddCircle (2 * Real.pi)) := {x₀, x₀ - (Real.pi : AddCircle (2 * Real.pi))}
  have hS_vol : (volume : Measure (AddCircle (2 * Real.pi))) S = 0 := by
    have hpt (a : AddCircle (2 * Real.pi)) :
        (volume : Measure (AddCircle (2 * Real.pi))) {a} = 0 := by
      rw [show ({a} : Set (AddCircle (2 * Real.pi))) = Metric.closedBall a 0 from
        Metric.closedBall_zero.symm, AddCircle.volume_closedBall]
      simp
    have hS_eq : S = {x₀} ∪ {x₀ - (Real.pi : AddCircle (2 * Real.pi))} := by
      ext y; simp [S, or_comm]
    rw [hS_eq]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hpt, hpt, add_zero])) bot_le
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hS_vol
  simp only [Set.mem_ofPred_eq, not_not] at ht
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x₀ - t)
  have hcos : |Real.cos u| = 1 := by
    rw [← hu, realFourierCos_twoPi_coe, Nat.cast_one, one_mul] at ht
    exact ht
  have hsin : Real.sin u = 0 := by
    have hsq : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    have hcos_sq : Real.cos u ^ 2 = 1 := by
      have : |Real.cos u| ^ 2 = 1 ^ 2 := by rw [hcos]
      simpa [sq_abs] using this
    nlinarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hu0 : (u : AddCircle (2 * Real.pi)) = 0 := by
      have harg : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℤ) • (2 * Real.pi) := by
        rw [zsmul_eq_mul]; push_cast; ring
      rw [← hk, harg, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨m, rfl⟩
    rw [hu0] at hu
    have hxt : x₀ = t := sub_eq_zero.mp hu.symm
    exact Set.mem_insert_iff.mpr (Or.inl hxt.symm)
  · have hupi : (u : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      have harg : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (m : ℤ) • (2 * Real.pi) := by
        rw [zsmul_eq_mul]; push_cast; ring
      rw [← hk, harg, QuotientAddGroup.eq_iff_sub_mem]
      have hsub : Real.pi + (m : ℤ) • (2 * Real.pi) - Real.pi = (m : ℤ) • (2 * Real.pi) := by ring
      rw [hsub, AddSubgroup.mem_zmultiples_iff]
      exact ⟨m, rfl⟩
    rw [hupi] at hu
    have ht_eq : t = x₀ - (Real.pi : AddCircle (2 * Real.pi)) := by
      calc t = x₀ - (x₀ - t) := by abel
        _ = x₀ - (Real.pi : AddCircle (2 * Real.pi)) := by rw [← hu]
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr ht_eq))

/-- **Erratum 1 Counterexample** (`\eqref{Theorem2Eq}`, `main.tex`
lines 273–281): with `ψ 1 = 1` and `ψ k = 0` for `k ≥ 2`, `β = 0`, `n = 1`, and
`φ = toLp (cos ·)`, every hypothesis of Theorem `\ref{theorem2}` holds, yet no
`ℱ ∈ C^ψ_0 L₁` with `E₁(ℱ^ψ_0)_{L₁} = E₁(φ)_{L₁}` attains equality in `\eqref{Theorem2Eq}`. -/
theorem erratum_theorem2_eq_counterexample :
    let φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
      ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
        (AddCircle.realFourierCos (2 * Real.pi) 1)
    let f : C(AddCircle (2 * Real.pi), ℝ) := psiBetaIntegralC psiFinSeq_summable_abs 0 φ
    (∀ k : ℕ, 1 ≤ k → 0 ≤ psiFinSeq k) ∧
    (Summable fun k : ℕ ↦ (k : ℝ) * psiFinSeq k) ∧
    IsPsiBetaDeriv psiFinSeq 0 f φ ∧
    ¬ ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
        (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ : ℝ),
        IsPsiBetaDeriv psiFinSeq 0 ℱ Φ ∧
        bestL1TrigError 1 Φ = bestL1TrigError 1 φ ∧
        (-2 ≤ ξ ∧ ξ ≤ 0) ∧
        ‖ℱ - fourierPartialSum 0 ℱ‖ =
          ((1 / Real.pi) * (∑' k : ℕ, psiFinSeq (k + 1)) +
            (ξ / (1 : ℝ)) * (∑' k : ℕ, (k : ℝ) * psiFinSeq (k + 1))) *
            bestL1TrigError 1 φ := by
  dsimp only
  let c1 : C(AddCircle (2 * Real.pi), ℝ) := AddCircle.realFourierCos (2 * Real.pi) 1
  let φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ c1
  have hmean : ∫ t : AddCircle (2 * Real.pi), φ t = 0 := by
    have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
      (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ) c1
    rw [integral_congr_ae hae, realFourierCos_one_mean]
  refine ⟨psiFinSeq_nonneg, psiFinSeq_summable_nat_mul,
    isPsiBetaDeriv_psiBetaIntegralC psiFinSeq_summable_abs 0 hmean, ?_⟩
  rintro ⟨ℱ, Φ, ξ, hℱΦ, hbest_eq, _, heq⟩
  have hbest_pos : 0 < bestL1TrigError 1 Φ := hbest_eq ▸ bestL1TrigError_realFourierCos_one_pos
  rw [psiFinSeq_shift_sum, psiFinSeq_shift_nat_mul_sum, mul_zero, add_zero, mul_one,
    ← hbest_eq] at heq
  obtain ⟨P, hP, hP_norm⟩ := exists_bestL1TrigApprox (le_refl 1) Φ
  obtain ⟨c, rfl⟩ := realTrigPolySubspace_zero_eq_const hP
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Continuous.abs (ℱ - fourierPartialSum 0 ℱ).continuous).continuousOn
  have hnorm_at : ‖ℱ - fourierPartialSum 0 ℱ‖ = |ℱ x₀ - fourierPartialSum 0 ℱ x₀| := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_eq_iSup_norm]
      exact ciSup_le fun x ↦ by simpa [Real.norm_eq_abs] using hx₀_max (Set.mem_univ x)
    · simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
        (ℱ - fourierPartialSum 0 ℱ).norm_coe_le_norm x₀
  have hrepr := sub_fourierPartialSum_eq_integral_sub_trigPoly psiFinSeq_summable_abs 0 le_rfl
    hℱΦ hP x₀
  simp only [Nat.sub_self] at hrepr
  let cLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
      (ContinuousMap.const (AddCircle (2 * Real.pi)) c)
  have hcLp_ae := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
    (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ)
    (ContinuousMap.const (AddCircle (2 * Real.pi)) c)
  have hae_diff : (fun t : AddCircle (2 * Real.pi) ↦ (Φ - cLp) t) =ᵐ[volume]
      fun t ↦ Φ t - c := by
    filter_upwards [Lp.coeFn_sub Φ cLp, hcLp_ae] with t ht1 ht2
    rw [ht1, Pi.sub_apply]
    change Φ t - cLp t = _
    rw [ht2]
    rfl
  have hΦ_norm_eq : bestL1TrigError 1 Φ = ∫ t : AddCircle (2 * Real.pi), |Φ t - c| := by
    rw [← hP_norm, MeasureTheory.L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hae_diff] with t ht
    rw [Real.norm_eq_abs, ht]
  have hint_eq : |∫ t : AddCircle (2 * Real.pi), (Φ t - c) * c1 (x₀ - t)| =
      ∫ t : AddCircle (2 * Real.pi), |Φ t - c| := by
    have hcos_eq : (fun t : AddCircle (2 * Real.pi) ↦
          (Φ t - ContinuousMap.const (AddCircle (2 * Real.pi)) c t) *
            psiBetaTailKernel psiFinSeq 0 1 (x₀ - t)) =
        fun t ↦ (Φ t - c) * c1 (x₀ - t) := by
      ext t; rw [psiFinSeq_tailKernel]; rfl
    have hnorm_rhs : ‖ℱ - fourierPartialSum 0 ℱ‖ =
        (1 / Real.pi) * |∫ t : AddCircle (2 * Real.pi), (Φ t - c) * c1 (x₀ - t)| := by
      rw [hnorm_at, hrepr, hcos_eq, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : (1 / Real.pi) *
          |∫ t : AddCircle (2 * Real.pi), (Φ t - c) * c1 (x₀ - t)| =
        (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), |Φ t - c| :=
      hnorm_rhs.symm.trans (heq.trans (congrArg ((1 / Real.pi) * ·) hΦ_norm_eq))
    exact mul_left_cancel₀ (by positivity : (1 / Real.pi) ≠ 0) h1
  let g : AddCircle (2 * Real.pi) → ℝ := fun t ↦ |Φ t - c| * (1 - |c1 (x₀ - t)|)
  have hg_nonneg : ∀ t : AddCircle (2 * Real.pi), 0 ≤ g t := fun t ↦
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (by
      obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (x₀ - t)
      rw [← hu]; change |AddCircle.realFourierCos (2 * Real.pi) 1 u| ≤ 1
      rw [realFourierCos_twoPi_coe, Nat.cast_one, one_mul]; exact Real.abs_cos_le_one u))
  have hprod_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦
      |(Φ t - c) * c1 (x₀ - t)|) := by
    have hae : (fun t ↦ |(Φ t - c) * c1 (x₀ - t)|) =ᵐ[volume]
        fun t ↦ |c1 (x₀ - t) * (Φ - cLp) t| := by
      filter_upwards [hae_diff] with t ht; rw [← ht, mul_comm]
    refine (integrable_continuous_mul_lp c1 (Φ - cLp) x₀).abs.congr ?_
    exact hae.symm
  have habs_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ |Φ t - c|) := by
    have hae : (fun t ↦ |Φ t - c|) =ᵐ[volume] fun t ↦ ‖(Φ - cLp) t‖ := by
      filter_upwards [hae_diff] with t ht; rw [Real.norm_eq_abs, ht]
    exact (L1.integrable_coeFn (Φ - cLp)).norm.congr hae.symm
  have hg_int : Integrable g :=
    (habs_int.sub hprod_int).congr (Filter.Eventually.of_forall fun t ↦ by
      rw [Pi.sub_apply]; dsimp only [g]; rw [abs_mul]; ring)
  have hg_int_nonpos : ∫ t : AddCircle (2 * Real.pi), g t ≤ 0 := by
    have hsplit : ∫ t : AddCircle (2 * Real.pi), g t =
        (∫ t : AddCircle (2 * Real.pi), |Φ t - c|) -
          ∫ t : AddCircle (2 * Real.pi), |(Φ t - c) * c1 (x₀ - t)| := by
      have heq : g = fun t ↦ |Φ t - c| - |(Φ t - c) * c1 (x₀ - t)| := by
        ext t; dsimp only [g]; rw [abs_mul]; ring
      rw [heq, integral_sub habs_int hprod_int]
    have hle : |∫ t : AddCircle (2 * Real.pi), (Φ t - c) * c1 (x₀ - t)| ≤
        ∫ t : AddCircle (2 * Real.pi), |(Φ t - c) * c1 (x₀ - t)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun t : AddCircle (2 * Real.pi) ↦ (Φ t - c) * c1 (x₀ - t))
    linarith
  have hg_zero : ∫ t : AddCircle (2 * Real.pi), g t = 0 :=
    le_antisymm hg_int_nonpos (integral_nonneg hg_nonneg)
  have hg_ae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg) hg_int).mp hg_zero
  have hΦ_ae0 : (fun t : AddCircle (2 * Real.pi) ↦ |Φ t - c|) =ᵐ[volume] 0 := by
    filter_upwards [hg_ae, addCircle_cos_abs_eq_one_ae_ne x₀] with t hgt hne
    have h1 : 1 - |c1 (x₀ - t)| ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact (mul_eq_zero.mp hgt).resolve_right h1
  have hbest0 : bestL1TrigError 1 Φ = 0 := by
    rw [hΦ_norm_eq, integral_eq_zero_of_ae hΦ_ae0]
  linarith

/-! ### 2. Counterexample to Swapped Bounds in `\eqref{Theorem_Lebesgue_Inequality_M_Ineq1}` -/

/-- Smooth convex kernel generator `ψ(t) = exp(-5 log t - 10⁻⁵ (log t)²)`. -/
def psiCounterexample (t : ℝ) : ℝ :=
  Real.exp (-5 * Real.log t - (1 / 100000 : ℝ) * (Real.log t) ^ 2)

private lemma psiCounterexample_deriv_eq (t : ℝ) (ht : 0 < t) :
    HasDerivAt psiCounterexample
      (-((5 + (1 / 50000 : ℝ) * Real.log t) / t) * psiCounterexample t) t := by
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hg : HasDerivAt (fun u : ℝ ↦ -5 * Real.log u - (1 / 100000 : ℝ) * (Real.log u) ^ 2)
      (-5 * t⁻¹ - (1 / 100000 : ℝ) * (2 * Real.log t * t⁻¹)) t := by
    convert (hlog.const_mul (-5)).sub ((hlog.pow 2).const_mul (1 / 100000 : ℝ)) using 1
    ring
  refine hg.exp.congr_deriv ?_
  rw [show Real.exp (-5 * Real.log t - (1 / 100000 : ℝ) * (Real.log t) ^ 2) =
      psiCounterexample t from rfl]
  field_simp [ht.ne']
  ring

private lemma psiCounterexample_mem_smoothClassM : psiCounterexample ∈ smoothClassM := by
  rw [mem_smoothClassM_iff]
  let f' : ℝ → ℝ := fun t ↦ -((5 + (1 / 50000 : ℝ) * Real.log t) / t) * psiCounterexample t
  let g : ℝ → ℝ := fun t ↦ -((5 + (1 / 50000 : ℝ) * Real.log t) / t)
  let g' : ℝ → ℝ := fun t ↦ (5 - (1 / 50000 : ℝ) + (1 / 50000 : ℝ) * Real.log t) / t ^ 2
  have hcont : ContinuousOn psiCounterexample (Set.Ici 1) := by
    intro t ht
    exact (psiCounterexample_deriv_eq t (lt_of_lt_of_le zero_lt_one ht)).continuousAt
      |>.continuousWithinAt
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < psiCounterexample t := fun _ _ ↦ Real.exp_pos _
  have hconv : ConvexOn ℝ (Set.Ici 1) psiCounterexample := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1) hcont
      (f' := f') (f'' := fun t ↦ (g' t + (g t) ^ 2) * psiCounterexample t) ?_ ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (psiCounterexample_deriv_eq t (lt_trans zero_lt_one ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hlog := Real.hasDerivAt_log ht_pos.ne'
      have hnum : HasDerivAt (fun u : ℝ ↦ -5 - (1 / 50000 : ℝ) * Real.log u)
          (-((1 / 50000 : ℝ) * t⁻¹)) t :=
        (hlog.const_mul (1 / 50000 : ℝ)).const_sub (-5 : ℝ)
      have hg_deriv : HasDerivAt g (g' t) t := by
        refine ((hnum.div (hasDerivAt_id' t) ht_pos.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
        · dsimp only [g]; rw [Pi.div_apply]; ring
        · dsimp only [g']; field_simp [ht_pos.ne']; ring
      have hf' : HasDerivAt f' ((g' t + (g t) ^ 2) * psiCounterexample t) t := by
        have hmul := hg_deriv.mul (psiCounterexample_deriv_eq t ht_pos)
        refine hmul.congr_deriv ?_
        dsimp only [g]; ring
      exact hf'.hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hg'_nn : 0 ≤ g' t := by dsimp only [g']; positivity
      exact mul_nonneg (add_nonneg hg'_nn (sq_nonneg _)) (Real.exp_pos _).le
  have hlim : Tendsto psiCounterexample atTop (𝓝 0) := by
    have hdom : ∀ᶠ t : ℝ in atTop, psiCounterexample t ≤ Real.exp (-5 * Real.log t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log t)])
    have hzero : Tendsto (fun t : ℝ ↦ Real.exp (-5 * Real.log t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <|
        (tendsto_neg_atTop_atBot.comp
          (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5))).congr
          fun t ↦ by dsimp; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun t ↦ (Real.exp_pos _).le) hdom
  exact ⟨hcont, hpos, hconv, hlim⟩

private lemma psiCounterexample_chars {t : ℝ} (ht : 1 ≤ t) :
    psiRightDeriv psiCounterexample t =
      -((5 + (1 / 50000 : ℝ) * Real.log t) / t) * psiCounterexample t ∧
    lambdaChar psiCounterexample t = t / (5 + (1 / 50000 : ℝ) * Real.log t) ∧
    alphaChar psiCounterexample t = 1 / (5 + (1 / 50000 : ℝ) * Real.log t) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hd : HasDerivWithinAt psiCounterexample
      (-((5 + (1 / 50000 : ℝ) * Real.log t) / t) * psiCounterexample t) (Set.Ioi t) t :=
    (psiCounterexample_deriv_eq t ht_pos).hasDerivWithinAt
  have hrd : psiRightDeriv psiCounterexample t =
      -((5 + (1 / 50000 : ℝ) * Real.log t) / t) * psiCounterexample t := by
    rw [psiRightDeriv_def]
    exact hd.derivWithin (uniqueDiffWithinAt_Ioi t)
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hden_pos : 0 < 5 + (1 / 50000 : ℝ) * Real.log t := by positivity
  have habs : |psiRightDeriv psiCounterexample t| =
      ((5 + (1 / 50000 : ℝ) * Real.log t) / t) * psiCounterexample t := by
    rw [hrd, abs_of_nonpos]
    · ring
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hψ_pos : psiCounterexample t ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨hrd, ?_, ?_⟩
  · rw [lambdaChar_def, habs]; field_simp [ht_pos.ne', hden_pos.ne', hψ_pos]
  · rw [alphaChar_def, habs]; field_simp [ht_pos.ne', hden_pos.ne', hψ_pos]

private lemma psiCounterexample_alpha_anti_lim :
    AntitoneOn (alphaChar psiCounterexample) (Set.Ici 1) ∧
      Tendsto (alphaChar psiCounterexample) atTop (𝓝 0) := by
  constructor
  · intro x hx y hy hxy
    rw [(psiCounterexample_chars hx).2.2, (psiCounterexample_chars hy).2.2]
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hden_pos : 0 < 5 + (1 / 50000 : ℝ) * Real.log x := by positivity
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  · have hlim : Tendsto (fun t : ℝ ↦ 1 / (5 + (1 / 50000 : ℝ) * Real.log t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <| tendsto_atTop_add_const_left _ 5 <|
        Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (psiCounterexample_chars ht).2.2.symm

private lemma psiCounterexample_lambda_mono_lim :
    MonotoneOn (lambdaChar psiCounterexample) (Set.Ici 1) ∧
      Tendsto (lambdaChar psiCounterexample) atTop atTop := by
  constructor
  · let f : ℝ → ℝ := fun t ↦ t / (5 + (1 / 50000 : ℝ) * Real.log t)
    have hf_mono : MonotoneOn f (Set.Ici 1) := by
      have hcont : ContinuousOn f (Set.Ici 1) := by
        intro t ht
        have hden : 5 + (1 / 50000 : ℝ) * Real.log t ≠ 0 := by
          linarith [Real.log_nonneg (show 1 ≤ t from ht)]
        exact (continuousAt_id.div (continuousAt_const.add
          ((Real.continuousAt_log (by linarith [show 1 ≤ t from ht])).const_mul _)) hden)
          |>.continuousWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hden : 5 + (1 / 50000 : ℝ) * Real.log t ≠ 0 := by
          linarith [Real.log_nonneg ht.le]
        exact (differentiableAt_id.div (differentiableAt_const _ |>.add
          ((Real.differentiableAt_log ht_pos.ne').const_mul _)) hden).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hden : 5 + (1 / 50000 : ℝ) * Real.log t ≠ 0 := by
          linarith [Real.log_nonneg ht.le]
        have hd : HasDerivAt f
            ((5 - (1 / 50000 : ℝ) + (1 / 50000 : ℝ) * Real.log t) /
              (5 + (1 / 50000 : ℝ) * Real.log t) ^ 2) t := by
          have hden_d : HasDerivAt (fun u ↦ 5 + (1 / 50000 : ℝ) * Real.log u)
              ((1 / 50000 : ℝ) * t⁻¹) t := by
            simpa using (Real.hasDerivAt_log ht_pos.ne').const_mul (1 / 50000 : ℝ) |>.const_add 5
          refine ((hasDerivAt_id' t).div hden_d hden).congr_deriv ?_
          field_simp [ht_pos.ne', hden]; ring
        rw [hd.deriv]
        have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
        positivity
    intro x hx y hy hxy
    rw [(psiCounterexample_chars hx).2.1, (psiCounterexample_chars hy).2.1]
    exact hf_mono hx hy hxy
  · have hbound : ∀ᶠ t : ℝ in atTop, Real.sqrt t ≤ lambdaChar psiCounterexample t := by
      have hlog_le : ∀ t : ℝ, 1 ≤ t → Real.log t ≤ 2 * Real.sqrt t := by
        intro t ht
        have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
        calc Real.log t = 2 * Real.log (Real.sqrt t) := by
              rw [← Real.log_rpow hst, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
                Real.sq_sqrt (by linarith)]
          _ ≤ 2 * (Real.sqrt t - 1) := by linarith [Real.log_le_sub_one_of_pos hst]
          _ ≤ 2 * Real.sqrt t := by linarith
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        Real.tendsto_sqrt_atTop.eventually_ge_atTop (10 : ℝ)] with t ht1 hsq10
      rw [(psiCounterexample_chars ht1).2.1]
      have hden_le : 5 + (1 / 50000 : ℝ) * Real.log t ≤ Real.sqrt t := by
        linarith [hlog_le t ht1]
      have hden_pos : 0 < 5 + (1 / 50000 : ℝ) * Real.log t := by
        linarith [Real.log_nonneg ht1]
      rw [le_div_iff₀ hden_pos]
      calc Real.sqrt t * (5 + (1 / 50000 : ℝ) * Real.log t) ≤ Real.sqrt t * Real.sqrt t := by
            gcongr
        _ = t := Real.mul_self_sqrt (by linarith)
    exact tendsto_atTop_mono' atTop hbound Real.tendsto_sqrt_atTop

private lemma psiCounterexample_sum_nat_mul :
    Summable fun k : ℕ ↦ (k : ℝ) * psiCounterexample (k : ℝ) := by
  have hsumm : Summable fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) ^ (-5 : ℝ)) := by
    have hpow : Summable fun k : ℕ ↦ (k : ℝ) ^ (-4 : ℝ) :=
      Real.summable_nat_rpow.mpr (by norm_num : (-4 : ℝ) < -1)
    refine hpow.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    calc (k : ℝ) ^ (-4 : ℝ) = (k : ℝ) ^ (1 + (-5 : ℝ)) := by norm_num
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-5 : ℝ) := Real.rpow_add hk_pos 1 (-5)
      _ = (k : ℝ) * (k : ℝ) ^ (-5 : ℝ) := by rw [Real.rpow_one]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (Real.exp_pos _).le) (fun k ↦ ?_) hsumm
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hle : psiCounterexample (k : ℝ) ≤ (k : ℝ) ^ (-5 : ℝ) := by
      rw [psiCounterexample, Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (k : ℝ))])
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)

private lemma psiCounterexample_tail_lower :
    (123 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
      ∑' k : ℕ, psiCounterexample ((k + 1000 : ℕ) : ℝ) := by
  have hsum_ψ : Summable fun k : ℕ ↦ psiCounterexample (k : ℝ) :=
    summable_of_nat_mul_summable (fun _ _ ↦ (Real.exp_pos _).le)
      psiCounterexample_sum_nat_mul
  have hsum_shift : Summable fun k : ℕ ↦ psiCounterexample ((k + 1000 : ℕ) : ℝ) :=
    (summable_nat_add_iff 1000).mpr hsum_ψ
  have hfin_le : ∑ k ∈ Finset.range 3000, psiCounterexample ((k + 1000 : ℕ) : ℝ) ≤
      ∑' k : ℕ, psiCounterexample ((k + 1000 : ℕ) : ℝ) :=
    hsum_shift.sum_le_tsum (Finset.range 3000) fun k _ ↦ (Real.exp_pos _).le
  have hico_eq : ∑ k ∈ Finset.Ico (1000 : ℕ) 4000, psiCounterexample (k : ℝ) =
      ∑ k ∈ Finset.range 3000, psiCounterexample ((k + 1000 : ℕ) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; ring
  have hpt_ge : ∀ k ∈ Finset.Ico (1000 : ℕ) 4000,
      (99856 / 100000 : ℝ) * (k : ℝ) ^ (-5 : ℝ) ≤ psiCounterexample (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_lt_exp : (k : ℝ) < Real.exp 12 := by
      have hk4000 : (k : ℝ) ≤ 4000 := by exact_mod_cast (by omega : k ≤ 4000)
      have hpow : (4000 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num
      have hexp2 : (2 : ℝ) ^ (12 : ℕ) < (Real.exp 1) ^ (12 : ℕ) := by
        gcongr; exact Real.exp_one_gt_two
      have hexp12 : (Real.exp 1) ^ (12 : ℕ) = Real.exp 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hlog_le : Real.log (k : ℝ) ≤ 12 := ((Real.log_lt_iff_lt_exp hk_pos).mpr hk_lt_exp).le
    have hsq_le : (Real.log (k : ℝ)) ^ 2 ≤ 144 := by nlinarith
    have hexp_ge :
        (99856 / 100000 : ℝ) ≤ Real.exp (-(1 / 100000 : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
      have hadd := Real.add_one_le_exp (-(144 / 100000 : ℝ))
      have harg : -(144 / 100000 : ℝ) ≤ -(1 / 100000 : ℝ) * (Real.log (k : ℝ)) ^ 2 := by linarith
      calc (99856 / 100000 : ℝ) = -(144 / 100000 : ℝ) + 1 := by norm_num
        _ ≤ Real.exp (-(144 / 100000 : ℝ)) := hadd
        _ ≤ Real.exp (-(1 / 100000 : ℝ) * (Real.log (k : ℝ)) ^ 2) := Real.exp_le_exp.mpr harg
    have hsplit : psiCounterexample (k : ℝ) =
        (k : ℝ) ^ (-5 : ℝ) * Real.exp (-(1 / 100000 : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
      rw [psiCounterexample, Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
      congr 1; ring
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hk_pos.le _)
  have hsum_pow : (99856 / 100000 : ℝ) * ∑ k ∈ Finset.Ico (1000 : ℕ) 4000, (k : ℝ) ^ (-5 : ℝ) ≤
      ∑ k ∈ Finset.Ico (1000 : ℕ) 4000, psiCounterexample (k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt_ge
  have hanti_pow : AntitoneOn (fun x : ℝ ↦ x ^ (-5 : ℝ))
      (Set.Icc ((1000 : ℕ) : ℝ) ((4000 : ℕ) : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -5) (by norm_num)).mono fun x hx ↦
      Set.mem_Ioi.mpr (by have h1 : ((1000 : ℕ) : ℝ) ≤ x := hx.1; norm_num at h1; linarith)
  have hint_le : ∫ x in ((1000 : ℕ) : ℝ)..((4000 : ℕ) : ℝ), x ^ (-5 : ℝ) ≤
      ∑ k ∈ Finset.Ico (1000 : ℕ) 4000, (k : ℝ) ^ (-5 : ℝ) :=
    AntitoneOn.integral_le_sum_Ico (by omega) hanti_pow
  have hint_val : ∫ x in ((1000 : ℕ) : ℝ)..((4000 : ℕ) : ℝ), x ^ (-5 : ℝ) =
      (31875 / 128 : ℝ) * (1000 : ℝ) ^ (-5 : ℝ) := by
    let F : ℝ → ℝ := fun x ↦ -(1 / 4 : ℝ) * x ^ (-4 : ℝ)
    have hF_deriv : ∀ x ∈ Set.uIcc ((1000 : ℕ) : ℝ) ((4000 : ℕ) : ℝ),
        HasDerivAt F (x ^ (-5 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      push_cast at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hd := (Real.hasDerivAt_rpow_const (p := -4) (Or.inl hx_pos.ne')).const_mul (-(1 / 4 : ℝ))
      refine hd.congr_deriv ?_
      change -(1 / 4 : ℝ) * ((-4 : ℝ) * x ^ (-4 - 1 : ℝ)) = x ^ (-5 : ℝ)
      have hexp : (-4 - 1 : ℝ) = -5 := by norm_num
      rw [hexp]; ring
    have hf_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (-5 : ℝ)) volume
        ((1000 : ℕ) : ℝ) ((4000 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc _ _) ↦
        Or.inl (by change x ≠ 0; push_cast at hx; linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int]
    dsimp only [F]
    norm_num [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num,
      show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hconst : (123 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
      (99856 / 100000 : ℝ) * ((31875 / 128 : ℝ) * (1000 : ℝ) ^ (-5 : ℝ)) := by
    have hpos : (0 : ℝ) < (1000 : ℝ) ^ (-5 : ℝ) := by positivity
    nlinarith
  calc (123 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))
      ≤ (99856 / 100000 : ℝ) * ((31875 / 128 : ℝ) * (1000 : ℝ) ^ (-5 : ℝ)) := hconst
    _ = (99856 / 100000 : ℝ) * ∫ x in ((1000 : ℕ) : ℝ)..((4000 : ℕ) : ℝ), x ^ (-5 : ℝ) := by
        rw [hint_val]
    _ ≤ (99856 / 100000 : ℝ) * ∑ k ∈ Finset.Ico (1000 : ℕ) 4000, (k : ℝ) ^ (-5 : ℝ) := by gcongr
    _ ≤ ∑ k ∈ Finset.Ico (1000 : ℕ) 4000, psiCounterexample (k : ℝ) := hsum_pow
    _ = ∑ k ∈ Finset.range 3000, psiCounterexample ((k + 1000 : ℕ) : ℝ) := hico_eq
    _ ≤ ∑' k : ℕ, psiCounterexample ((k + 1000 : ℕ) : ℝ) := hfin_le

private lemma psiCounterexample_bump_witness :
    ∃ (f : C(AddCircle (2 * Real.pi), ℝ))
      (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))),
      IsPsiBetaDeriv (fun k : ℕ ↦ psiCounterexample (k : ℝ)) 0 f φ ∧
      bestL1TrigError 1000 φ ≤ 1 ∧
      (1 / 2 : ℝ) ≤ bestL1TrigError 1000 φ ∧
      (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
        ‖f - fourierPartialSum 999 f‖ := by
  let ψSeq : ℕ → ℝ := fun k ↦ psiCounterexample (k : ℝ)
  have hψSeq_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψSeq k := fun k _ ↦ (Real.exp_pos _).le
  have hψSeq_abs : Summable fun k : ℕ ↦ |ψSeq k| :=
    summable_abs_of_nat_mul_summable hψSeq_nonneg psiCounterexample_sum_nat_mul
  have hψSeq_sum : Summable ψSeq :=
    summable_of_nat_mul_summable hψSeq_nonneg psiCounterexample_sum_nat_mul
  let K : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨psiBetaTailKernel ψSeq 0 1000, continuous_psiBetaTailKernel hψSeq_abs 0 1000⟩
  have hK0_eq : K 0 = ∑' k : ℕ, ψSeq (k + 1000) := by
    change psiBetaTailKernel ψSeq 0 1000 ((0 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [psiBetaTailKernel_coe ψSeq 0 (by omega : 1 ≤ 1000) 0]
    let f₀ : ℕ → ℝ := fun k ↦ if 1000 ≤ k then ψSeq k else 0
    have hf₀_sum : Summable f₀ :=
      Summable.of_nonneg_of_le
        (fun k ↦ by dsimp only [f₀]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
        (fun k ↦ by dsimp only [f₀]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
        hψSeq_sum
    have hsplit : (∑ k ∈ Finset.range 1000, f₀ k) + ∑' k : ℕ, f₀ (k + 1000) = ∑' k : ℕ, f₀ k :=
      hf₀_sum.sum_add_tsum_nat_add 1000
    have hhead : ∑ k ∈ Finset.range 1000, f₀ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [f₀, show ¬(1000 ≤ k) by rw [Finset.mem_range] at hk; omega, ↓reduceIte]
    have htail : (∑' k : ℕ, f₀ (k + 1000)) = ∑' k : ℕ, ψSeq (k + 1000) :=
      tsum_congr fun k ↦ by simp [f₀, show 1000 ≤ k + 1000 by omega]
    have hcos : (fun k : ℕ ↦ if 1000 ≤ k then ψSeq k *
          Real.cos ((k : ℝ) * 0 - 0 * Real.pi / 2) else 0) = f₀ := by
      ext k; simp [f₀]
    rw [hcos, ← hsplit, hhead, zero_add, htail]
  have hK0_ge : (123 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤ K 0 := by
    rw [hK0_eq]
    simpa [ψSeq] using psiCounterexample_tail_lower
  let ε₀ : ℝ := (1 / 1000 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ₁, hδ₁, hc₁⟩ :=
    Metric.continuousAt_iff.mp ((K.continuous.comp continuous_neg).continuousAt (x := 0)) ε₀ hε₀
  obtain ⟨δ₂, hδ₂, hc₂⟩ :=
    Metric.continuousAt_iff.mp
      ((AddCircle.realFourierCos (2 * Real.pi) 1000).continuous.continuousAt (x := 0)) (1 / 2)
      (by norm_num)
  let r : ℝ := min (Real.pi / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr_pi : 2 * r ≤ 2 * Real.pi := by have : r ≤ Real.pi / 2 := min_le_left _ _; linarith
  have hr_d1 : r < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hr_d2 : r < δ₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  let B : Set (AddCircle (2 * Real.pi)) := Metric.closedBall (0 : AddCircle (2 * Real.pi)) r
  let w : ℝ := 1 / (2 * r)
  have hw_pos : 0 < w := by positivity
  let g₁ : AddCircle (2 * Real.pi) → ℝ := B.indicator fun _ ↦ w
  have hB_m : MeasurableSet B := isClosed_closedBall.measurableSet
  have hg₁_m : Measurable g₁ := measurable_const.indicator hB_m
  have hg₁_bound : ∀ t : AddCircle (2 * Real.pi), ‖g₁ t‖ ≤ w := fun t ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [g₁, Set.indicator]
    split_ifs <;> simp [abs_of_pos hw_pos, hw_pos.le]
  have hmemLp₁ : MemLp g₁ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    MemLp.of_bound hg₁_m.aestronglyMeasurable w (Filter.Eventually.of_forall hg₁_bound)
  let φ₁ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) := hmemLp₁.toLp g₁
  have hφ₁_ae : (φ₁ : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] g₁ := hmemLp₁.coeFn_toLp
  have hvol : volume B = ENNReal.ofReal (2 * r) := by
    rw [AddCircle.volume_closedBall, min_eq_right hr_pi]
  have hvol_real : volume.real B = 2 * r := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hint_g₁ : Integrable g₁ := by
    rw [integrable_indicator_iff hB_m]
    exact integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hint1 : ∫ t : AddCircle (2 * Real.pi), g₁ t = 1 := by
    rw [integral_indicator hB_m, setIntegral_const, smul_eq_mul, hvol_real]
    dsimp only [w]; field_simp [hr_pos.ne']
  have hφ₁_norm : ‖φ₁‖ = 1 := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have hae : (fun t : AddCircle (2 * Real.pi) ↦ ‖φ₁ t‖) =ᵐ[volume] g₁ := by
      filter_upwards [hφ₁_ae] with t ht
      have hg₁_nn : 0 ≤ g₁ t := by dsimp only [g₁, Set.indicator]; split_ifs <;> positivity
      rw [ht, Real.norm_eq_abs, abs_of_nonneg hg₁_nn]
    rw [integral_congr_ae hae, hint1]
  let c0 : ℝ := 1 / (2 * Real.pi)
  let cMap : C(AddCircle (2 * Real.pi), ℝ) := ContinuousMap.const (AddCircle (2 * Real.pi)) c0
  let cLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ cMap
  have hcLp_ae : (cLp : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] fun _ ↦ c0 :=
    ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
      (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ) cMap
  have hint_c : ∫ t : AddCircle (2 * Real.pi), cLp t = 1 := by
    rw [integral_congr_ae hcLp_ae, integral_const, smul_eq_mul, Measure.real,
      AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    dsimp only [c0]; field_simp [Real.pi_ne_zero]
  let φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) := φ₁ - cLp
  have hφ_ae : (φ : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] fun t ↦ g₁ t - c0 := by
    filter_upwards [Lp.coeFn_sub φ₁ cLp, hφ₁_ae, hcLp_ae] with t ht1 ht2 ht3
    rw [ht1, Pi.sub_apply]
    change φ₁ t - cLp t = _
    rw [ht2, ht3]
  have hmean : ∫ t : AddCircle (2 * Real.pi), φ t = 0 := by
    have hae : (fun t : AddCircle (2 * Real.pi) ↦ φ t) =ᵐ[volume] fun t ↦ φ₁ t - cLp t :=
      Lp.coeFn_sub φ₁ cLp
    have hφ₁_int : ∫ t : AddCircle (2 * Real.pi), φ₁ t = 1 := by
      rw [integral_congr_ae hφ₁_ae, hint1]
    rw [integral_congr_ae hae, integral_sub (L1.integrable_coeFn φ₁) (L1.integrable_coeFn cLp),
      hφ₁_int, hint_c, sub_self]
  let f : C(AddCircle (2 * Real.pi), ℝ) := psiBetaIntegralC hψSeq_abs 0 φ
  have hfφ : IsPsiBetaDeriv ψSeq 0 f φ := isPsiBetaDeriv_psiBetaIntegralC hψSeq_abs 0 hmean
  have hbest_le : bestL1TrigError 1000 φ ≤ 1 := by
    have hc_eq : cLp = ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
        (ContinuousMap.const _ c0) := rfl
    rw [show φ = φ₁ - cLp from rfl, hc_eq, bestL1TrigError_sub_const (by omega) φ₁ c0]
    exact (bestL1TrigError_le_norm 1000 φ₁).trans_eq hφ₁_norm
  have hbest_ge : (1 / 2 : ℝ) ≤ bestL1TrigError 1000 φ := by
    obtain ⟨P, hP, hP_norm⟩ := exists_bestL1TrigApprox (by omega : 1 ≤ 1000) φ
    let pLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
      ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ P
    let psi1000 : ℕ → ℝ := fun k ↦ if k = 1000 then 1 else 0
    have hpsi1000_abs : Summable fun k : ℕ ↦ |psi1000 k| :=
      summable_of_ne_finset_zero (s := {1000}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [psi1000, hk]
    have hpsi1000_ker : ∀ t : AddCircle (2 * Real.pi),
        psiBetaTailKernel psi1000 0 1000 (-t) =
          AddCircle.realFourierCos (2 * Real.pi) 1000 t := by
      intro t
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [← QuotientAddGroup.mk_neg, psiBetaTailKernel_coe psi1000 0 (by omega) (-s),
        realFourierCos_twoPi_coe, tsum_eq_single (1000 : ℕ)]
      · simp [psi1000, Real.cos_neg]
      · intro k hk
        by_cases hk1 : 1000 ≤ k
        · simp [psi1000, hk1, hk]
        · simp [hk1]
    let Q : C(AddCircle (2 * Real.pi), ℝ) := P + cMap
    have hQ : Q ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) 999 :=
      Submodule.add_mem _ hP (const_mem_realTrigPolySubspace 999 c0)
    have horth :
        ∫ t : AddCircle (2 * Real.pi), Q t * AddCircle.realFourierCos (2 * Real.pi) 1000 t = 0 := by
      have h0 := integral_trigPoly_mul_psiBetaTailKernel_eq_zero hpsi1000_abs 0
        (by omega : 1 ≤ 1000) hQ 0
      simpa [zero_sub, hpsi1000_ker] using h0
    have hpLp_ae : (pLp : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] P :=
      ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
        (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ) P
    have hae_cos : (fun t : AddCircle (2 * Real.pi) ↦
          AddCircle.realFourierCos (2 * Real.pi) 1000 t * (φ - pLp) t) =ᵐ[volume]
        fun t ↦ g₁ t * AddCircle.realFourierCos (2 * Real.pi) 1000 t -
          Q t * AddCircle.realFourierCos (2 * Real.pi) 1000 t := by
      filter_upwards [Lp.coeFn_sub φ pLp, hφ_ae, hpLp_ae] with t ht1 ht2 ht3
      rw [ht1, Pi.sub_apply]
      change AddCircle.realFourierCos (2 * Real.pi) 1000 t * (φ t - pLp t) = _
      rw [ht2, ht3]
      simp only [Q, ContinuousMap.add_apply, cMap, ContinuousMap.const_apply]
      ring
    have hg₁_cos_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦
        g₁ t * AddCircle.realFourierCos (2 * Real.pi) 1000 t) :=
      (integrable_continuous_mul_lp_self
        (AddCircle.realFourierCos (2 * Real.pi) 1000) φ₁).congr
        (by filter_upwards [hφ₁_ae] with t ht; rw [ht, mul_comm])
    have hQ_cos_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦
        Q t * AddCircle.realFourierCos (2 * Real.pi) 1000 t) :=
      (Q.continuous.mul
        (AddCircle.realFourierCos (2 * Real.pi) 1000).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_diff : (∫ t : AddCircle (2 * Real.pi),
          AddCircle.realFourierCos (2 * Real.pi) 1000 t * (φ - pLp) t) =
        ∫ t : AddCircle (2 * Real.pi),
          g₁ t * AddCircle.realFourierCos (2 * Real.pi) 1000 t := by
      rw [integral_congr_ae hae_cos, integral_sub hg₁_cos_int hQ_cos_int, horth, sub_zero]
    have hlo_cos : (1 / 2 : ℝ) ≤ ∫ t : AddCircle (2 * Real.pi),
        g₁ t * AddCircle.realFourierCos (2 * Real.pi) 1000 t := by
      have hpt : ∀ t : AddCircle (2 * Real.pi),
          (1 / 2 : ℝ) * g₁ t ≤ g₁ t * AddCircle.realFourierCos (2 * Real.pi) 1000 t := by
        intro t
        by_cases ht : t ∈ B
        · have hdist : dist t 0 < δ₂ := (Metric.mem_closedBall.mp ht).trans_lt hr_d2
          have hc_lt :=
            Real.dist_eq (AddCircle.realFourierCos (2 * Real.pi) 1000 t)
              (AddCircle.realFourierCos (2 * Real.pi) 1000 0) ▸ hc₂ hdist
          have hcos0 : AddCircle.realFourierCos (2 * Real.pi) 1000
              (0 : AddCircle (2 * Real.pi)) = 1 := by
            change AddCircle.realFourierCos (2 * Real.pi) 1000
              ((0 : ℝ) : AddCircle (2 * Real.pi)) = 1
            rw [realFourierCos_twoPi_coe]; simp
          rw [hcos0] at hc_lt
          have hcos_ge : (1 / 2 : ℝ) ≤ AddCircle.realFourierCos (2 * Real.pi) 1000 t := by
            linarith [(abs_lt.mp hc_lt).1]
          have hg₁_nn : 0 ≤ g₁ t := by simp only [g₁, ht, Set.indicator_of_mem]; positivity
          exact mul_le_mul_of_nonneg_right hcos_ge hg₁_nn |>.trans_eq (mul_comm _ _)
        · simp [g₁, ht]
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∫ t : AddCircle (2 * Real.pi), g₁ t := by rw [hint1, mul_one]
        _ = ∫ t : AddCircle (2 * Real.pi), (1 / 2 : ℝ) * g₁ t := (integral_const_mul _ _).symm
        _ ≤ ∫ t : AddCircle (2 * Real.pi),
              g₁ t * AddCircle.realFourierCos (2 * Real.pi) 1000 t :=
            integral_mono (hint_g₁.const_mul _) hg₁_cos_int hpt
    have hcos_norm : ‖AddCircle.realFourierCos (2 * Real.pi) 1000‖ ≤ 1 := by
      rw [ContinuousMap.norm_eq_iSup_norm]
      refine ciSup_le fun t ↦ ?_
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [Real.norm_eq_abs, realFourierCos_twoPi_coe]
      exact Real.abs_cos_le_one _
    have hle_holder :=
      norm_integral_mul_kernel_self_le (AddCircle.realFourierCos (2 * Real.pi) 1000) (φ - pLp)
    have habs_ge : (1 / 2 : ℝ) ≤
        |∫ t : AddCircle (2 * Real.pi),
          AddCircle.realFourierCos (2 * Real.pi) 1000 t * (φ - pLp) t| :=
      (hlo_cos.trans_eq hint_diff.symm).trans (le_abs_self _)
    calc (1 / 2 : ℝ) ≤ |∫ t, AddCircle.realFourierCos (2 * Real.pi) 1000 t * (φ - pLp) t| :=
          habs_ge
      _ ≤ ‖AddCircle.realFourierCos (2 * Real.pi) 1000‖ * ‖φ - pLp‖ := hle_holder
      _ ≤ 1 * ‖φ - pLp‖ := mul_le_mul_of_nonneg_right hcos_norm (norm_nonneg _)
      _ = bestL1TrigError 1000 φ := by rw [one_mul, hP_norm]
  have hnorm_ge :
      (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
        ‖f - fourierPartialSum 999 f‖ := by
    have hrepr := sub_fourierPartialSum_eq_integral hψSeq_abs 0 (by omega : 1 ≤ 1000) hfφ 0
    have hc_orth :
        ∫ t : AddCircle (2 * Real.pi), cMap t * psiBetaTailKernel ψSeq 0 1000 (0 - t) = 0 :=
      integral_trigPoly_mul_psiBetaTailKernel_eq_zero hψSeq_abs 0 (by omega : 1 ≤ 1000)
        (const_mem_realTrigPolySubspace 999 c0) 0
    have hae_K :
        (fun t : AddCircle (2 * Real.pi) ↦ φ t * psiBetaTailKernel ψSeq 0 1000 (0 - t)) =ᵐ[volume]
        fun t ↦ g₁ t * K (-t) - cMap t * psiBetaTailKernel ψSeq 0 1000 (0 - t) := by
      filter_upwards [hφ_ae] with t ht
      rw [ht]
      change (g₁ t - c0) * K (0 - t) = g₁ t * K (-t) - cMap t * K (0 - t)
      rw [zero_sub]
      simp only [cMap, ContinuousMap.const_apply]
      ring
    have hg₁_K_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ g₁ t * K (-t)) :=
      (integrable_continuous_mul_lp K φ₁ 0).congr
        (by filter_upwards [hφ₁_ae] with t ht; rw [ht, zero_sub, mul_comm])
    have hc_K_int : Integrable
        (fun t : AddCircle (2 * Real.pi) ↦ cMap t * psiBetaTailKernel ψSeq 0 1000 (0 - t)) :=
      (cMap.continuous.mul
        (K.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_eq : (∫ t : AddCircle (2 * Real.pi), φ t * psiBetaTailKernel ψSeq 0 1000 (0 - t)) =
        ∫ t : AddCircle (2 * Real.pi), g₁ t * K (-t) := by
      rw [integral_congr_ae hae_K, integral_sub hg₁_K_int hc_K_int, hc_orth, sub_zero]
    have hpt_K : ∀ t : AddCircle (2 * Real.pi),
        ((122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))) * g₁ t ≤ g₁ t * K (-t) := by
      intro t
      by_cases ht : t ∈ B
      · have hdist : dist t 0 < δ₁ := (Metric.mem_closedBall.mp ht).trans_lt hr_d1
        have hK_lt := Real.dist_eq (K (-t)) (K (-0)) ▸ hc₁ hdist
        rw [neg_zero] at hK_lt
        have hK_ge : (122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤ K (-t) := by
          have h1 : K 0 - ε₀ < K (-t) := by linarith [(abs_lt.mp hK_lt).1]
          dsimp only [ε₀] at h1
          linarith [hK0_ge]
        have hg₁_nn : 0 ≤ g₁ t := by simp only [g₁, ht, Set.indicator_of_mem]; positivity
        exact (mul_le_mul_of_nonneg_right hK_ge hg₁_nn).trans_eq (mul_comm _ _)
      · simp [g₁, ht]
    have hval_ge : (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
        f 0 - fourierPartialSum 999 f 0 := by
      change (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
        f 0 - fourierPartialSum (1000 - 1) f 0
      rw [hrepr, hint_eq]
      have hint_gK : (122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) ≤
          ∫ t : AddCircle (2 * Real.pi), g₁ t * K (-t) := by
        calc (122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))
            = ((122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))) *
                ∫ t : AddCircle (2 * Real.pi), g₁ t := by rw [hint1, mul_one]
          _ = ∫ t : AddCircle (2 * Real.pi),
                ((122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))) * g₁ t :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ t : AddCircle (2 * Real.pi), g₁ t * K (-t) :=
              integral_mono (hint_g₁.const_mul _) hg₁_K_int hpt_K
      calc (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))
          = (1 / Real.pi) * ((122 / 100 : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ))) := by ring
        _ ≤ (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), g₁ t * K (-t) :=
            mul_le_mul_of_nonneg_left hint_gK (by positivity)
    have hpt_norm : f 0 - fourierPartialSum 999 f 0 ≤ ‖f - fourierPartialSum 999 f‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((f - fourierPartialSum 999 f).norm_coe_le_norm 0))
    exact hval_ge.trans hpt_norm
  exact ⟨f, φ, hfφ, hbest_le, hbest_ge, hnorm_ge⟩

/-- **Erratum 2 Counterexample** (`\eqref{Theorem_Lebesgue_Inequality_M_Ineq1}`,
`main.tex` lines 1650–1660): `psiCounterexample` satisfies every
hypothesis of Theorem `\ref{theorem_Lebesgue_Inequality_M}`, with `α(1000) < 1/4`, yet there
exists `f ∈ C^ψ_0 L₁` at `n = 1000`, `β = 0` violating the swapped bounds `0 ≤ ξ₃ ≤ 4/(3π)`,
`0 ≤ ξ₄ ≤ 1/π`. -/
theorem erratum_lebesgue_M_swapped_counterexample :
    psiCounterexample ∈ smoothClassM ∧
    (AntitoneOn (alphaChar psiCounterexample) (Set.Ici 1) ∧
      Tendsto (alphaChar psiCounterexample) atTop (𝓝 0)) ∧
    (MonotoneOn (lambdaChar psiCounterexample) (Set.Ici 1) ∧
      Tendsto (lambdaChar psiCounterexample) atTop atTop) ∧
    alphaChar psiCounterexample (1000 : ℝ) < 1 / 4 ∧
    ∃ (f : C(AddCircle (2 * Real.pi), ℝ))
      (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))),
      IsPsiBetaDeriv (fun k : ℕ ↦ psiCounterexample (k : ℝ)) 0 f φ ∧
      ∀ ξ₃ ξ₄ : ℝ, (0 ≤ ξ₃ ∧ ξ₃ ≤ 4 / (3 * Real.pi)) → (0 ≤ ξ₄ ∧ ξ₄ ≤ 1 / Real.pi) →
        psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ) *
          (1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
            ξ₄ * alphaChar psiCounterexample (1000 : ℝ)) * bestL1TrigError 1000 φ <
          ‖f - fourierPartialSum 999 f‖ := by
  have hα_1000_lt : alphaChar psiCounterexample (1000 : ℝ) < 1 / 4 := by
    rw [(psiCounterexample_chars (by norm_num : (1 : ℝ) ≤ 1000)).2.2]
    have hlog_nn : 0 ≤ Real.log (1000 : ℝ) := Real.log_nonneg (by norm_num)
    have hden_gt : (4 : ℝ) < 5 + (1 / 50000 : ℝ) * Real.log (1000 : ℝ) := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) hden_gt
  refine ⟨psiCounterexample_mem_smoothClassM, psiCounterexample_alpha_anti_lim,
    psiCounterexample_lambda_mono_lim, hα_1000_lt, ?_⟩
  obtain ⟨f, φ, hfφ, hbest_le, hbest_ge, hnorm_ge⟩ := psiCounterexample_bump_witness
  refine ⟨f, φ, hfφ, fun ξ₃ ξ₄ hξ₃ hξ₄ ↦ ?_⟩
  obtain ⟨_, hlam_1000, hα_1000⟩ := psiCounterexample_chars (by norm_num : (1 : ℝ) ≤ 1000)
  have hlog_nn : 0 ≤ Real.log (1000 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log (1000 : ℝ) ≤ 10 := by
    have hlt : (1000 : ℝ) < Real.exp 10 := by
      have h2 : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have hexp2 : (2 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) := by
        gcongr; exact Real.exp_one_gt_two
      have hexp10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    exact ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt).le
  have hden_ge : (5 : ℝ) ≤ 5 + (1 / 50000 : ℝ) * Real.log (1000 : ℝ) := by linarith
  have hden_le : 5 + (1 / 50000 : ℝ) * Real.log (1000 : ℝ) ≤ 25001 / 5000 := by linarith
  have hlam_ge : (199 : ℝ) ≤ lambdaChar psiCounterexample (1000 : ℝ) := by
    rw [hlam_1000]
    exact (by norm_num : (199 : ℝ) ≤ 1000 / (25001 / 5000)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le)
  have hlam_le : lambdaChar psiCounterexample (1000 : ℝ) ≤ 200 := by
    rw [hlam_1000]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge).trans (by norm_num)
  have hα_le : alphaChar psiCounterexample (1000 : ℝ) ≤ 1 / 5 := by
    rw [hα_1000]
    exact (one_div_le_one_div_of_le (by norm_num) hden_ge).trans (by norm_num)
  have hψ_le : psiCounterexample (1000 : ℝ) ≤ (1000 : ℝ) ^ (-5 : ℝ) := by
    rw [psiCounterexample, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (1000 : ℝ))])
  have hfac_lt :
      1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
          ξ₄ * alphaChar psiCounterexample (1000 : ℝ) <
        121 / (100 * Real.pi) := by
    have hξ₃_div : ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) ≤ (4 / (3 * Real.pi)) / 199 :=
      div_le_div₀ (by positivity) hξ₃.2 (by norm_num) hlam_ge
    have hα_nn : 0 ≤ alphaChar psiCounterexample (1000 : ℝ) := by rw [hα_1000]; positivity
    have hξ₄_mul : ξ₄ * alphaChar psiCounterexample (1000 : ℝ) ≤ (1 / Real.pi) * (1 / 5) :=
      mul_le_mul hξ₄.2 hα_le hα_nn (by positivity)
    have hpi_inv : 0 < 1 / Real.pi := by positivity
    calc 1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
          ξ₄ * alphaChar psiCounterexample (1000 : ℝ)
        ≤ 1 / Real.pi + (4 / (3 * Real.pi)) / 199 + (1 / Real.pi) * (1 / 5) := by linarith
      _ = (3602 / 2985 : ℝ) * (1 / Real.pi) := by ring
      _ < (121 / 100 : ℝ) * (1 / Real.pi) := by nlinarith
      _ = 121 / (100 * Real.pi) := by ring
  have hfac_pos :
      0 < 1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
        ξ₄ * alphaChar psiCounterexample (1000 : ℝ) := by
    have h1 : 0 < 1 / Real.pi := by positivity
    have h2 : 0 ≤ ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) :=
      div_nonneg hξ₃.1 (by linarith)
    have h3 : 0 ≤ ξ₄ * alphaChar psiCounterexample (1000 : ℝ) :=
      mul_nonneg hξ₄.1 (by rw [hα_1000]; positivity)
    linarith
  have hprod_le :
      psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ) ≤
        200 * (1000 : ℝ) ^ (-5 : ℝ) := by
    calc psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ)
        ≤ (1000 : ℝ) ^ (-5 : ℝ) * 200 :=
          mul_le_mul hψ_le hlam_le (by linarith) (by positivity)
      _ = 200 * (1000 : ℝ) ^ (-5 : ℝ) := by ring
  have hbest_pos : 0 < bestL1TrigError 1000 φ := by linarith
  have hrhs_lt :
      psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ) *
          (1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
            ξ₄ * alphaChar psiCounterexample (1000 : ℝ)) * bestL1TrigError 1000 φ <
        (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) := by
    have h1 :
        psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ) *
            (1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
              ξ₄ * alphaChar psiCounterexample (1000 : ℝ)) <
          (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) := by
      calc psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ) *
            (1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
              ξ₄ * alphaChar psiCounterexample (1000 : ℝ))
          ≤ (200 * (1000 : ℝ) ^ (-5 : ℝ)) *
              (1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
                ξ₄ * alphaChar psiCounterexample (1000 : ℝ)) :=
              mul_le_mul_of_nonneg_right hprod_le hfac_pos.le
        _ < (200 * (1000 : ℝ) ^ (-5 : ℝ)) * (121 / (100 * Real.pi) : ℝ) :=
              mul_lt_mul_of_pos_left hfac_lt (by positivity)
        _ = (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) := by ring
    have h2 :
        (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) * bestL1TrigError 1000 φ ≤
          (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hbest_le (by positivity)
    have h3 :
        (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) <
          (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by norm_num) (by positivity))
        (by positivity)
    calc psiCounterexample (1000 : ℝ) * lambdaChar psiCounterexample (1000 : ℝ) *
            (1 / Real.pi + ξ₃ / lambdaChar psiCounterexample (1000 : ℝ) +
              ξ₄ * alphaChar psiCounterexample (1000 : ℝ)) * bestL1TrigError 1000 φ
        < (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) * bestL1TrigError 1000 φ :=
            mul_lt_mul_of_pos_right h1 hbest_pos
      _ ≤ (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) * 1 := h2
      _ = (121 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) := mul_one _
      _ < (122 / (100 * Real.pi) : ℝ) * (200 * (1000 : ℝ) ^ (-5 : ℝ)) := h3
  exact hrhs_lt.trans_le hnorm_ge

end

end

end Papers.arxiv_2301_02017
