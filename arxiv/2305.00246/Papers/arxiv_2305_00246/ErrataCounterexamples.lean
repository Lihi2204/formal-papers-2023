module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2305_00246.HomogeneousReduction
public import Papers.arxiv_2305_00246.TypeSpace

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies in `arXiv:2305.00246`

Formalizes compiling counterexamples on genuine `RandomIFS` and Section 8 pre-type / type-space
carriers for the source statement discrepancies in Michel Dekking, Károly Simon, Balázs Székely,
and Nóra Szekeres, *The interior of randomly perturbed self-similar sets on the line*
(`arXiv:2305.00246`):

1. **Missing almost-surely qualifier in `\label{thm:main}`**:
   `Papers.arxiv_2305_00246.uniformTwoThirdsRIFS_counterexample_to_unquantified_main` shows that
   the zero-translation realization `ω₀ = fun _ _ ↦ 0` of `uniformTwoThirdsRIFS` (which has
   `1 < simDim`) lies in `goodSampleSet` yet produces the singleton attractor `{0}` with empty
   interior.
2. **Level-2 correlation failure of `differenceRIFS` in Proposition `\label{y46}`**:
   `Papers.arxiv_2305_00246.differenceErratumRIFS` is a `10000`-branch homogeneous RIFS with
   `1 / 2 < simDim < 1` and supporting interval `[-1, 102]`. On
   `H.goodSampleSet ×ˢ H.goodSampleSet`, the purely set-geometric functional
   `localMaxGap a (H.attractor ω₂ - H.attractor ω₁)` takes the same value within `0.001 * a` near
   `u = 1` and `u = 3`, whereas on a positive-probability event for
   `D := differenceRIFS differenceErratumRIFS ...` the values at `u = 3` and `u = 1` differ by at
   least `0.02 * a`, yielding `not_exists_measurePreserving_coupling_differenceRIFS`.
3. **Section 8 boundary omissions in Facts `\label{z27}`(a) and `\label{z26}`**:
   For `a = 1 / 4`, `t = ![0, 3]`, `θ = ![1 / 4, 1 / 4]`, `counterexample_fact_z27_a` verifies that
   `tildeAlpha a t θ = -(1 / 3)` is a left endpoint in `preTypeIterIntervals a t θ 1` missing from
   `(redIntervals a t θ 0).map Prod.snd`, and `counterexample_fact_z26` shows that `p.1 + ε` lies
   in `Ioo p.1 p.2 ∩ typeSpace a t θ ε` while falling outside
   `Ioo (p.1 + ε) (p.2 - ε) ∩ typeSpace a t θ ε`.

## Main declarations

- `Papers.arxiv_2305_00246.uniformTwoThirdsRIFS_counterexample_to_unquantified_main`
- `Papers.arxiv_2305_00246.differenceErratumRIFS`, `differenceErratumRIFS_simDim_bounds`,
  `differenceErratumRIFS_isSupportingInterval`, `differenceRIFS_erratum_isSupportingInterval`,
  `localMaxGap`, `differenceErratum_good_product_bound`,
  `differenceErratum_differenceRIFS_pos_prob`,
  `not_exists_measurePreserving_coupling_differenceRIFS`
- `Papers.arxiv_2305_00246.counterexample_fact_z27_a`, `counterexample_fact_z26`
-/

namespace Papers.arxiv_2305_00246

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Pointwise Topology

public section

/-! ### 1. Missing almost-surely qualifier in `\label{thm:main}` -/

/-- Counterexample to the unquantified statement of `\label{thm:main}`: `uniformTwoThirdsRIFS`
has similarity dimension strictly greater than `1`, yet the zero-translation realization
`ω₀ = fun _ _ ↦ 0` lies in `goodSampleSet` and has attractor `{0}` with empty interior. -/
theorem uniformTwoThirdsRIFS_counterexample_to_unquantified_main :
    1 < uniformTwoThirdsRIFS.simDim ∧
    let ω₀ : SampleSpace 2 := fun _ _ ↦ (0 : ℝ)
    ω₀ ∈ uniformTwoThirdsRIFS.goodSampleSet ∧
    uniformTwoThirdsRIFS.attractor ω₀ = {0} ∧
    interior (uniformTwoThirdsRIFS.attractor ω₀) = ∅ := by
  let ω₀ : SampleSpace 2 := fun _ _ ↦ (0 : ℝ)
  have hgood : ω₀ ∈ uniformTwoThirdsRIFS.goodSampleSet := by
    rw [RandomIFS.goodSampleSet_def]
    intro w i
    rw [show uniformTwoThirdsRIFS.t i = 0 from rfl, show uniformTwoThirdsRIFS.θ i = 1 / 4 from rfl]
    norm_num [ω₀]
  have hcod : ∀ seq : ℕ → Fin 2, uniformTwoThirdsRIFS.codingMap ω₀ seq = 0 := fun seq ↦ by
    rw [RandomIFS.codingMap_def]; simp [ω₀]
  have hattr : uniformTwoThirdsRIFS.attractor ω₀ = {0} := by
    rw [RandomIFS.attractor_def]; ext x
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ hcod s, fun hx ↦ ⟨fun _ ↦ 0, hx ▸ hcod _⟩⟩
  refine ⟨one_lt_simDim_uniformTwoThirdsRIFS, hgood, hattr, ?_⟩
  rw [hattr]; exact interior_singleton (0 : ℝ)

/-! ### 2. Level-2 correlation failure in Proposition `\label{y46}` -/

private def erratumT (i : Fin 10000) : ℝ :=
  if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 3 else if i.1 = 3 then 100 else 10

private noncomputable def erratumDensity (i : Fin 10000) (x : ℝ) : ℝ :=
  (Ioo (erratumT i - 1 / 100) (erratumT i + 1 / 100)).indicator (fun _ ↦ (50 : ℝ)) x

private lemma isOpenIntervalDensity_erratum (i : Fin 10000) :
    IsOpenIntervalDensity (erratumDensity i) (erratumT i) (1 / 100) := by
  rw [isOpenIntervalDensity_def]
  refine ⟨by norm_num,
    fun x hx ↦ by rw [erratumDensity, Set.indicator_of_mem hx]; norm_num,
    fun x hx ↦ by rw [erratumDensity, Set.indicator_of_notMem hx],
    (continuousOn_const (c := (50 : ℝ))).congr fun x hx ↦ by
      rw [erratumDensity, Set.indicator_of_mem hx],
    ⟨50, fun _ ⟨x, hx⟩ ↦ hx ▸ by
      by_cases h : x ∈ Ioo (erratumT i - 1 / 100) (erratumT i + 1 / 100)
      · rw [erratumDensity, Set.indicator_of_mem h]
      · rw [erratumDensity, Set.indicator_of_notMem h]; norm_num⟩, ?_⟩
  rw [show erratumDensity i =
      (Ioo (erratumT i - 1 / 100) (erratumT i + 1 / 100)).indicator (fun _ ↦ (50 : ℝ)) from rfl,
    integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le (by linarith)]
  ring

private lemma erratum_isProb (i : Fin 10000) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (erratumDensity i x)) :=
  (isOpenIntervalDensity_erratum i).isProbabilityMeasure_withDensity

/-- Explicit `10000`-branch homogeneous RIFS witnessing the level-2 joint-law discrepancy of
`differenceRIFS` in `\label{y46}`, with contraction ratio `a = 10⁻⁶`, half-width `θ = 10⁻²`,
and translation centers `{0, 1, 3, 100, 10}`. -/
noncomputable def differenceErratumRIFS : RandomIFS 10000 :=
  { r := fun _ ↦ (1 : ℝ) / 1000000
    t := erratumT
    θ := fun _ ↦ (1 : ℝ) / 100
    φ := erratumDensity
    law := Measure.pi fun i : Fin 10000 ↦
      volume.withDensity fun x ↦ ENNReal.ofReal (erratumDensity i x)
    isProb_law := by have _ := erratum_isProb; infer_instance
    r_ne_zero := fun _ ↦ by norm_num
    abs_r_lt_one := fun _ ↦ by norm_num
    isDensity := isOpenIntervalDensity_erratum
    marginal_law := fun i ↦ have _ := erratum_isProb; (measurePreserving_eval _ i).map_eq }

/-- Uniform contraction ratio of `differenceErratumRIFS`. -/
lemma differenceErratumRIFS_r (i : Fin 10000) :
    differenceErratumRIFS.r i = (1 : ℝ) / 1000000 := by rfl

private lemma differenceErratumRIFS_t (i : Fin 10000) :
    differenceErratumRIFS.t i = erratumT i := rfl

private lemma differenceErratumRIFS_θ (i : Fin 10000) :
    differenceErratumRIFS.θ i = (1 : ℝ) / 100 := rfl

private lemma differenceErratumRIFS_law :
    differenceErratumRIFS.law = Measure.pi fun i : Fin 10000 ↦
      volume.withDensity fun x ↦ ENNReal.ofReal (erratumDensity i x) := rfl

private lemma erratumT_cases (i : Fin 10000) :
    (i = 0 ∧ erratumT i = 0) ∨ (i = 1 ∧ erratumT i = 1) ∨
      (i = 2 ∧ erratumT i = 3) ∨ (i = 3 ∧ erratumT i = 100) ∨ erratumT i = 10 := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | n
  · exact Or.inl ⟨rfl, by simp [erratumT]⟩
  · exact Or.inr (Or.inl ⟨rfl, by simp [erratumT]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [erratumT]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [erratumT]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [erratumT]))))

private lemma erratumT_nonneg (i : Fin 10000) : 0 ≤ erratumT i := by
  dsimp only [erratumT]
  split_ifs <;> norm_num

private lemma erratumT_le_hundred (i : Fin 10000) : erratumT i ≤ 100 := by
  dsimp only [erratumT]
  split_ifs <;> norm_num

private lemma erratumT_le_ten_of_ne_three {i : Fin 10000} (hi : i ≠ 3) :
    erratumT i ≤ 10 := by
  rcases erratumT_cases i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | h <;>
    first | exact absurd rfl hi | linarith

private lemma three_le_erratumT_of_ne_zero_one {i : Fin 10000} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    3 ≤ erratumT i := by
  rcases erratumT_cases i with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;>
    first | exact absurd rfl h0 | exact absurd rfl h1 | linarith

private lemma erratumT_sub_near {i j : Fin 10000} {u : ℝ} {i₀ : Fin 10000}
    (hu : (u = 1 ∧ i₀ = 1) ∨ (u = 3 ∧ i₀ = 2))
    (h : |erratumT i - erratumT j - u| < 0.53) : i = i₀ ∧ j = 0 := by
  rw [abs_lt] at h
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases erratumT_cases i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | hi <;>
      rcases erratumT_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | hj <;>
      · rw [hi] at h; try rw [hj] at h
        first | exact ⟨rfl, rfl⟩ | (exfalso; linarith))

private lemma erratumT_sub_cases (i j : Fin 10000) :
    (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ erratumT i - erratumT j ≤ 97 := by
  by_cases hi : i = 3
  · by_cases hj0 : j = 0
    · exact Or.inl ⟨hi, hj0⟩
    · by_cases hj1 : j = 1
      · exact Or.inr (Or.inl ⟨hi, hj1⟩)
      · refine Or.inr (Or.inr ?_)
        have hti : erratumT i = 100 := by subst hi; simp [erratumT]
        linarith [three_le_erratumT_of_ne_zero_one hj0 hj1]
  · refine Or.inr (Or.inr ?_)
    linarith [erratumT_le_ten_of_ne_three hi, erratumT_nonneg j]

/-- The counterexample `differenceErratumRIFS` satisfies `1 / 2 < simDim < 1`. -/
theorem differenceErratumRIFS_simDim_bounds :
    1 / 2 < differenceErratumRIFS.simDim ∧ differenceErratumRIFS.simDim < 1 := by
  constructor
  · rw [differenceErratumRIFS.lt_simDim_iff (by norm_num)]
    have hsqrt : Real.sqrt 1000000 = 1000 := by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have hpow : ((1 : ℝ) / 1000000) ^ (1 / 2 : ℝ) = 1 / 1000 := by
      rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, hsqrt, one_div]
    simp_rw [differenceErratumRIFS_r]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000), hpow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · rw [differenceErratumRIFS.simDim_lt_iff (by norm_num)]
    simp_rw [differenceErratumRIFS_r]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000), Real.rpow_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- `[-1, 102]` is a supporting interval for `differenceErratumRIFS`. -/
theorem differenceErratumRIFS_isSupportingInterval :
    differenceErratumRIFS.IsSupportingInterval (-1) 102 := by
  rw [RandomIFS.isSupportingInterval_def]
  refine ⟨by norm_num, fun i d hd ↦ ?_⟩
  rw [differenceErratumRIFS_t, differenceErratumRIFS_θ] at hd
  rw [differenceErratumRIFS_r]
  have hlo : -0.01 < d := by linarith [hd.1, erratumT_nonneg i]
  have hhi : d < 100.01 := by linarith [hd.2, erratumT_le_hundred i]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `[-103, 103]` is a supporting interval for `differenceRIFS differenceErratumRIFS`. -/
theorem differenceRIFS_erratum_isSupportingInterval :
    (differenceRIFS differenceErratumRIFS (by norm_num : (0 : ℝ) < 1 / 1000000) (by norm_num)
      differenceErratumRIFS_r).IsSupportingInterval (-103) 103 := by
  rw [RandomIFS.isSupportingInterval_def]
  refine ⟨by norm_num, fun k d hd ↦ ?_⟩
  rw [differenceRIFS_t, differenceRIFS_θ, differenceErratumRIFS_t,
    differenceErratumRIFS_t, differenceErratumRIFS_θ, differenceErratumRIFS_θ] at hd
  rw [differenceRIFS_r]
  let p := finProdFinEquiv.symm k
  have hlo : -100.02 < d := by linarith [hd.1, erratumT_nonneg p.1, erratumT_le_hundred p.2]
  have hhi : d < 100.02 := by linarith [hd.2, erratumT_le_hundred p.1, erratumT_nonneg p.2]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Purely set-geometric functional measuring the gap between the top cluster of `K` in
`[u - 0.5, u + 0.5]` and its nearest lower neighbor at scale `a`. -/
@[expose] noncomputable def localMaxGap (a : ℝ) (K : Set ℝ) (u : ℝ) : ℝ :=
  let A := K ∩ Icc (u - 0.5) (u + 0.5)
  let M := sSup A
  sSup (A ∩ Icc (M - 0.5 * a) (M + 0.5 * a)) - sSup (A ∩ Icc (M - 1.5 * a) (M - 0.5 * a))

/-- Unfolding lemma for `localMaxGap`. -/
lemma localMaxGap_def (a : ℝ) (K : Set ℝ) (u : ℝ) :
    localMaxGap a K u =
      let A := K ∩ Icc (u - 0.5) (u + 0.5)
      let M := sSup A
      sSup (A ∩ Icc (M - 0.5 * a) (M + 0.5 * a)) -
        sSup (A ∩ Icc (M - 1.5 * a) (M - 0.5 * a)) := rfl

private lemma localMaxGap_approx {a u c₁ c₂ δ : ℝ} {K : Set ℝ}
    (hδa : 6 * δ < 0.01 * a) (hc_lo : 0.95 * a ≤ c₁ - c₂) (hc_hi : c₁ - c₂ ≤ 1.05 * a)
    (hx₁ : ∃ x₁ ∈ K ∩ Icc (u - 0.5) (u + 0.5), |x₁ - c₁| ≤ δ)
    (hx₂ : ∃ x₂ ∈ K ∩ Icc (u - 0.5) (u + 0.5), |x₂ - c₂| ≤ δ)
    (hpart : ∀ x ∈ K ∩ Icc (u - 0.5) (u + 0.5),
      |x - c₁| ≤ δ ∨ |x - c₂| ≤ δ ∨ x < c₁ - 2 * a) :
    |localMaxGap a K u - (c₁ - c₂)| ≤ 2 * δ := by
  let A : Set ℝ := K ∩ Icc (u - 0.5) (u + 0.5)
  let M : ℝ := sSup A
  have hBdd : BddAbove A := ⟨u + 0.5, fun _ hx ↦ hx.2.2⟩
  rcases hx₁ with ⟨x₁, hx₁A, hx₁c⟩
  rcases hx₂ with ⟨x₂, hx₂A, hx₂c⟩
  have hx₁_abs := abs_le.1 hx₁c
  have hx₂_abs := abs_le.1 hx₂c
  have hM_lo : c₁ - δ ≤ M := le_trans (by linarith) (le_csSup hBdd hx₁A)
  have hM_hi : M ≤ c₁ + δ := csSup_le ⟨x₁, hx₁A⟩ fun x hxA ↦ by
    rcases hpart x hxA with h1 | h2 | h3
    · linarith [(abs_le.1 h1).2]
    · linarith [(abs_le.1 h2).2]
    · linarith
  let A₁ : Set ℝ := A ∩ Icc (M - 0.5 * a) (M + 0.5 * a)
  have hBdd₁ : BddAbove A₁ := ⟨M + 0.5 * a, fun _ hx ↦ hx.2.2⟩
  have hx₁A₁ : x₁ ∈ A₁ := ⟨hx₁A, by linarith, by linarith⟩
  have hA₁_lo : c₁ - δ ≤ sSup A₁ := le_trans (by linarith) (le_csSup hBdd₁ hx₁A₁)
  have hA₁_hi : sSup A₁ ≤ c₁ + δ := csSup_le ⟨x₁, hx₁A₁⟩ fun x ⟨hxA, hxI⟩ ↦ by
    rcases hpart x hxA with h1 | h2 | h3
    · linarith [(abs_le.1 h1).2]
    · exfalso; linarith [(abs_le.1 h2).2, hxI.1]
    · exfalso; linarith [hxI.1]
  let A₂ : Set ℝ := A ∩ Icc (M - 1.5 * a) (M - 0.5 * a)
  have hBdd₂ : BddAbove A₂ := ⟨M - 0.5 * a, fun _ hx ↦ hx.2.2⟩
  have hx₂A₂ : x₂ ∈ A₂ := ⟨hx₂A, by linarith, by linarith⟩
  have hA₂_lo : c₂ - δ ≤ sSup A₂ := le_trans (by linarith) (le_csSup hBdd₂ hx₂A₂)
  have hA₂_hi : sSup A₂ ≤ c₂ + δ := csSup_le ⟨x₂, hx₂A₂⟩ fun x ⟨hxA, hxI⟩ ↦ by
    rcases hpart x hxA with h1 | h2 | h3
    · exfalso; linarith [(abs_le.1 h1).1, hxI.2]
    · linarith [(abs_le.1 h2).2]
    · exfalso; linarith [hxI.1]
  rw [localMaxGap_def]
  dsimp only
  change |sSup A₁ - sSup A₂ - (c₁ - c₂)| ≤ 2 * δ
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma codingMap_two_steps {L : ℕ} {F : RandomIFS L} {a α β : ℝ}
    (hr : ∀ i, F.r i = a) (hS : F.IsSupportingInterval α β)
    {ω : SampleSpace L} (hω : ω ∈ F.goodSampleSet) (seq : ℕ → Fin L) :
    ∃ z ∈ Icc α β,
      F.codingMap ω seq = ω [] (seq 0) + a * ω [seq 0] (seq 1) + a ^ 2 * z := by
  have hz_mem :
      F.codingMap (shiftSample ω (RandomIFS.seqPrefix seq 2)) (fun k ↦ seq (2 + k)) ∈ Icc α β :=
    F.codingMap_mem_Icc hS (F.shiftSample_mem_goodSampleSet hω _) _
  have hp2 : RandomIFS.seqPrefix seq 2 = [seq 0, seq 1] := by
    rw [RandomIFS.seqPrefix_succ, RandomIFS.seqPrefix_succ, RandomIFS.seqPrefix_zero]
    rfl
  rw [hp2] at hz_mem
  refine ⟨_, hz_mem, ?_⟩
  have hrec := F.codingMap_eq_iterMap hω seq 2
  rw [hp2, F.iterMap_def, F.rWord_cons, F.rWord_cons, F.rWord_nil,
    F.TWord_cons, F.TWord_cons, F.TWord_nil, hr, hr] at hrec
  simp only [shiftSample_def, List.singleton_append] at hrec
  rw [hrec]
  ring

private lemma sq_mul_abs_le {a z M : ℝ} (hz : z ∈ Icc (-M) M) :
    |a ^ 2 * z| ≤ M * a ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  simpa [mul_comm] using
    mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩) (sq_nonneg a)

private lemma erratum_pair_dist_lt {a₁ a₂ b₁ b₂ : ℝ}
    (h1 : |a₁ - b₁| < 1 / 100) (h2 : |a₂ - b₂| < 1 / 100) :
    |(a₁ - a₂) - (b₁ - b₂)| < 1 / 50 := by
  rw [abs_lt] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

private lemma erratum_sub_abs_lt {v : ℝ} {i₁ i₂ : Fin 10000}
    (hv : |v - (erratumT i₁ - erratumT i₂)| < 1 / 50) : |v| < 100.02 := by
  rw [abs_lt] at hv ⊢
  exact ⟨by linarith [erratumT_nonneg i₁, erratumT_le_hundred i₂],
    by linarith [erratumT_le_hundred i₁, erratumT_nonneg i₂]⟩

private lemma erratum_two_step_err {a B B₀ T z : ℝ} (ha : a = 1 / 1000000)
    (hB : |B - B₀| < 1 / 50) (hT : |T| < 100.02) (hz : z ∈ Icc (-103 : ℝ) 103) :
    |(B + a * T + a ^ 2 * z) - B₀| < 0.03 := by
  have haz : |a ^ 2 * z| ≤ 103 * a ^ 2 := sq_mul_abs_le hz
  have ha0 : (0 : ℝ) < a := by rw [ha]; norm_num
  have h1 : |(B + a * T + a ^ 2 * z) - B₀| ≤ |B - B₀| + a * |T| + |a ^ 2 * z| := by
    calc |(B + a * T + a ^ 2 * z) - B₀|
        = |(B - B₀) + (a * T + a ^ 2 * z)| := by ring_nf
      _ ≤ |B - B₀| + |a * T + a ^ 2 * z| := abs_add_le _ _
      _ ≤ |B - B₀| + (|a * T| + |a ^ 2 * z|) := add_le_add le_rfl (abs_add_le _ _)
      _ = |B - B₀| + a * |T| + |a ^ 2 * z| := by rw [abs_mul, abs_of_pos ha0]; ring
  subst ha
  have hsq : 103 * ((1 : ℝ) / 1000000) ^ 2 < 0.001 := by norm_num
  linarith

private lemma erratum_center_dist {a B B₀ T z u x : ℝ} (ha : a = 1 / 1000000)
    (hx : x = B + a * T + a ^ 2 * z) (hB : |B - B₀| < 1 / 50) (hT : |T| < 100.02)
    (hz : z ∈ Icc (-103 : ℝ) 103) (hxI : x ∈ Icc (u - 0.5) (u + 0.5)) :
    |B₀ - u| < 0.53 := by
  have hxB := erratum_two_step_err ha hB hT hz
  rw [← hx, abs_sub_comm] at hxB
  have hxu : |x - u| ≤ 0.5 := abs_le.2 ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  linarith [abs_sub_le B₀ x u]

private lemma gap_lt_of_sep {a B T₁ T₂ az : ℝ} (ha : a = 1 / 1000000)
    (h1 : 99.98 < T₁) (h2 : T₂ < 97.02) (haz : az ≤ 103 * a ^ 2) :
    B + a * T₂ + az < B + a * T₁ - 2 * a := by
  subst ha
  have hsq : 103 * ((1 : ℝ) / 1000000) ^ 2 < 0.5 * (1 / 1000000) := by norm_num
  linarith

private lemma diff_attractor_localMaxGap_bound
    {ω₁ ω₂ : SampleSpace 10000} (hω₁ : ω₁ ∈ differenceErratumRIFS.goodSampleSet)
    (hω₂ : ω₂ ∈ differenceErratumRIFS.goodSampleSet)
    {u : ℝ} {i₀ : Fin 10000} (hu : (u = 1 ∧ i₀ = 1) ∨ (u = 3 ∧ i₀ = 2)) :
    let a : ℝ := 1 / 1000000
    |localMaxGap a (differenceErratumRIFS.attractor ω₂ - differenceErratumRIFS.attractor ω₁) u -
      a * (ω₁ [0] 1 - ω₁ [0] 0)| ≤ 206 * a ^ 2 := by
  let H := differenceErratumRIFS
  let a : ℝ := 1 / 1000000
  let c₁ : ℝ := (ω₂ [] i₀ - ω₁ [] 0) + a * (ω₂ [i₀] 3 - ω₁ [0] 0)
  let c₂ : ℝ := (ω₂ [] i₀ - ω₁ [] 0) + a * (ω₂ [i₀] 3 - ω₁ [0] 1)
  have hc_diff : c₁ - c₂ = a * (ω₁ [0] 1 - ω₁ [0] 0) := by dsimp [c₁, c₂]; ring
  have hω_bound : ∀ {ω : SampleSpace 10000}, ω ∈ H.goodSampleSet → ∀ w i,
      |ω w i - erratumT i| < 1 / 100 := fun hω w i ↦ by
    rw [RandomIFS.goodSampleSet_def] at hω
    have hmem := hω w i
    rw [differenceErratumRIFS_t, differenceErratumRIFS_θ] at hmem
    exact abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have h10 := hω_bound hω₁ [0] 0
  have h11 := hω_bound hω₁ [0] 1
  have h23 := hω_bound hω₂ [i₀] 3
  have ht0 : erratumT 0 = 0 := by simp [erratumT]
  have ht1 : erratumT 1 = 1 := by simp [erratumT]
  have ht3 : erratumT 3 = 100 := by simp [erratumT]
  have hc_lo : 0.95 * a ≤ c₁ - c₂ := by
    rw [hc_diff]; nlinarith [(abs_lt.1 h10).2, (abs_lt.1 h11).1, ht0, ht1]
  have hc_hi : c₁ - c₂ ≤ 1.05 * a := by
    rw [hc_diff]; nlinarith [(abs_lt.1 h10).1, (abs_lt.1 h11).2, ht0, ht1]
  have hti₀ : erratumT i₀ - erratumT 0 = u := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [erratumT]
  have hpoint : ∀ seq₂ seq₁ : ℕ → Fin 10000,
      ∃ z ∈ Icc (-103 : ℝ) 103,
        H.codingMap ω₂ seq₂ - H.codingMap ω₁ seq₁ =
          (ω₂ [] (seq₂ 0) - ω₁ [] (seq₁ 0)) +
            a * (ω₂ [seq₂ 0] (seq₂ 1) - ω₁ [seq₁ 0] (seq₁ 1)) + a ^ 2 * z := by
    intro seq₂ seq₁
    obtain ⟨z₂, hz₂, h₂⟩ := codingMap_two_steps differenceErratumRIFS_r
      differenceErratumRIFS_isSupportingInterval hω₂ seq₂
    obtain ⟨z₁, hz₁, h₁⟩ := codingMap_two_steps differenceErratumRIFS_r
      differenceErratumRIFS_isSupportingInterval hω₁ seq₁
    refine ⟨z₂ - z₁, ⟨by linarith [hz₂.1, hz₁.2], by linarith [hz₂.2, hz₁.1]⟩, ?_⟩
    rw [h₂, h₁]; ring
  have hwitness : ∀ j₂ j₁ : Fin 10000,
      let seq₂ : ℕ → Fin 10000 := fun k ↦ if k = 0 then i₀ else j₂
      let seq₁ : ℕ → Fin 10000 := fun k ↦ if k = 0 then 0 else j₁
      let x := H.codingMap ω₂ seq₂ - H.codingMap ω₁ seq₁
      x ∈ (H.attractor ω₂ - H.attractor ω₁) ∩ Icc (u - 0.5) (u + 0.5) ∧
      |x - ((ω₂ [] i₀ - ω₁ [] 0) + a * (ω₂ [i₀] j₂ - ω₁ [0] j₁))| ≤ 103 * a ^ 2 := by
    intro j₂ j₁ seq₂ seq₁ x
    obtain ⟨z, hz, hx⟩ := hpoint seq₂ seq₁
    have hx' : x = (ω₂ [] i₀ - ω₁ [] 0) + a * (ω₂ [i₀] j₂ - ω₁ [0] j₁) + a ^ 2 * z := by
      simpa [x, seq₂, seq₁] using hx
    have hroot : |(ω₂ [] i₀ - ω₁ [] 0) - u| < 1 / 50 :=
      hti₀ ▸ erratum_pair_dist_lt (hω_bound hω₂ [] i₀) (hω_bound hω₁ [] 0)
    have hlev := erratum_sub_abs_lt
      (erratum_pair_dist_lt (hω_bound hω₂ [i₀] j₂) (hω_bound hω₁ [0] j₁))
    have hx_err : |x - u| < 0.03 := hx'.symm ▸ erratum_two_step_err rfl hroot hlev hz
    refine ⟨⟨?_, ⟨by linarith [(abs_lt.1 hx_err).1], by linarith [(abs_lt.1 hx_err).2]⟩⟩, ?_⟩
    · rw [Set.mem_sub]; exact ⟨_, ⟨seq₂, rfl⟩, _, ⟨seq₁, rfl⟩, rfl⟩
    · rw [hx', add_sub_cancel_left]; exact sq_mul_abs_le hz
  obtain ⟨hx₁A, hx₁c⟩ := hwitness 3 0
  obtain ⟨hx₂A, hx₂c⟩ := hwitness 3 1
  have hpart : ∀ x ∈ (H.attractor ω₂ - H.attractor ω₁) ∩ Icc (u - 0.5) (u + 0.5),
      |x - c₁| ≤ 103 * a ^ 2 ∨ |x - c₂| ≤ 103 * a ^ 2 ∨ x < c₁ - 2 * a := by
    intro x ⟨hxK, hxI⟩
    rw [Set.mem_sub] at hxK
    rcases hxK with ⟨_, ⟨seq₂, rfl⟩, _, ⟨seq₁, rfl⟩, rfl⟩
    obtain ⟨z, hz, hx⟩ := hpoint seq₂ seq₁
    have hroot := erratum_pair_dist_lt (hω_bound hω₂ [] (seq₂ 0)) (hω_bound hω₁ [] (seq₁ 0))
    have hlev := erratum_pair_dist_lt
      (hω_bound hω₂ [seq₂ 0] (seq₂ 1)) (hω_bound hω₁ [seq₁ 0] (seq₁ 1))
    have hdiff_t : |(erratumT (seq₂ 0) - erratumT (seq₁ 0)) - u| < 0.53 :=
      erratum_center_dist rfl hx hroot (erratum_sub_abs_lt hlev) hz hxI
    obtain ⟨hs20, hs10⟩ := erratumT_sub_near hu hdiff_t
    rw [hs20] at hx hlev; rw [hs10] at hx hlev
    rcases erratumT_sub_cases (seq₂ 1) (seq₁ 1) with ⟨hs21, hs11⟩ | ⟨hs21, hs11⟩ | hle97
    · refine Or.inl ?_
      rw [hx, hs21, hs11]; dsimp [c₁]; rw [add_sub_cancel_left]; exact sq_mul_abs_le hz
    · refine Or.inr (Or.inl ?_)
      rw [hx, hs21, hs11]; dsimp [c₂]; rw [add_sub_cancel_left]; exact sq_mul_abs_le hz
    · refine Or.inr (Or.inr ?_)
      have h_top : 99.98 < ω₂ [i₀] 3 - ω₁ [0] 0 := by
        linarith [(abs_lt.1 h23).1, (abs_lt.1 h10).2, ht3, ht0]
      have h_cur : ω₂ [i₀] (seq₂ 1) - ω₁ [0] (seq₁ 1) < 97.02 := by
        linarith [(abs_lt.1 hlev).2, hle97]
      have h_az : a ^ 2 * z ≤ 103 * a ^ 2 := by
        linarith [(abs_le.1 (sq_mul_abs_le (a := a) hz)).2]
      rw [hx]; exact gap_lt_of_sep rfl h_top h_cur h_az
  have happrox := localMaxGap_approx (by norm_num [a]) hc_lo hc_hi
    ⟨_, hx₁A, hx₁c⟩ ⟨_, hx₂A, hx₂c⟩ hpart
  rw [hc_diff] at happrox
  exact happrox.trans_eq (by ring)

/-- On `H.goodSampleSet ×ˢ H.goodSampleSet` (which has probability `1`), the difference between
`localMaxGap a (H.attractor ω₂ - H.attractor ω₁) 3` and
`localMaxGap a (H.attractor ω₂ - H.attractor ω₁) 1` is bounded by `0.001 * a`. -/
theorem differenceErratum_good_product_bound :
    let H := differenceErratumRIFS
    let a : ℝ := 1 / 1000000
    ∀ p ∈ H.goodSampleSet ×ˢ H.goodSampleSet,
      |localMaxGap a (H.attractor p.2 - H.attractor p.1) 3 -
        localMaxGap a (H.attractor p.2 - H.attractor p.1) 1| ≤ 0.001 * a := by
  intro H a ⟨ω₁, ω₂⟩ ⟨hω₁, hω₂⟩
  have h3 := diff_attractor_localMaxGap_bound hω₁ hω₂ (u := 3) (i₀ := 2) (Or.inr ⟨rfl, rfl⟩)
  have h1 := diff_attractor_localMaxGap_bound hω₁ hω₂ (u := 1) (i₀ := 1) (Or.inl ⟨rfl, rfl⟩)
  have htri := abs_sub_le (localMaxGap a (H.attractor ω₂ - H.attractor ω₁) 3)
    (a * (ω₁ [0] 1 - ω₁ [0] 0)) (localMaxGap a (H.attractor ω₂ - H.attractor ω₁) 1)
  rw [abs_sub_comm (a * (ω₁ [0] 1 - ω₁ [0] 0))] at htri
  norm_num [a] at h3 h1 ⊢
  linarith

private lemma differenceRIFS_attractor_localMaxGap_bound
    {ω : SampleSpace (10000 * 10000)}
    (hω : ω ∈ (differenceRIFS differenceErratumRIFS (by norm_num : (0 : ℝ) < 1 / 1000000)
      (by norm_num) differenceErratumRIFS_r).goodSampleSet)
    {u : ℝ} {i₀ : Fin 10000} (hu : (u = 1 ∧ i₀ = 1) ∨ (u = 3 ∧ i₀ = 2)) :
    let H := differenceErratumRIFS
    let a : ℝ := 1 / 1000000
    let D := differenceRIFS H (by norm_num : (0 : ℝ) < a) (by norm_num) differenceErratumRIFS_r
    let e := finProdFinEquiv (m := 10000) (n := 10000)
    let k₀ := e (i₀, 0)
    |localMaxGap a (D.attractor ω) u - a * (ω [k₀] (e (3, 0)) - ω [k₀] (e (3, 1)))| ≤
      206 * a ^ 2 := by
  intro H a D e k₀
  let k30 := e (3, 0)
  let k31 := e (3, 1)
  let c₁ : ℝ := ω [] k₀ + a * ω [k₀] k30
  let c₂ : ℝ := ω [] k₀ + a * ω [k₀] k31
  have hc_diff : c₁ - c₂ = a * (ω [k₀] k30 - ω [k₀] k31) := by dsimp [c₁, c₂]; ring
  have hrD : ∀ k, D.r k = a := fun k ↦ differenceRIFS_r _ _ _ _ k
  have hω_bound : ∀ w k,
      |ω w k - (erratumT (e.symm k).1 - erratumT (e.symm k).2)| < 1 / 50 := by
    intro w k
    rw [RandomIFS.goodSampleSet_def] at hω
    have hmem := hω w k
    rw [differenceRIFS_t, differenceRIFS_θ, differenceErratumRIFS_t, differenceErratumRIFS_t,
      differenceErratumRIFS_θ, differenceErratumRIFS_θ] at hmem
    exact abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hk30_symm : e.symm k30 = (3, 0) := e.symm_apply_apply _
  have hk31_symm : e.symm k31 = (3, 1) := e.symm_apply_apply _
  have hk0_symm : e.symm k₀ = (i₀, 0) := e.symm_apply_apply _
  have h30 := hω_bound [k₀] k30
  have h31 := hω_bound [k₀] k31
  rw [hk30_symm] at h30; rw [hk31_symm] at h31
  have ht30 : erratumT 3 - erratumT 0 = 100 := by simp [erratumT]
  have ht31 : erratumT 3 - erratumT 1 = 99 := by simp [erratumT]; norm_num
  have hc_lo : 0.95 * a ≤ c₁ - c₂ := by
    rw [hc_diff]; nlinarith [(abs_lt.1 h30).1, (abs_lt.1 h31).2, ht30, ht31]
  have hc_hi : c₁ - c₂ ≤ 1.05 * a := by
    rw [hc_diff]; nlinarith [(abs_lt.1 h30).2, (abs_lt.1 h31).1, ht30, ht31]
  have hti₀ : erratumT i₀ - erratumT 0 = u := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [erratumT]
  have hpoint : ∀ s : ℕ → Fin (10000 * 10000),
      ∃ z ∈ Icc (-103 : ℝ) 103,
        D.codingMap ω s = ω [] (s 0) + a * ω [s 0] (s 1) + a ^ 2 * z :=
    fun s ↦ codingMap_two_steps hrD differenceRIFS_erratum_isSupportingInterval hω s
  have hwitness : ∀ k₁ : Fin (10000 * 10000),
      let s : ℕ → Fin (10000 * 10000) := fun n ↦ if n = 0 then k₀ else k₁
      let x := D.codingMap ω s
      x ∈ D.attractor ω ∩ Icc (u - 0.5) (u + 0.5) ∧
      |x - (ω [] k₀ + a * ω [k₀] k₁)| ≤ 103 * a ^ 2 := by
    intro k₁ s x
    obtain ⟨z, hz, hx⟩ := hpoint s
    have hx' : x = ω [] k₀ + a * ω [k₀] k₁ + a ^ 2 * z := by simpa [x, s] using hx
    have hroot := hω_bound [] k₀
    rw [hk0_symm, hti₀] at hroot
    have hx_err : |x - u| < 0.03 :=
      hx'.symm ▸ erratum_two_step_err rfl hroot (erratum_sub_abs_lt (hω_bound [k₀] k₁)) hz
    refine ⟨⟨⟨s, rfl⟩, ⟨by linarith [(abs_lt.1 hx_err).1],
      by linarith [(abs_lt.1 hx_err).2]⟩⟩, ?_⟩
    rw [hx', add_sub_cancel_left]; exact sq_mul_abs_le hz
  obtain ⟨hx₁A, hx₁c⟩ := hwitness k30
  obtain ⟨hx₂A, hx₂c⟩ := hwitness k31
  have hpart : ∀ x ∈ D.attractor ω ∩ Icc (u - 0.5) (u + 0.5),
      |x - c₁| ≤ 103 * a ^ 2 ∨ |x - c₂| ≤ 103 * a ^ 2 ∨ x < c₁ - 2 * a := by
    intro x ⟨hxK, hxI⟩
    rcases hxK with ⟨s, rfl⟩
    obtain ⟨z, hz, hx⟩ := hpoint s
    have hroot := hω_bound [] (s 0)
    have hlev := hω_bound [s 0] (s 1)
    have hdiff_t : |(erratumT (e.symm (s 0)).1 - erratumT (e.symm (s 0)).2) - u| < 0.53 :=
      erratum_center_dist rfl hx hroot (erratum_sub_abs_lt hlev) hz hxI
    have hp0 := erratumT_sub_near hu hdiff_t
    have hs0_eq : s 0 = k₀ := e.symm.injective (Prod.ext hp0.1 hp0.2 |>.trans hk0_symm.symm)
    rw [hs0_eq] at hx hlev
    rcases erratumT_sub_cases (e.symm (s 1)).1 (e.symm (s 1)).2 with
      ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | hle97
    · refine Or.inl ?_
      have hs1 : s 1 = k30 := e.symm.injective (Prod.ext hp1 hp2 |>.trans hk30_symm.symm)
      rw [hx, hs1]; dsimp [c₁]; rw [add_sub_cancel_left]; exact sq_mul_abs_le hz
    · refine Or.inr (Or.inl ?_)
      have hs1 : s 1 = k31 := e.symm.injective (Prod.ext hp1 hp2 |>.trans hk31_symm.symm)
      rw [hx, hs1]; dsimp [c₂]; rw [add_sub_cancel_left]; exact sq_mul_abs_le hz
    · refine Or.inr (Or.inr ?_)
      have h_top : 99.98 < ω [k₀] k30 := by linarith [(abs_lt.1 h30).1, ht30]
      have h_cur : ω [k₀] (s 1) < 97.02 := by linarith [(abs_lt.1 hlev).2, hle97]
      have h_az : a ^ 2 * z ≤ 103 * a ^ 2 := by
        linarith [(abs_le.1 (sq_mul_abs_le (a := a) hz)).2]
      rw [hx]; exact gap_lt_of_sep rfl h_top h_cur h_az
  have happrox := localMaxGap_approx (by norm_num [a]) hc_lo hc_hi
    ⟨_, hx₁A, hx₁c⟩ ⟨_, hx₂A, hx₂c⟩ hpart
  rw [hc_diff] at happrox
  exact happrox.trans_eq (by ring)

private lemma withDensity_erratum_Ioo_pos (i : Fin 10000) {l r : ℝ} (hlr : l < r)
    (hlo : erratumT i - 1 / 100 ≤ l) (hhi : r ≤ erratumT i + 1 / 100) :
    0 < (volume.withDensity fun x ↦ ENNReal.ofReal (erratumDensity i x)) (Ioo l r) := by
  rw [withDensity_apply _ measurableSet_Ioo,
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      have hmem : x ∈ Ioo (erratumT i - 1 / 100) (erratumT i + 1 / 100) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [erratumDensity, Set.indicator_of_mem hmem],
    setLIntegral_const]
  exact ENNReal.mul_pos (by simp)
    (ne_of_gt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hlr)))

private lemma finset_prod_pos_ennreal {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun x ↦ 0 < x) (fun _ _ ha hb ↦ ENNReal.mul_pos (ne_of_gt ha)
    (ne_of_gt hb)) zero_lt_one hf

private lemma differenceErratumRIFS_law_box_pos
    {l₀ r₀ l₁ r₁ : ℝ} (h0 : l₀ < r₀) (h1 : l₁ < r₁)
    (h0_lo : (-1 / 100 : ℝ) ≤ l₀) (h0_hi : r₀ ≤ 1 / 100)
    (h1_lo : (99 / 100 : ℝ) ≤ l₁) (h1_hi : r₁ ≤ 101 / 100) :
    let H := differenceErratumRIFS
    0 < (differenceRIFS H (by norm_num : (0 : ℝ) < 1 / 1000000) (by norm_num)
      differenceErratumRIFS_r).law
      {v | v (finProdFinEquiv (3, 0)) - v (finProdFinEquiv (3, 1)) ∈
          Ioo (l₁ - r₀) (r₁ - l₀)} := by
  intro H
  let D := differenceRIFS H (by norm_num : (0 : ℝ) < 1 / 1000000) (by norm_num)
    differenceErratumRIFS_r
  let e := finProdFinEquiv (m := 10000) (n := 10000)
  let pairMap : (Fin 10000 → ℝ) × (Fin 10000 → ℝ) → (Fin (10000 * 10000) → ℝ) :=
    fun q k ↦ q.1 (e.symm k).1 - q.2 (e.symm k).2
  let E : Set (Fin (10000 * 10000) → ℝ) :=
    {v | v (e (3, 0)) - v (e (3, 1)) ∈ Ioo (l₁ - r₀) (r₁ - l₀)}
  have hpair_meas : Measurable pairMap := measurable_pi_iff.2 fun k ↦
    ((measurable_pi_apply (e.symm k).1).comp measurable_fst).sub
      ((measurable_pi_apply (e.symm k).2).comp measurable_snd)
  have hE_meas : MeasurableSet E := measurableSet_Ioo.preimage
    ((measurable_pi_apply (e (3, 0))).sub (measurable_pi_apply (e (3, 1))))
  have hDlaw : D.law = (H.law.prod H.law).map pairMap := rfl
  let S : Fin 10000 → Set ℝ := fun i ↦
    if i.1 = 0 then Ioo l₀ r₀ else if i.1 = 1 then Ioo l₁ r₁ else Set.univ
  have hsub : (Set.univ : Set (Fin 10000 → ℝ)) ×ˢ Set.univ.pi S ⊆ pairMap ⁻¹' E := by
    intro q ⟨_, hq2⟩
    have hq20 : q.2 0 ∈ Ioo l₀ r₀ := by simpa [S] using hq2 0 trivial
    have hq21 : q.2 1 ∈ Ioo l₁ r₁ := by simpa [S] using hq2 1 trivial
    simp only [mem_preimage, E, mem_ofPred_eq, pairMap, e.symm_apply_apply]
    exact ⟨by linarith [hq20.2, hq21.1], by linarith [hq20.1, hq21.2]⟩
  have h_pos_pi : 0 < H.law (Set.univ.pi S) := by
    have _ := erratum_isProb
    have hpi : H.law = Measure.pi fun i : Fin 10000 ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (erratumDensity i x) := differenceErratumRIFS_law
    rw [hpi, Measure.pi_pi]
    refine finset_prod_pos_ennreal Finset.univ fun i _ ↦ ?_
    dsimp only [S]
    split_ifs with hi0 hi1
    · have : i = 0 := Fin.ext hi0; subst this
      have ht0 : erratumT 0 = 0 := by simp [erratumT]
      exact withDensity_erratum_Ioo_pos 0 h0 (by linarith) (by linarith)
    · have : i = 1 := Fin.ext hi1; subst this
      have ht1 : erratumT 1 = 1 := by simp [erratumT]
      exact withDensity_erratum_Ioo_pos 1 h1 (by linarith) (by linarith)
    · rw [measure_univ]; exact zero_lt_one
  calc (0 : ℝ≥0∞) < H.law Set.univ * H.law (Set.univ.pi S) := by
        have _ := H.isProb_law
        simpa [measure_univ] using h_pos_pi
    _ = (H.law.prod H.law) (Set.univ ×ˢ Set.univ.pi S) := (Measure.prod_prod _ _).symm
    _ ≤ (H.law.prod H.law) (pairMap ⁻¹' E) := measure_mono hsub
    _ = D.law E := by rw [hDlaw, Measure.map_apply hpair_meas hE_meas]

/-- The event `E₀` where `D := differenceRIFS differenceErratumRIFS ...` has oppositely shifted
level-2 separations at branches `[e (2, 0)]` and `[e (1, 0)]` has strictly positive
`D.probMeasure`-measure, and on `E₀ ∩ D.goodSampleSet` the `localMaxGap` values at `3` and `1`
differ by at least `0.02 * a`. -/
theorem differenceErratum_differenceRIFS_pos_prob :
    let H := differenceErratumRIFS
    let a : ℝ := 1 / 1000000
    let D := differenceRIFS H (by norm_num : (0 : ℝ) < a) (by norm_num) differenceErratumRIFS_r
    let e := finProdFinEquiv (m := 10000) (n := 10000)
    let E₀ : Set (SampleSpace (10000 * 10000)) :=
      {ω | 1.015 < ω [e (2, 0)] (e (3, 0)) - ω [e (2, 0)] (e (3, 1)) ∧
           ω [e (1, 0)] (e (3, 0)) - ω [e (1, 0)] (e (3, 1)) < 0.985}
    0 < D.probMeasure E₀ ∧
      ∀ ω ∈ E₀ ∩ D.goodSampleSet,
        0.02 * a ≤ |localMaxGap a (D.attractor ω) 3 - localMaxGap a (D.attractor ω) 1| := by
  intro H a D e E₀
  let k20 := e (2, 0); let k10 := e (1, 0); let k30 := e (3, 0); let k31 := e (3, 1)
  constructor
  · let B₁ : Set (Fin (10000 * 10000) → ℝ) := {v | 1.015 < v k30 - v k31}
    let B₂ : Set (Fin (10000 * 10000) → ℝ) := {v | v k30 - v k31 < 0.985}
    have hB₁_meas : MeasurableSet B₁ :=
      measurableSet_Ioi.preimage ((measurable_pi_apply k30).sub (measurable_pi_apply k31))
    have hB₂_meas : MeasurableSet B₂ :=
      measurableSet_Iio.preimage ((measurable_pi_apply k30).sub (measurable_pi_apply k31))
    have hE₀_eq : E₀ = (fun ω : SampleSpace (10000 * 10000) ↦ ω [k20]) ⁻¹' B₁ ∩
        (fun ω : SampleSpace (10000 * 10000) ↦ ω [k10]) ⁻¹' B₂ := rfl
    have hne : ([k20] : List (Fin (10000 * 10000))) ≠ [k10] := fun h ↦ by
      have hp := congrArg (fun k ↦ (e.symm k).1.1) (List.head_eq_of_cons_eq h)
      simp only [k20, k10, e.symm_apply_apply] at hp; norm_num at hp
    have hind : IndepFun (fun ω : SampleSpace (10000 * 10000) ↦ ω [k20])
        (fun ω ↦ ω [k10]) D.probMeasure :=
      (D.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x)
        fun _ ↦ measurable_id).indepFun hne
    have hsplit : D.probMeasure E₀ = D.law B₁ * D.law B₂ := by
      rw [hE₀_eq, hind.measure_inter_preimage_eq_mul B₁ B₂ hB₁_meas hB₂_meas]
      have heval : ∀ w : List (Fin (10000 * 10000)),
          D.probMeasure.map (fun ω : SampleSpace (10000 * 10000) ↦ ω w) = D.law := fun w ↦ by
        rw [D.probMeasure_def, Measure.infinitePi_map_eval]
      rw [← Measure.map_apply (measurable_pi_apply [k20]) hB₁_meas, heval [k20],
        ← Measure.map_apply (measurable_pi_apply [k10]) hB₂_meas, heval [k10]]
    have hB₁_pos : 0 < D.law B₁ := lt_of_lt_of_le
      (differenceErratumRIFS_law_box_pos (l₀ := -0.01) (r₀ := -0.008) (l₁ := 1.008) (r₁ := 1.01)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (measure_mono fun v hv ↦ by
        simp only [mem_ofPred_eq, mem_Ioo] at hv; exact lt_trans (by norm_num) hv.1)
    have hB₂_pos : 0 < D.law B₂ := lt_of_lt_of_le
      (differenceErratumRIFS_law_box_pos (l₀ := 0.008) (r₀ := 0.01) (l₁ := 0.99) (r₁ := 0.992)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (measure_mono fun v hv ↦ by
        simp only [mem_ofPred_eq, mem_Ioo] at hv; exact lt_trans hv.2 (by norm_num))
    rw [hsplit]
    exact ENNReal.mul_pos (ne_of_gt hB₁_pos) (ne_of_gt hB₂_pos)
  · intro ω ⟨hE₀, hω⟩
    have h3 := differenceRIFS_attractor_localMaxGap_bound hω (u := 3) (i₀ := 2) (Or.inr ⟨rfl, rfl⟩)
    have h1 := differenceRIFS_attractor_localMaxGap_bound hω (u := 1) (i₀ := 1) (Or.inl ⟨rfl, rfl⟩)
    have h3_lo : 1.015 * a - 206 * a ^ 2 ≤ localMaxGap a (D.attractor ω) 3 := by
      have h' := (abs_le.1 h3).1; have hk : (1.015 : ℝ) < ω [k20] k30 - ω [k20] k31 := hE₀.1
      nlinarith
    have h1_hi : localMaxGap a (D.attractor ω) 1 ≤ 0.985 * a + 206 * a ^ 2 := by
      have h' := (abs_le.1 h1).2; have hk : ω [k10] k30 - ω [k10] k31 < 0.985 := hE₀.2
      nlinarith
    norm_num [a] at h3_lo h1_hi ⊢
    exact le_trans (by linarith) (le_abs_self _)

private lemma measurableSet_goodSampleSet {L : ℕ} (F : RandomIFS L) :
    MeasurableSet F.goodSampleSet := by
  rw [RandomIFS.goodSampleSet_def, show {ω : SampleSpace L | ∀ w i,
      ω w i ∈ Ioo (F.t i - F.θ i) (F.t i + F.θ i)} =
    ⋂ (w : List (Fin L)) (i : Fin L),
      (fun ω : SampleSpace L ↦ ω w i) ⁻¹' Ioo (F.t i - F.θ i) (F.t i + F.θ i) by ext ω; simp]
  exact MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage ((measurable_pi_apply i).comp (measurable_pi_apply w))

/-- Counterexample to the coupling assertion of Proposition `\label{y46}`: for
`H := differenceErratumRIFS` and `D := differenceRIFS H ...`, there exists no measurable coupling
`π` pushing `D.probMeasure` forward to `H.probMeasure.prod H.probMeasure` such that
`D.attractor ω = H.attractor (π ω).2 - H.attractor (π ω).1` almost surely. -/
theorem not_exists_measurePreserving_coupling_differenceRIFS :
    let H := differenceErratumRIFS
    let a : ℝ := 1 / 1000000
    let D := differenceRIFS H (by norm_num : (0 : ℝ) < a) (by norm_num) differenceErratumRIFS_r
    ¬ ∃ π : SampleSpace (10000 * 10000) → SampleSpace 10000 × SampleSpace 10000,
      Measurable π ∧
      D.probMeasure.map π = H.probMeasure.prod H.probMeasure ∧
      ∀ᵐ ω ∂D.probMeasure, D.attractor ω = H.attractor (π ω).2 - H.attractor (π ω).1 := by
  intro H a D ⟨π, hπ_meas, hπ_map, hπ_ae⟩
  let e := finProdFinEquiv (m := 10000) (n := 10000)
  let E₀ : Set (SampleSpace (10000 * 10000)) :=
    {ω | 1.015 < ω [e (2, 0)] (e (3, 0)) - ω [e (2, 0)] (e (3, 1)) ∧
         ω [e (1, 0)] (e (3, 0)) - ω [e (1, 0)] (e (3, 1)) < 0.985}
  obtain ⟨hE₀_pos, hE₀_gap⟩ := differenceErratum_differenceRIFS_pos_prob
  have hH_meas : MeasurableSet H.goodSampleSet := measurableSet_goodSampleSet H
  have hprod_null :
      (H.probMeasure.prod H.probMeasure) (H.goodSampleSet ×ˢ H.goodSampleSet)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (hH_meas.prod hH_meas)).2
      (by rw [Measure.prod_prod, H.probMeasure_goodSampleSet_eq_one, one_mul])
  have hD_good_ae : ∀ᵐ ω ∂D.probMeasure, ω ∈ D.goodSampleSet := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_goodSampleSet D)).2
      D.probMeasure_goodSampleSet_eq_one
  have hπ_good_ae : ∀ᵐ ω ∂D.probMeasure, π ω ∈ H.goodSampleSet ×ˢ H.goodSampleSet := by
    rw [ae_iff]
    change D.probMeasure (π ⁻¹' (H.goodSampleSet ×ˢ H.goodSampleSet)ᶜ) = 0
    rw [← Measure.map_apply hπ_meas (hH_meas.prod hH_meas).compl, hπ_map, hprod_null]
  let G : Set (SampleSpace (10000 * 10000)) :=
    {ω | ω ∈ D.goodSampleSet ∧ π ω ∈ H.goodSampleSet ×ˢ H.goodSampleSet ∧
      D.attractor ω = H.attractor (π ω).2 - H.attractor (π ω).1}
  have hG_compl : D.probMeasure Gᶜ = 0 := ae_iff.1 (hD_good_ae.and (hπ_good_ae.and hπ_ae))
  have hne : (E₀ ∩ G).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : E₀ ⊆ Gᶜ := fun ω hω hG ↦ Set.notMem_empty ω (hempty ▸ ⟨hω, hG⟩)
    exact hE₀_pos.ne' (le_antisymm (le_trans (measure_mono hsub) hG_compl.le) (by positivity))
  rcases hne with ⟨ω, hωE₀, hωD, hπω, hEq⟩
  have hlo := hE₀_gap ω ⟨hωE₀, hωD⟩
  have hhi := differenceErratum_good_product_bound (π ω) hπω
  rw [← hEq] at hhi
  norm_num [a] at hlo hhi
  linarith

/-! ### 3. Boundary omissions in Section 8 (`\label{z27}`(a) and `\label{z26}`) -/

private lemma pairwise_of_adj {ls : List (ℝ × ℝ)}
    (hlt : ∀ p ∈ ls, p.1 < p.2)
    (hadj : ∀ k : ℕ, ∀ hk : k + 1 < ls.length,
      (ls[k]'(Nat.lt_of_succ_lt hk)).2 ≤ ls[k + 1].1) :
    ls.Pairwise (fun p q ↦ p.2 ≤ q.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hstep : ∀ d : ℕ, ∀ hd : i + d < ls.length, 1 ≤ d →
      (ls[i]'hi).2 ≤ (ls[i + d]'hd).1 := by
    intro d hd h1
    induction d with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le h1 with h1eq | hdgt
      · obtain rfl : d = 0 := by omega
        exact hadj i hd
      · have hprev := ih (by omega) (by omega)
        have hlt_d := hlt _ (List.getElem_mem (by omega : i + d < ls.length))
        exact le_trans hprev (le_trans hlt_d.le (hadj (i + d) hd))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  simpa [← Nat.add_assoc, ← hd] using hstep (d + 1) (by omega) (by omega)

private lemma endpoint_not_mem_iUnion {ls : List (ℝ × ℝ)}
    (hlt : ∀ p ∈ ls, p.1 < p.2) (hpw : ls.Pairwise (fun p q ↦ p.2 ≤ q.1))
    {i : ℕ} (hi : i < ls.length) :
    ls[i].1 ∉ (⋃ p ∈ ls, Ioo p.1 p.2) ∧ ls[i].2 ∉ (⋃ p ∈ ls, Ioo p.1 p.2) := by
  have hp := List.pairwise_iff_getElem.1 hpw
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩ <;>
  · simp only [mem_iUnion, mem_Ioo] at hm
    rcases hm with ⟨q, hq, h1, h2⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · linarith [hp i j hi hj hij, hlt _ (List.getElem_mem hi)]
    · linarith
    · linarith [hp j i hj hi hji, hlt _ (List.getElem_mem hi)]

private lemma list_eq_two_of_pairwise_iUnion_eq {ls : List (ℝ × ℝ)}
    (hlt : ∀ p ∈ ls, p.1 < p.2) (hpw : ls.Pairwise (fun p q ↦ p.2 ≤ q.1))
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (hb : b₁ < a₂) (h2 : a₂ < b₂)
    (hun : (⋃ p ∈ ls, Ioo p.1 p.2) = Ioo a₁ b₁ ∪ Ioo a₂ b₂) :
    ls = [(a₁, b₁), (a₂, b₂)] := by
  have hmatch : ∀ c d : ℝ, c < d → Ioo c d ⊆ Ioo a₁ b₁ ∪ Ioo a₂ b₂ →
      c ∉ Ioo a₁ b₁ ∪ Ioo a₂ b₂ → d ∉ Ioo a₁ b₁ ∪ Ioo a₂ b₂ →
      ∃ i : ℕ, ∃ hi : i < ls.length, ls[i] = (c, d) := by
    intro c d hcd hsub hc_not hd_not
    have hmid : (c + d) / 2 ∈ (⋃ p ∈ ls, Ioo p.1 p.2) := hun ▸ hsub ⟨by linarith, by linarith⟩
    simp only [mem_iUnion, mem_Ioo] at hmid
    rcases hmid with ⟨p, hp, hp1, hp2⟩
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    have hi_sub : Ioo ls[i].1 ls[i].2 ⊆ Ioo a₁ b₁ ∪ Ioo a₂ b₂ := fun x hx ↦
      hun ▸ mem_iUnion₂.mpr ⟨_, List.getElem_mem hi, hx⟩
    have hle_c : c ≤ ls[i].1 := by
      by_contra hlt_c; push Not at hlt_c; exact hc_not (hi_sub ⟨hlt_c, by linarith⟩)
    have hle_d : ls[i].2 ≤ d := by
      by_contra hgt_d; push Not at hgt_d; exact hd_not (hi_sub ⟨by linarith, hgt_d⟩)
    have heq_c : ls[i].1 = c := by
      refine le_antisymm ?_ hle_c; by_contra hgt_c; push Not at hgt_c
      exact (endpoint_not_mem_iUnion hlt hpw hi).1
        (hun ▸ hsub ⟨hgt_c, lt_of_lt_of_le (hlt _ (List.getElem_mem hi)) hle_d⟩)
    have heq_d : ls[i].2 = d := by
      refine le_antisymm hle_d ?_; by_contra hlt_d; push Not at hlt_d
      exact (endpoint_not_mem_iUnion hlt hpw hi).2
        (hun ▸ hsub ⟨lt_of_le_of_lt hle_c (hlt _ (List.getElem_mem hi)), hlt_d⟩)
    exact ⟨i, hi, Prod.ext heq_c heq_d⟩
  have hnot_ep : ∀ x : ℝ, (x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂) →
      x ∉ Ioo a₁ b₁ ∪ Ioo a₂ b₂ := fun x hx hm ↦ by
    rcases hm with h' | h' <;> rcases hx with rfl | rfl | rfl | rfl <;> linarith [h'.1, h'.2]
  obtain ⟨i₀, hi₀, hls0⟩ := hmatch a₁ b₁ h1 subset_union_left
    (hnot_ep a₁ (Or.inl rfl)) (hnot_ep b₁ (Or.inr (Or.inl rfl)))
  obtain ⟨i₁, hi₁, hls1⟩ := hmatch a₂ b₂ h2 subset_union_right
    (hnot_ep a₂ (Or.inr (Or.inr (Or.inl rfl)))) (hnot_ep b₂ (Or.inr (Or.inr (Or.inr rfl))))
  have hp := List.pairwise_iff_getElem.1 hpw
  have hi_lt : i₀ < i₁ := by
    rcases lt_trichotomy i₀ i₁ with hlt' | rfl | hgt'
    · exact hlt'
    · rw [hls0] at hls1; linarith [congrArg Prod.fst hls1]
    · exfalso; have := hp i₁ i₀ hi₁ hi₀ hgt'; rw [hls1, hls0] at this; linarith
  have hk_mem : ∀ k : ℕ, k < ls.length → k = i₀ ∨ k = i₁ := fun k hk ↦ by
    have hmid : (ls[k].1 + ls[k].2) / 2 ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂ := by
      rw [← hun]; have hkl := hlt _ (List.getElem_mem hk)
      exact mem_iUnion₂.mpr ⟨_, List.getElem_mem hk, by linarith, by linarith⟩
    rcases lt_trichotomy k i₀ with hki0 | rfl | h0ik
    · exfalso; have h1' := hp k i₀ hk hi₀ hki0; rw [hls0] at h1'
      rcases hmid with hm | hm <;> linarith [hm.1, hm.2, hlt _ (List.getElem_mem hk)]
    · exact Or.inl rfl
    · rcases lt_trichotomy k i₁ with hki1 | rfl | h1ik
      · exfalso; have h1' := hp i₀ k hi₀ hk h0ik; have h2' := hp k i₁ hk hi₁ hki1
        rw [hls0] at h1'; rw [hls1] at h2'
        rcases hmid with hm | hm <;> linarith [hm.1, hm.2, hlt _ (List.getElem_mem hk)]
      · exact Or.inr rfl
      · exfalso; have h1' := hp i₁ k hi₁ hk h1ik; rw [hls1] at h1'
        rcases hmid with hm | hm <;> linarith [hm.1, hm.2, hlt _ (List.getElem_mem hk)]
  have hi₀0 : i₀ = 0 := by rcases hk_mem 0 (by omega) with h | h <;> omega
  have hi₁1 : i₁ = 1 := by rcases hk_mem 1 (by omega) with h | h <;> omega
  have hlen : ls.length = 2 := by
    by_contra hne; rcases hk_mem 2 (by omega) with h | h <;> omega
  refine List.ext_getElem (by simp [hlen]) fun k hk1 _ ↦ ?_
  rcases k with _ | _ | _ <;> first | simpa [hi₀0] using hls0 | simpa [hi₁1] using hls1 | omega

private lemma rifsStripes_erratum_eq :
    rifsStripes (![0, 3] : Fin 2 → ℝ) (![1 / 4, 1 / 4] : Fin 2 → ℝ) =
      [(-(1 / 4), 1 / 4), (11 / 4, 13 / 4)] := by
  let t₀ : Fin 2 → ℝ := ![0, 3]
  let θ₀ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hlt : ∀ p ∈ rifsStripes t₀ θ₀, p.1 < p.2 := fun p hp ↦ by
    rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    exact stripeLeft_lt_stripeRight t₀ θ₀ ⟨k, hk⟩
  have hpw : (rifsStripes t₀ θ₀).Pairwise (fun p q ↦ p.2 ≤ q.1) :=
    pairwise_of_adj hlt fun k hk ↦ stripeRight_le_stripeLeft_succ t₀ θ₀ hk
  have hun : (⋃ p ∈ rifsStripes t₀ θ₀, Ioo p.1 p.2) =
      Ioo (-(1 / 4 : ℝ)) (1 / 4) ∪ Ioo (11 / 4) (13 / 4) := by
    have h1 : (⋃ p ∈ rifsStripes t₀ θ₀, Ioo p.1 p.2) =
        ⋃ k : Fin (rifsStripeCount t₀ θ₀), Ioo (stripeLeft t₀ θ₀ k) (stripeRight t₀ θ₀ k) := by
      ext x; simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨p, hp, h1, h2⟩ ↦ ?_, fun ⟨k, h1, h2⟩ ↦ ⟨_, List.getElem_mem k.isLt, h1, h2⟩⟩
      rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, h1, h2⟩
    rw [h1, iUnion_stripe_Ioo_eq]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_union, mem_Ioo, t₀, θ₀]
    norm_num
  exact list_eq_two_of_pairwise_iUnion_eq hlt hpw (by norm_num) (by norm_num) (by norm_num) hun

private lemma tildeAlpha_erratum_eq :
    tildeAlpha (1 / 4 : ℝ) (![0, 3] : Fin 2 → ℝ) (![1 / 4, 1 / 4] : Fin 2 → ℝ) = -(1 / 3) := by
  have hθ : ∀ i : Fin 2, 0 < (![1 / 4, 1 / 4] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  rw [tildeAlpha_eq (by norm_num : 0 < 2) (1 / 4) _ hθ]
  have hpos := rifsStripeCount_pos (by norm_num) ![0, 3] hθ
  have hs0 : stripeLeft ![0, 3] ![1 / 4, 1 / 4] ⟨0, hpos⟩ = -(1 / 4) := by
    change ((rifsStripes ![0, 3] ![1 / 4, 1 / 4])[0]'hpos).1 = -(1 / 4)
    simp only [rifsStripes_erratum_eq]; norm_num
  rw [hs0]; norm_num

private lemma tildeBeta_erratum_eq :
    tildeBeta (1 / 4 : ℝ) (![0, 3] : Fin 2 → ℝ) (![1 / 4, 1 / 4] : Fin 2 → ℝ) = 13 / 3 := by
  have hθ : ∀ i : Fin 2, 0 < (![1 / 4, 1 / 4] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  rw [tildeBeta_eq (by norm_num : 0 < 2) (1 / 4) _ hθ]
  have hcnt : rifsStripeCount ![0, 3] ![1 / 4, 1 / 4] = 2 := by
    change (rifsStripes ![0, 3] ![1 / 4, 1 / 4]).length = 2
    rw [rifsStripes_erratum_eq]; rfl
  have hpos := rifsStripeCount_pos (by norm_num) ![0, 3] hθ
  have hs1 : stripeRight ![0, 3] ![1 / 4, 1 / 4]
      ⟨rifsStripeCount ![0, 3] ![1 / 4, 1 / 4] - 1, Nat.sub_lt hpos zero_lt_one⟩ = 13 / 4 := by
    change ((rifsStripes ![0, 3] ![1 / 4, 1 / 4])[rifsStripeCount ![0, 3] ![1 / 4, 1 / 4] - 1]'
      (Nat.sub_lt hpos zero_lt_one)).2 = 13 / 4
    simp only [rifsStripes_erratum_eq, hcnt]; norm_num
  rw [hs1]; norm_num

private lemma rifsPsi_union {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (A B : Set ℝ) :
    rifsPsi a t θ (A ∪ B) = rifsPsi a t θ A ∪ rifsPsi a t θ B := by
  rw [rifsPsi_eq_biUnion_stripes, rifsPsi_eq_biUnion_stripes, rifsPsi_eq_biUnion_stripes]
  ext x; simp only [mem_union, mem_iUnion]
  exact ⟨fun ⟨y, hy, s, hs, hx⟩ ↦
      hy.elim (fun hA ↦ Or.inl ⟨y, hA, s, hs, hx⟩) (fun hB ↦ Or.inr ⟨y, hB, s, hs, hx⟩),
    fun h ↦ h.elim (fun ⟨y, hA, s, hs, hx⟩ ↦ ⟨y, Or.inl hA, s, hs, hx⟩)
      (fun ⟨y, hB, s, hs, hx⟩ ↦ ⟨y, Or.inr hB, s, hs, hx⟩)⟩

private lemma preTypeIter_erratum_succ {m : ℕ} (hm : 1 ≤ m) :
    preTypeIter (1 / 4 : ℝ) (![0, 3] : Fin 2 → ℝ) (![1 / 4, 1 / 4] : Fin 2 → ℝ) m =
      Ioo (-(1 / 3 : ℝ)) (4 / 3) ∪ Ioo (8 / 3) (13 / 3) := by
  let t₀ : Fin 2 → ℝ := ![0, 3]
  let θ₀ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have h1 : preTypeIter (1 / 4 : ℝ) t₀ θ₀ 1 =
      Ioo (-(1 / 3 : ℝ)) (4 / 3) ∪ Ioo (8 / 3) (13 / 3) := by
    rw [preTypeIter_succ, preTypeIter_zero, tildeAlpha_erratum_eq, tildeBeta_erratum_eq,
      rifsPsi_Ioo (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : -(1 / 3 : ℝ) < 13 / 3) t₀ θ₀,
      rifsStripes_erratum_eq]
    ext x
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_Ioo]
    norm_num
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => exact h1
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, preTypeIter_succ, ih (by omega), rifsPsi_union,
      rifsPsi_Ioo (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : -(1 / 3 : ℝ) < 4 / 3) t₀ θ₀,
      rifsPsi_Ioo (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (8 / 3 : ℝ) < 13 / 3) t₀ θ₀,
      rifsStripes_erratum_eq]
    ext x
    simp only [mem_union, List.mem_cons, List.not_mem_nil, or_false,
      iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, mem_Ioo]
    norm_num
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) <;>
        first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hx : x < 7 / 12
        · exact Or.inl (Or.inl ⟨h1, hx⟩)
        · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · by_cases hx : x < 43 / 12
        · exact Or.inl (Or.inr ⟨h1, hx⟩)
        · exact Or.inr (Or.inr ⟨by linarith, h2⟩)

private lemma preTypeIterIntervals_erratum_one :
    preTypeIterIntervals (1 / 4 : ℝ) (![0, 3] : Fin 2 → ℝ) (![1 / 4, 1 / 4] : Fin 2 → ℝ) 1 =
      [(-(1 / 3), 4 / 3), (8 / 3, 13 / 3)] := by
  let t₀ : Fin 2 → ℝ := ![0, 3]
  let θ₀ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hθ : ∀ i : Fin 2, 0 < θ₀ i := fun i ↦ by fin_cases i <;> norm_num [θ₀]
  obtain ⟨hd, _, hu⟩ := preTypeIterIntervals_props (by norm_num : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) t₀ hθ 1
  rw [show openUnion (preTypeIterIntervals (1 / 4) t₀ θ₀ 1) =
    ⋃ p ∈ preTypeIterIntervals (1 / 4) t₀ θ₀ 1, Ioo p.1 p.2 from rfl,
    preTypeIter_erratum_succ le_rfl] at hu
  exact list_eq_two_of_pairwise_iUnion_eq hd.1 hd.2 (by norm_num) (by norm_num) (by norm_num) hu

private lemma stabilizationTime_erratum_ge_one :
    1 ≤ stabilizationTime (1 / 4 : ℝ) (![0, 3] : Fin 2 → ℝ) (![1 / 4, 1 / 4] : Fin 2 → ℝ) := by
  have hθ : ∀ i : Fin 2, 0 < (![1 / 4, 1 / 4] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  by_contra hlt
  have h0 : stabilizationTime (1 / 4 : ℝ) ![0, 3] ![1 / 4, 1 / 4] = 0 :=
    Nat.lt_one_iff.mp (not_le.mp hlt)
  have hsdiff := preTypeIter_stabilizationTime_sdiff (by norm_num : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) ![0, 3] hθ
  rw [h0, preTypeIter_zero, tildeAlpha_erratum_eq, tildeBeta_erratum_eq,
    preTypeIter_erratum_succ le_rfl] at hsdiff
  have hmem : (2 : ℝ) ∈ Ioo (-(1 / 3 : ℝ)) (13 / 3) \
      (Ioo (-(1 / 3 : ℝ)) (4 / 3) ∪ Ioo (8 / 3) (13 / 3)) := by
    simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt]; norm_num
  rw [hsdiff] at hmem; exact hmem

/-- Counterexample to the boundary omission in `\label{z27}`(a): for `a = 1 / 4`, `t = ![0, 3]`,
`θ = ![1 / 4, 1 / 4]`, we have `1 ≤ stabilizationTime a t θ`, `tildeAlpha a t θ = -(1 / 3)`,
and `(-(1 / 3), 4 / 3) ∈ preTypeIterIntervals a t θ 1`, whose left endpoint `-(1 / 3)` does not
belong to `(redIntervals a t θ 0).map Prod.snd`. -/
theorem counterexample_fact_z27_a :
    let a : ℝ := 1 / 4
    let t : Fin 2 → ℝ := ![0, 3]
    let θ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    1 ≤ stabilizationTime a t θ ∧
      tildeAlpha a t θ = -(1 / 3) ∧
      (-(1 / 3 : ℝ), (4 / 3 : ℝ)) ∈ preTypeIterIntervals a t θ 1 ∧
      ∃ p ∈ preTypeIterIntervals a t θ 1, p.1 ∉ (redIntervals a t θ 0).map Prod.snd := by
  intro a t θ
  have hθ : ∀ i : Fin 2, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hmem1 : (-(1 / 3 : ℝ), (4 / 3 : ℝ)) ∈ preTypeIterIntervals a t θ 1 := by
    rw [preTypeIterIntervals_erratum_one]; simp
  have hnot : -(1 / 3 : ℝ) ∉ (redIntervals a t θ 0).map Prod.snd := by
    intro hmem
    rcases List.mem_map.1 hmem with ⟨r, hr, hre⟩
    obtain ⟨hle, _, ⟨q₁, hq₁, hq₁_eq⟩, _⟩ := (preTypeIter_nested (by norm_num : 0 < 2)
      (by norm_num : (0 : ℝ) < a) (by norm_num : a < 1) t hθ 0).2.1 r hr
    rw [preTypeIterIntervals_erratum_one] at hq₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₁
    rcases hq₁ with rfl | rfl <;> linarith [hle, hq₁_eq, hre]
  exact ⟨stabilizationTime_erratum_ge_one, tildeAlpha_erratum_eq, hmem1,
    (-(1 / 3 : ℝ), (4 / 3 : ℝ)), hmem1, hnot⟩

/-- Counterexample to the open-endpoint boundary omission in `\label{z26}`: for `a = 1 / 4`,
`t = ![0, 3]`, `θ = ![1 / 4, 1 / 4]`, we have `0 < epsGeom a t θ`, and for every
`0 < ε < epsGeom a t θ`, the interval `p = (-(1 / 3), 4 / 3) ∈ preTypeIterIntervals a t θ 1` and
boundary point `x := p.1 + ε` satisfy `x ∈ Ioo p.1 p.2 ∩ typeSpace a t θ ε` while
`x ∉ Ioo (p.1 + ε) (p.2 - ε) ∩ typeSpace a t θ ε`. -/
theorem counterexample_fact_z26 :
    let a : ℝ := 1 / 4
    let t : Fin 2 → ℝ := ![0, 3]
    let θ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    0 < epsGeom a t θ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < epsGeom a t θ →
        ∃ p ∈ preTypeIterIntervals a t θ 1,
          p.1 = tildeAlpha a t θ ∧
          let x := p.1 + ε
          x ∈ Ioo p.1 p.2 ∩ typeSpace a t θ ε ∧
          x ∉ Ioo (p.1 + ε) (p.2 - ε) ∩ typeSpace a t θ ε := by
  intro a t θ
  have hL : 0 < 2 := by norm_num
  have ha0 : (0 : ℝ) < a := by norm_num
  have ha1 : a < 1 := by norm_num
  have hθ : ∀ i : Fin 2, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  refine ⟨epsGeom_pos hL ha0 ha1 t hθ, fun {ε} hε0 hε ↦ ?_⟩
  let ls : List (ℝ × ℝ) := List.ofFn fun i : Fin (preTypeCompCount a t θ) ↦
    (compLeft a t θ i, compRight a t θ i)
  have hlt : ∀ p ∈ ls, p.1 < p.2 := fun p hp ↦ by
    rcases List.mem_ofFn.1 hp with ⟨i, rfl⟩
    exact compLeft_lt_compRight hL ha0 ha1 t hθ i
  have hpw : ls.Pairwise (fun p q ↦ p.2 ≤ q.1) := pairwise_of_adj hlt fun k hk ↦ by
    simpa [ls] using compRight_le_compLeft_succ hL ha0 ha1 t hθ (by simpa [ls] using hk)
  have hun : (⋃ p ∈ ls, Ioo p.1 p.2) = Ioo (-(1 / 3 : ℝ)) (4 / 3) ∪ Ioo (8 / 3) (13 / 3) := by
    rw [show (⋃ p ∈ ls, Ioo p.1 p.2) = preTypeSpace a t θ from by
          rw [preTypeSpace_eq_iUnion_comp hL ha0 ha1 t hθ]; ext x
          simp only [mem_iUnion, mem_Ioo, ls, List.mem_ofFn]
          exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨_, ⟨i, rfl⟩, hx⟩⟩,
      preTypeSpace_def]
    exact preTypeIter_erratum_succ stabilizationTime_erratum_ge_one
  have hls_eq :=
    list_eq_two_of_pairwise_iUnion_eq hlt hpw (by norm_num) (by norm_num) (by norm_num) hun
  have hcnt : preTypeCompCount a t θ = 2 := by simpa [ls] using congrArg List.length hls_eq
  let i0 : Fin (preTypeCompCount a t θ) := ⟨0, by omega⟩
  have h0_eq : (compLeft a t θ i0, compRight a t θ i0) = (-(1 / 3 : ℝ), 4 / 3) := by
    have helem : ls[0]'(by simp [ls, hcnt]) = (-(1 / 3 : ℝ), 4 / 3) := by simp [hls_eq]
    simpa [ls, i0] using helem
  have hl0 : compLeft a t θ i0 = -(1 / 3) := congrArg Prod.fst h0_eq
  have hr0 : compRight a t θ i0 = 4 / 3 := congrArg Prod.snd h0_eq
  have hcomp_lt := compLeft_add_eps_lt_compRight_sub_eps hL ha0 ha1 t hθ hε0 hε i0
  rw [hl0, hr0] at hcomp_lt
  have hmem1 : (-(1 / 3 : ℝ), (4 / 3 : ℝ)) ∈ preTypeIterIntervals a t θ 1 := by
    rw [preTypeIterIntervals_erratum_one]; simp
  refine ⟨(-(1 / 3 : ℝ), (4 / 3 : ℝ)), hmem1, tildeAlpha_erratum_eq.symm, ?_, ?_⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [typeSpace_eq_iUnion_Icc hL ha0 ha1 t hθ hε0]
    exact mem_iUnion.mpr ⟨i0, by rw [hl0, hr0]; exact ⟨le_rfl, hcomp_lt.le⟩⟩
  · intro ⟨hIoo, _⟩; linarith [hIoo.1]

end

end Papers.arxiv_2305_00246
