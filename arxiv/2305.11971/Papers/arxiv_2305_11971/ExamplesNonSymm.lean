module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.NormalProduct
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_11971.Examples
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Worked Non-Symmetric Rademacher Example and Normal-Product Distribution

Formalizes Example 4 (`sec:Examples`, item 4; `eqs. 278, 280`) and the normal-product density
and product-law infrastructure (`eq. 298`) of Paulo Manrique-Mirón, *"Condition Number of Random
Tridiagonal Toeplitz Matrix"* (`arXiv:2305.11971`), preparing the non-symmetric Standard Normal
example (`Papers.arxiv_2305_11971.ExamplesNonSymmGaussian`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal Real

public section

noncomputable section

/-! ### 1. Example 4: Non-Symmetric Rademacher Entries -/

private lemma rademacher_nonsymm_pointwise {x y z : ℝ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    (if 0 < y * z then affineAbsMin x (2 * Real.sqrt (y * z))
      else Real.sqrt (x ^ 2 - 4 * (y * z))) ∈ ({1, Real.sqrt 5} : Set ℝ) ∧
    nonsymmLimitMax x y z ∈ ({3, Real.sqrt 5} : Set ℝ) ∧
    (nonsymmLimitMin x y z = 0 ↔ y * z = 1) := by
  have hyz : y * z = 1 ∨ y * z = -1 := by
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num
  rcases hyz with h1 | hm1
  · have hpos : 0 < y * z := by linarith
    have hsqrt : 2 * Real.sqrt (y * z) = 2 := by rw [h1, Real.sqrt_one]; norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), nonsymmLimitMax_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), nonsymmLimitMin_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hsqrt]
    rcases hx with rfl | rfl
    · refine ⟨Or.inl (by simp [affineAbsMin_apply]; norm_num),
        Or.inl (by simp [affineAbsMax_apply]; norm_num), ?_⟩
      simp [h1, affineIntervalMin_of_root
        ((affineRootInUnit_iff 1 2).mpr ⟨by norm_num, by norm_num⟩)]
    · refine ⟨Or.inl (by simp [affineAbsMin_apply]; norm_num),
        Or.inl (by simp [affineAbsMax_apply]; norm_num), ?_⟩
      simp [h1, affineIntervalMin_of_root
        ((affineRootInUnit_iff (-1) 2).mpr ⟨by norm_num, by norm_num⟩)]
  · have hnot : ¬ (0 < y * z) := by linarith
    have hx2 : x ^ 2 - 4 * (y * z) = 5 := by rcases hx with rfl | rfl <;> linarith
    have hxabs : |x| = 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), nonsymmLimitMax_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), nonsymmLimitMin_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hx2, hxabs]
    exact ⟨Or.inr rfl, Or.inr rfl, by norm_num [hm1]⟩

/-- **Example 4a (`sec:Examples`, eq. 278)**: For Rademacher entries `X, Y, Z`, the non-symmetric
extrema satisfy `μ ∈ {1, √5}` and `𝒱 = M ∈ {3, √5}` almost surely. -/
theorem ex4_rademacher_nonsymm_extrema_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) :
    ∀ᵐ ω ∂P,
      (if 0 < Y ω * Z ω then affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω))
        else Real.sqrt (X ω ^ 2 - 4 * (Y ω * Z ω))) ∈ ({1, Real.sqrt 5} : Set ℝ) ∧
      nonsymmLimitMax (X ω) (Y ω) (Z ω) ∈ ({3, Real.sqrt 5} : Set ℝ) := by
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq,
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq,
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq] with ω hx hy hz
  exact ⟨(rademacher_nonsymm_pointwise hx hy hz).1, (rademacher_nonsymm_pointwise hx hy hz).2.1⟩

/-- **Example 4b (`sec:Examples`, eq. 280)**: For independent Rademacher entries `X, Y, Z`,
`P(𝒲 = 0) = 1 / 2`. -/
theorem ex4_rademacher_nonsymm_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} = 1 / 2 := by
  have hae_set : {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =ᵐ[P]
      {ω | (Y ω, Z ω) ∈ {p : ℝ × ℝ | p.1 * p.2 = 1}} := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq,
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq,
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq] with ω hx hy hz
    exact (rademacher_nonsymm_pointwise hx hy hz).2.2
  have hE : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage (measurable_fst.mul measurable_snd)
  rw [measureReal_congr hae_set, prob_pair_eq_integral_snd hYZ hY hZ hE,
    integral_rademacherMeasure, smul_eq_mul, smul_eq_mul]
  have hneg1 : {y : ℝ | (y, (-1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 * p.2 = 1}} = {(-1 : ℝ)} := by
    ext y; simp [neg_eq_iff_eq_neg]
  have hpos1 : {y : ℝ | (y, (1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 * p.2 = 1}} = {(1 : ℝ)} := by
    ext y; simp
  rw [hneg1, hpos1, measureReal_def, measureReal_def, rademacherMeasure_singleton,
    rademacherMeasure_singleton]
  simp only [true_or, or_true, ↓reduceIte, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  norm_num

/-- **Example 4a' (`sec:Examples`, eq. 278, complex-modulus form)**: For Rademacher entries
`X, Y, Z`, `nonsymmEndpointMin X Y Z ∈ {1, √5}` and the complex-modulus maximum
`max ‖X - 2√(YZ)‖ ‖X + 2√(YZ)‖ ∈ {3, √5}` almost surely. -/
theorem ex4_rademacher_nonsymm_endpointMin_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ}
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) :
    ∀ᵐ ω ∂P,
      nonsymmEndpointMin (X ω) (Y ω) (Z ω) ∈ ({1, Real.sqrt 5} : Set ℝ) ∧
      max ‖(X ω : ℂ) - 2 * Complex.sqrt ((Y ω : ℂ) * Z ω)‖
        ‖(X ω : ℂ) + 2 * Complex.sqrt ((Y ω : ℂ) * Z ω)‖ ∈ ({3, Real.sqrt 5} : Set ℝ) := by
  filter_upwards [ex4_rademacher_nonsymm_extrema_ae hX hY hZ] with ω ⟨hmin, hmax⟩
  rw [nonsymmEndpointMin_eq, ← nonsymmLimitMax_eq_max_norm_complex]
  exact ⟨hmin, hmax⟩

private lemma prob_rademacher_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y rademacherMeasure P) (hZ : HasLaw Z rademacherMeasure P)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    P.real {ω | (Y ω, Z ω) ∈ {p : ℝ × ℝ | p.1 * p.2 = c}} = 1 / 2 := by
  have hE : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = c} :=
    (measurableSet_singleton c).preimage (measurable_fst.mul measurable_snd)
  rw [prob_pair_eq_integral_snd hYZ hY hZ hE, integral_rademacherMeasure, smul_eq_mul, smul_eq_mul]
  have hneg1 : {y : ℝ | (y, (-1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 * p.2 = c}} = {-c} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  have hpos1 : {y : ℝ | (y, (1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 * p.2 = c}} = {c} := by
    ext y; simp
  have hmc : (-c = -1 ∨ -c = 1) ∧ (c = -1 ∨ c = 1) := by
    rcases hc with rfl | rfl <;> exact ⟨by simp, by simp⟩
  rw [hneg1, hpos1, measureReal_def, measureReal_def, rademacherMeasure_singleton,
    rademacherMeasure_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hmc.1 h,
    ite_eq_left_iff.mpr fun h ↦ absurd hmc.2 h]
  norm_num

/-- **Example 4b' (`sec:Examples`, eq. 280, intermediate decomposition)**: For independent
Rademacher entries `X, Y, Z`,
`P(𝒲 = 0) = 1 - P(YZ > 0, X / √(YZ) ∉ [-2, 2]) - P(YZ < 0) = 1 / 2`. -/
theorem ex4_rademacher_nonsymm_prob_min_eq_zero_formula {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} =
      1 - P.real {ω | 0 < Y ω * Z ω ∧ X ω / Real.sqrt (Y ω * Z ω) ∉ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | Y ω * Z ω < 0} ∧
      P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} = 1 / 2 := by
  have hW := ex4_rademacher_nonsymm_prob_min_eq_zero hYZ hX hY hZ
  have hae1 : {ω | 0 < Y ω * Z ω ∧ X ω / Real.sqrt (Y ω * Z ω) ∉ Set.Icc (-2 : ℝ) 2} =ᵐ[P]
      (∅ : Set Ω) := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    have hsub : {ω | ¬ ((0 < Y ω * Z ω ∧
        X ω / Real.sqrt (Y ω * Z ω) ∉ Set.Icc (-2 : ℝ) 2) ↔ ω ∈ (∅ : Set Ω))} ⊆
        {ω | ¬ ((X ω = 1 ∨ X ω = -1) ∧ (Y ω = 1 ∨ Y ω = -1) ∧ (Z ω = 1 ∨ Z ω = -1))} := by
      intro ω hω ⟨hx, hy, hz⟩
      simp only [Set.mem_empty_iff_false, iff_false, not_not, Set.mem_ofPred_eq] at hω
      rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1 <;> rcases hz with hz1 | hz1 <;>
        · simp only [hx1, hy1, hz1, mul_one, mul_neg, neg_neg, Real.sqrt_one, div_one,
            Set.mem_Icc] at hω
          norm_num at hω
    exact measure_mono_null hsub (ae_iff.mp
      ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq).and
        ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq).and
          (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq))))
  have hae2 : {ω | Y ω * Z ω < 0} =ᵐ[P] {ω | (Y ω, Z ω) ∈ {p : ℝ × ℝ | p.1 * p.2 = -1}} := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq,
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq] with ω hy hz
    rcases hy with hy1 | hy1 <;> rcases hz with hz1 | hz1 <;> · simp only [hy1, hz1]; norm_num
  have hp1 : P.real {ω | 0 < Y ω * Z ω ∧
      X ω / Real.sqrt (Y ω * Z ω) ∉ Set.Icc (-2 : ℝ) 2} = 0 := by
    rw [measureReal_congr hae1, measureReal_empty]
  have hp2 : P.real {ω | Y ω * Z ω < 0} = 1 / 2 := by
    rw [measureReal_congr hae2, prob_rademacher_mul_eq hYZ hY hZ (Or.inr rfl)]
  exact ⟨by linarith, hW⟩

private lemma rademacher_nonsymm_singular_iff {n : ℕ} (hn : 1 ≤ n) {x y z : ℝ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    minAbsEigenvalue (by omega) (tridiagToeplitz n (x : ℂ) (y : ℂ) (z : ℂ)) = 0 ↔
      3 ∣ n + 1 ∧ y * z = 1 := by
  have hyz : y * z = 1 ∨ y * z = -1 := by
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num
  rcases hyz with h1 | hm1
  · have hpos : 0 < y * z := by linarith
    rw [minAbsEigenvalue_tridiagToeplitz_of_mul_pos (by omega) hpos, h1, Real.sqrt_one, mul_one,
      affineChebyshevMin_of_pos (by omega), and_iff_left rfl]
    have hinf : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ |x + 2 * chebyshevNode n j|) = 0 ↔
        ∃ j : Fin n, |x + 2 * chebyshevNode n j| = 0 := by
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ le_antisymm
        (hj ▸ Finset.inf'_le _ (Finset.mem_univ j)) (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _)⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ |x + 2 * chebyshevNode n j|)
      exact ⟨j, hj.symm.trans h⟩
    rw [hinf]
    simp only [chebyshevNode_apply, abs_eq_zero]
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    constructor
    · rintro ⟨j, hj⟩
      have hj_pos : (0 : ℝ) < Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) := by positivity
      have hj_lt : Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hn1]
        have : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
        nlinarith [Real.pi_pos]
      rcases hx with rfl | rfl
      · have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
            Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        have hcos : Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) =
            Real.cos (2 * Real.pi / 3) := by rw [hcos2]; linarith
        have harg := Real.injOn_cos ⟨hj_pos.le, hj_lt.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
        have hmul : 3 * ((j.val : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
          have h1' := congrArg (· * (3 * ((n : ℝ) + 1))) harg
          field_simp [Real.pi_ne_zero, hn1.ne'] at h1'; linarith
        have hnat : 3 * (j.val + 1) = 2 * (n + 1) := by exact_mod_cast hmul
        omega
      · have hcos : Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) =
            Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; linarith
        have harg := Real.injOn_cos ⟨hj_pos.le, hj_lt.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
        have hmul : 3 * ((j.val : ℝ) + 1) = (n : ℝ) + 1 := by
          have h1' := congrArg (· * (3 * ((n : ℝ) + 1))) harg
          field_simp [Real.pi_ne_zero, hn1.ne'] at h1'; linarith
        have hnat : 3 * (j.val + 1) = n + 1 := by exact_mod_cast hmul
        omega
    · rintro ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hn_cast : (n : ℝ) + 1 = 3 * (k : ℝ) := by exact_mod_cast hk
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rcases hx with rfl | rfl
      · refine ⟨⟨2 * k - 1, by omega⟩, ?_⟩
        have hcast : (((2 * k - 1 : ℕ) : ℝ) + 1) = 2 * (k : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
        have harg : Real.pi * (((2 * k - 1 : ℕ) : ℝ) + 1) / (n + 1 : ℝ) = 2 * Real.pi / 3 := by
          rw [hcast, hn_cast]; field_simp [hk0]
        rw [harg, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        have harg : Real.pi * (((k - 1 : ℕ) : ℝ) + 1) / (n + 1 : ℝ) = Real.pi / 3 := by
          rw [hcast, hn_cast]; field_simp [hk0]
        rw [harg, Real.cos_pi_div_three]; norm_num
  · have hneg : y * z < 0 := by linarith
    have hge : 1 ≤ minAbsEigenvalue (by omega) (tridiagToeplitz n (x : ℂ) (y : ℂ) (z : ℂ)) := by
      rw [minAbsEigenvalue_tridiagToeplitz (by omega)]
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [norm_tridiagEigenvalue_of_mul_neg hneg j, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt
        (by rcases hx with rfl | rfl <;> nlinarith [sq_nonneg (chebyshevNode n j)])
    exact ⟨fun h0 ↦ by linarith, fun ⟨_, h1⟩ ↦ by linarith⟩

/-- **Example 4c (`sec:Examples`, item 4)**: For finite `n ≥ 1`, a non-symmetric Rademacher
tridiagonal Toeplitz matrix is singular with probability `1 / 2` when `3 ∣ n + 1` and `0`
otherwise (for both `minSingularValue` and `minAbsEigenvalue`). -/
theorem ex4_rademacher_nonsymm_finite_n_singular_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      (if 3 ∣ n + 1 then 1 / 2 else 0) ∧
    P.real {ω | minAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      (if 3 ∣ n + 1 then 1 / 2 else 0) := by
  have heq_prob :=
    prob_minSingularValue_eq_zero_eq_prob_minAbsEigenvalue_eq_zero P (n := n) (by omega) X Y Z
  have hae_xyz :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq).and
      ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq).and
        (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq))
  have heig : P.real {ω | minAbsEigenvalue (by omega)
      (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      if 3 ∣ n + 1 then 1 / 2 else 0 := by
    split_ifs with hdvd
    · have hae : {ω | minAbsEigenvalue (by omega)
          (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =ᵐ[P]
          {ω | (Y ω, Z ω) ∈ {p : ℝ × ℝ | p.1 * p.2 = 1}} := by
        filter_upwards [hae_xyz] with ω ⟨hx, hy, hz⟩
        exact (rademacher_nonsymm_singular_iff hn hx hy hz).trans (and_iff_right hdvd)
      rw [measureReal_congr hae, prob_rademacher_mul_eq hYZ hY hZ (Or.inl rfl)]
    · rw [measureReal_eq_zero_iff]
      have hsub : {ω | minAbsEigenvalue (by omega)
          (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} ⊆
          {ω | ¬ ((X ω = 1 ∨ X ω = -1) ∧ (Y ω = 1 ∨ Y ω = -1) ∧
            (Z ω = 1 ∨ Z ω = -1))} := fun ω heq ⟨hx, hy, hz⟩ ↦
        hdvd ((rademacher_nonsymm_singular_iff hn hx hy hz).mp heq).1
      exact measure_mono_null hsub (ae_iff.mp hae_xyz)
  exact ⟨heq_prob.trans heig, heig⟩

/-- **Example 4d (`sec:Examples`, item 4, disproof of exact-zero limit)**: For non-symmetric
Rademacher entries, `P(σ_min(T_n^{(3)}) = 0)` and `P(|λ|_min(T_n^{(3)}) = 0)` oscillate between
`0` (when `¬ 3 ∣ n + 1`) and `1 / 2` (when `3 ∣ n + 1`), so neither converges to `1 / 2` as
`n → ∞`. -/
theorem ex4_rademacher_nonsymm_not_tendsto_prob_min_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) :
    (¬ Tendsto (fun n ↦ P.real {ω |
      minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
      atTop (nhds (1 / 2))) ∧
    (¬ Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
      atTop (nhds (1 / 2))) := by
  have hnot : ∀ f : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → f n = if 3 ∣ n + 1 then 1 / 2 else 0) →
      ¬ Tendsto f atTop (nhds (1 / 2)) := by
    intro f hf htend
    have hfreq : ∃ᶠ n in atTop, f n = 0 := by
      rw [Filter.frequently_atTop]; intro N
      refine ⟨3 * (N + 1), by omega, ?_⟩
      rw [hf (3 * (N + 1)) (by omega), ite_eq_right_iff.mpr fun hdvd ↦ False.elim (by omega)]
    have hnhds : ∀ᶠ n in atTop, (1 / 4 : ℝ) < f n :=
      htend.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    obtain ⟨n, hn_gt, hn_eq⟩ := (hnhds.and_frequently hfreq).exists
    linarith
  refine ⟨hnot _ fun n hn ↦ (ex4_rademacher_nonsymm_finite_n_singular_iff hYZ hX hY hZ hn).1,
    hnot _ fun n hn ↦ ?_⟩
  have hset : {ω | ∃ (hn0 : 0 < n),
      minAbsEigenvalue hn0 (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      {ω | minAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} := by
    ext ω; simp [show 0 < n by omega]
  rw [hset]
  exact (ex4_rademacher_nonsymm_finite_n_singular_iff hYZ hX hY hZ hn).2

/-- **Example 4e (`sec:Examples`, item 4)**: For every `0 < ε < 1`, both `P(σ_min(T_n^{(3)}) ≤ ε)`
and `P(|λ|_min(T_n^{(3)}) ≤ ε)` converge to `1 / 2` as `n → ∞`. -/
theorem ex4_rademacher_nonsymm_tendsto_singular_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ P.real {ω |
      minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε})
      atTop (nhds (1 / 2)) ∧
    Tendsto (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε})
      atTop (nhds (1 / 2)) := by
  have ht1 : ∀ᶠ n in atTop, affineChebyshevMin n 1 2 ≤ ε :=
    (tendsto_affineChebyshevMin 1 2).eventually (ge_mem_nhds (by
      have h0 : affineIntervalMin 1 2 = 0 :=
        affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by norm_num, by norm_num⟩)
      linarith))
  have htm1 : ∀ᶠ n in atTop, affineChebyshevMin n (-1) 2 ≤ ε :=
    (tendsto_affineChebyshevMin (-1) 2).eventually (ge_mem_nhds (by
      have h0 : affineIntervalMin (-1) 2 = 0 :=
        affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by norm_num, by norm_num⟩)
      linarith))
  have hae_xyz :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq).and
      ((ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq).and
        (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq))
  have hev_eig : ∀ᶠ n in atTop, P.real {ω | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε} = 1 / 2 := by
    filter_upwards [eventually_gt_atTop 0, ht1, htm1] with n hn h1 hm1
    have hae : {ω | ∃ (hn0 : 0 < n),
        minAbsEigenvalue hn0 (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε} =ᵐ[P]
        {ω | (Y ω, Z ω) ∈ {p : ℝ × ℝ | p.1 * p.2 = 1}} := by
      filter_upwards [hae_xyz] with ω ⟨hx, hy, hz⟩
      simp only [hn, exists_true_left]
      have hyz : Y ω * Z ω = 1 ∨ Y ω * Z ω = -1 := by
        rcases hy with h | h <;> rcases hz with h' | h' <;> rw [h, h'] <;> norm_num
      rcases hyz with hyz1 | hyzm1
      · have hpos : 0 < Y ω * Z ω := by linarith
        rw [minAbsEigenvalue_tridiagToeplitz_of_mul_pos hn hpos, hyz1, Real.sqrt_one, mul_one]
        refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        rcases hx with hx1 | hxm1 <;> [rwa [hx1]; rwa [hxm1]]
      · have hneg : Y ω * Z ω < 0 := by linarith
        have hge : 1 ≤ minAbsEigenvalue hn
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) := by
          rw [minAbsEigenvalue_tridiagToeplitz hn]
          refine Finset.le_inf' _ _ fun j _ ↦ ?_
          rw [norm_tridiagEigenvalue_of_mul_neg hneg j, ← Real.sqrt_one]
          exact Real.sqrt_le_sqrt
            (by rcases hx with hx1 | hxm1 <;> nlinarith [sq_nonneg (chebyshevNode n j)])
        exact ⟨fun hle ↦ False.elim (by linarith),
          fun h1 ↦ absurd (hyzm1.symm.trans h1) (by norm_num)⟩
    rw [measureReal_congr hae, prob_rademacher_mul_eq hYZ hY hZ (Or.inl rfl)]
  have hev_sing : ∀ᶠ n in atTop, P.real {ω |
      minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε} = 1 / 2 := by
    filter_upwards [eventually_ge_atTop 2, hev_eig] with n hn heig
    have hae : {ω | minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε} =ᵐ[P]
        {ω | ∃ (hn0 : 0 < n),
          minAbsEigenvalue hn0 (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε} := by
      filter_upwards [hae_xyz] with ω ⟨_, hy, hz⟩
      have hnorm : ‖(Y ω : ℂ)‖ = ‖(Z ω : ℂ)‖ := by
        rcases hy with h | h <;> rcases hz with h' | h' <;> simp [h, h']
      have hstar := (isStarNormal_tridiagToeplitz_iff hn
        (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)).mpr hnorm
      have hsm := minSingularValue_eq_minAbsEigenvalue_of_isStarNormal (by omega : 0 < n)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))
      simp only [show 0 < n by omega, exists_true_left, hsm]
    rw [measureReal_congr hae, heig]
  exact ⟨tendsto_const_nhds.congr' (hev_sing.mono fun _ h ↦ h.symm),
    tendsto_const_nhds.congr' (hev_eig.mono fun _ h ↦ h.symm)⟩

/-- **Example 4f (`sec:Examples`, eq. `eq:Jue04May1539`)**: For `n ≥ 2` and Rademacher entries,
`|Y| = |Z| = 1` almost surely, so `κ(T_n^{(3)}) = |λ|_max(T_n^{(3)}) / |λ|_min(T_n^{(3)})`
almost surely and in tail probability. -/
theorem ex4_rademacher_nonsymm_condNumber_eq_eigenRatio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y Z : Ω → ℝ}
    (hY : HasLaw Y rademacherMeasure P) (hZ : HasLaw Z rademacherMeasure P)
    {n : ℕ} (hn : 2 ≤ n) :
    (∀ᵐ ω ∂P, condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) =
      maxAbsEigenvalue (by omega) (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
        minAbsEigenvalue (by omega) (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))) ∧
    (∀ z : ℝ,
      P.real {ω | z ≤ maxAbsEigenvalue (by omega)
          (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue (by omega)
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} =
        P.real {ω | z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))}) := by
  have hae : ∀ᵐ ω ∂P, |Y ω| = |Z ω| := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY.map_eq,
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hZ.map_eq] with ω hy hz
    rcases hy with hy1 | hy1 <;> rcases hz with hz1 | hz1 <;> simp [hy1, hz1]
  refine ⟨?_, fun z ↦ prob_eigenRatio_ge_eq_condNumber_ge_of_ae_abs_eq P hn X Y Z hae z⟩
  filter_upwards [hae] with ω hω
  exact condNumber_tridiagToeplitz_of_norm_eq hn (by simpa using hω)

/-- **Example 4b (`sec:Examples`, eq. 280, `iIndepFun` form)**: `P(𝒲 = 0) = 1 / 2` for
`iIndepFun ![X, Y, Z] P` Rademacher entries. -/
theorem ex4_rademacher_nonsymm_prob_min_eq_zero_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} = 1 / 2 :=
  ex4_rademacher_nonsymm_prob_min_eq_zero (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ

/-- **Example 4c (`sec:Examples`, item 4, `iIndepFun` form)**: Finite-`n` singularity probability
for `iIndepFun ![X, Y, Z] P` Rademacher entries. -/
theorem ex4_rademacher_nonsymm_finite_n_singular_iff_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hindep : iIndepFun ![X, Y, Z] P)
    (hX : HasLaw X rademacherMeasure P) (hY : HasLaw Y rademacherMeasure P)
    (hZ : HasLaw Z rademacherMeasure P) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      (if 3 ∣ n + 1 then 1 / 2 else 0) ∧
    P.real {ω | minAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      (if 3 ∣ n + 1 then 1 / 2 else 0) :=
  ex4_rademacher_nonsymm_finite_n_singular_iff
    (hindep.indepFun (i := 1) (j := 2) (by decide)) hX hY hZ hn

/-- Non-vacuity witness for Example 4 on `Ω := Fin 3 → ℝ`,
`P := Measure.pi (fun _ : Fin 3 ↦ rademacherMeasure)`, `X := (· 0)`, `Y := (· 1)`, `Z := (· 2)`. -/
theorem ex4_rademacher_nonsymm_nonvacuity :
    let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ rademacherMeasure)
    let X : (Fin 3 → ℝ) → ℝ := (· 0)
    let Y : (Fin 3 → ℝ) → ℝ := (· 1)
    let Z : (Fin 3 → ℝ) → ℝ := (· 2)
    IsProbabilityMeasure P ∧
      iIndepFun ![X, Y, Z] P ∧
      HasLaw X rademacherMeasure P ∧
      HasLaw Y rademacherMeasure P ∧
      HasLaw Z rademacherMeasure P ∧
      P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} = 1 / 2 ∧
      (¬ Tendsto (fun n ↦ P.real {ω |
        minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0})
        atTop (nhds (1 / 2))) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun n ↦ P.real {ω |
          minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ ε})
          atTop (nhds (1 / 2))) := by
  dsimp only
  let μ : Fin 3 → Measure ℝ := fun _ ↦ rademacherMeasure
  let P : Measure (Fin 3 → ℝ) := Measure.pi μ
  let X : (Fin 3 → ℝ) → ℝ := (· 0)
  let Y : (Fin 3 → ℝ) → ℝ := (· 1)
  let Z : (Fin 3 → ℝ) → ℝ := (· 2)
  have hP : IsProbabilityMeasure P := inferInstance
  have hX : HasLaw X rademacherMeasure P := (measurePreserving_eval μ 0).hasLaw
  have hY : HasLaw Y rademacherMeasure P := (measurePreserving_eval μ 1).hasLaw
  have hZ : HasLaw Z rademacherMeasure P := (measurePreserving_eval μ 2).hasLaw
  have hind0 : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hfun : (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (id : ℝ → ℝ) (ω i)) = ![X, Y, Z] := by
    ext i ω; fin_cases i <;> rfl
  have hind : iIndepFun ![X, Y, Z] P := hfun ▸ hind0
  have hYZ : IndepFun Y Z P := hind.indepFun (i := 1) (j := 2) (by decide)
  exact ⟨hP, hind, hX, hY, hZ,
    ex4_rademacher_nonsymm_prob_min_eq_zero_of_iIndepFun hind hX hY hZ,
    (ex4_rademacher_nonsymm_not_tendsto_prob_min_eq_zero hYZ hX hY hZ).1,
    fun _ hε0 hε1 ↦ (ex4_rademacher_nonsymm_tendsto_singular_lt_one hYZ hX hY hZ hε0 hε1).1⟩

/-! ### 2. Normal-Product Density and Product Distribution (`eq. 298`) -/

/-- Density `f_{YZ}(t)` of the product of two independent standard normal random variables
(`sec:Examples`, eq. 298). -/
public abbrev normalProdPDFReal (t : ℝ) : ℝ :=
  ProbabilityTheory.normalProductSumPDFReal 1 1 t

/-- Unapplied definitional equality for `normalProdPDFReal`. -/
theorem normalProdPDFReal_def :
    normalProdPDFReal = ProbabilityTheory.normalProductSumPDFReal 1 1 :=
  rfl

/-- Evaluation formula for `normalProdPDFReal`. -/
theorem normalProdPDFReal_apply (t : ℝ) :
    normalProdPDFReal t = ProbabilityTheory.normalProductSumPDFReal 1 1 t :=
  rfl

/-- Integral representation (`sec:Examples`, eq. 298): for `t ≠ 0`, `normalProdPDFReal t` equals
the Basset integral
`(1 / π) * ∫ s in Set.Ioi 0, (1 / s) * exp (-(1 / 2) * (s ^ 2 + t ^ 2 / s ^ 2))`. -/
theorem normalProdPDFReal_eq_integral {t : ℝ} (ht : t ≠ 0) :
    normalProdPDFReal t =
      (1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ),
        (1 / s) * Real.exp (-(1 / 2) * (s ^ 2 + t ^ 2 / s ^ 2)) := by
  have hpos : 0 < |t| := abs_pos.mpr ht
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 / |t|
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      positivity
    · intro hu
      refine ⟨Real.sqrt (u * |t|), Real.sqrt_pos.mpr (mul_pos hu hpos), ?_⟩
      rw [Real.sq_sqrt (mul_pos hu hpos).le, mul_div_cancel_right₀ _ hpos.ne']
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (2 * s / |t|) (Set.Ioi (0 : ℝ)) s := by
    intro s _
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (h2.div_const |t|).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp ((div_left_inj₀ hpos.ne').mp hxy)
  have hsub : ∫ u in Set.Ioi (0 : ℝ), u ^ ((0 : ℝ) - 1) * Real.exp (-(|t| / 2) * (u + u⁻¹)) =
      2 * ∫ s in Set.Ioi (0 : ℝ), (1 / s) * Real.exp (-(1 / 2) * (s ^ 2 + t ^ 2 / s ^ 2)) := by
    conv_lhs =>
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
        |(2 * s / |t|)| • ((φ s) ^ ((0 : ℝ) - 1) * Real.exp (-(|t| / 2) * (φ s + (φ s)⁻¹))) =
          2 * ((1 / s) * Real.exp (-(1 / 2) * (s ^ 2 + t ^ 2 / s ^ 2))) := by
      intro s hs
      have hs0 : 0 < s := hs
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * s / |t|), zero_sub,
        Real.rpow_neg_one]
      have hpre : (2 * s / |t|) * (φ s)⁻¹ = 2 * (1 / s) := by
        dsimp [φ]; field_simp [hs0.ne', hpos.ne']
      have hexp : -(|t| / 2) * (φ s + (φ s)⁻¹) = -(1 / 2) * (s ^ 2 + t ^ 2 / s ^ 2) := by
        dsimp [φ]
        rw [← sq_abs t]
        field_simp [hs0.ne', hpos.ne']
      rw [← mul_assoc, hpre, hexp, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  rw [normalProdPDFReal_apply, ProbabilityTheory.normalProductSumPDFReal_one one_pos ht, div_one,
    mul_one, Real.besselK_eq_basset_integral 0 hpos, hsub]
  ring

/-- Evenness `f_{YZ}(-t) = f_{YZ}(t)` of the normal-product density. -/
theorem normalProdPDFReal_neg (t : ℝ) : normalProdPDFReal (-t) = normalProdPDFReal t :=
  ProbabilityTheory.normalProductSumPDFReal_neg 1 1 t

/-- Nonnegativity `0 ≤ f_{YZ}(t)` of the normal-product density. -/
theorem normalProdPDFReal_nonneg (t : ℝ) : 0 ≤ normalProdPDFReal t :=
  ProbabilityTheory.normalProductSumPDFReal_nonneg 1 1 t

/-- Strict positivity `0 < f_{YZ}(t)` of the normal-product density for `0 < t`. -/
theorem normalProdPDFReal_pos {t : ℝ} (ht : 0 < t) : 0 < normalProdPDFReal t :=
  ProbabilityTheory.normalProductSumPDFReal_pos Nat.one_pos one_pos ht.ne'

/-- Integrability of `normalProdPDFReal` on `ℝ`. -/
theorem integrable_normalProdPDFReal : Integrable normalProdPDFReal :=
  ProbabilityTheory.integrable_normalProductSumPDFReal 1 1

/-- Total integral `∫ t, f_{YZ}(t) dt = 1` of the normal-product density. -/
theorem integral_normalProdPDFReal_eq_one : ∫ t, normalProdPDFReal t = 1 :=
  ProbabilityTheory.integral_normalProductSumPDFReal Nat.one_pos one_pos

/-- Half-line integral `∫ t in Set.Ioi 0, f_{YZ}(t) dt = 1 / 2` of the normal-product density. -/
theorem setIntegral_Ioi_normalProdPDFReal :
    ∫ t in Set.Ioi (0 : ℝ), normalProdPDFReal t = 1 / 2 := by
  have huniv := integral_normalProdPDFReal_eq_one
  have hev := integral_even_eq_two_mul_Ioi integrable_normalProdPDFReal normalProdPDFReal_neg
  linarith

/-- Half-line integral `∫ t in Set.Iic 0, f_{YZ}(t) dt = 1 / 2` of the normal-product density. -/
theorem setIntegral_Iic_normalProdPDFReal :
    ∫ t in Set.Iic (0 : ℝ), normalProdPDFReal t = 1 / 2 := by
  have hcomp := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) integrable_normalProdPDFReal
  rw [Set.compl_Iic, integral_normalProdPDFReal_eq_one, setIntegral_Ioi_normalProdPDFReal] at hcomp
  linarith

private lemma prob_mul_gaussianReal_measurableSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P.real {ω | Y ω * Z ω ∈ S} = ∫ t in S, normalProdPDFReal t := by
  have h1 : (.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) : ℝ≥0) = 1 := by ext; norm_num
  have hT : HasLaw (fun ω ↦ Y ω * Z ω) (ProbabilityTheory.normalProductMeasure 1) P := by
    simpa [mul_one] using ProbabilityTheory.hasLaw_mul_gaussianReal one_pos one_pos hYZ
      (by simpa [h1] using hY) (by simpa [h1] using hZ)
  have _ := ProbabilityTheory.isProbabilityMeasure_normalProductMeasure (s := 1) one_pos
  rw [hT.measureReal_eq (p := (· ∈ S)) hS, ProbabilityTheory.normalProductMeasure_def,
    Set.ofPred_mem_eq, ← integral_indicator_one hS,
    ProbabilityTheory.integral_normalProductSumMeasure_eq, ← integral_indicator hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S <;> simp [ht]

/-- **Product normal law (`sec:Examples`, eq. 298)**: For independent standard normal random
variables `Y, Z`, `P(Y * Z ∈ (a, b]) = ∫ t in a..b, normalProdPDFReal t` whenever `a ≤ b`. -/
theorem prob_mul_gaussianReal_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | Y ω * Z ω ∈ Set.Ioc a b} = ∫ t in a..b, normalProdPDFReal t := by
  rw [prob_mul_gaussianReal_measurableSet hYZ hY hZ measurableSet_Ioc,
    intervalIntegral.integral_of_le hab]

/-- Probability `P(Y * Z > 0) = 1 / 2` for independent standard normal variables `Y, Z`. -/
theorem prob_mul_gaussianReal_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | 0 < Y ω * Z ω} = 1 / 2 := by
  have hpos : {ω | 0 < Y ω * Z ω} = {ω | Y ω * Z ω ∈ Set.Ioi (0 : ℝ)} := rfl
  rw [hpos, prob_mul_gaussianReal_measurableSet hYZ hY hZ measurableSet_Ioi,
    setIntegral_Ioi_normalProdPDFReal]

/-- Probability `P(Y * Z < 0) = 1 / 2` for independent standard normal variables `Y, Z`. -/
theorem prob_mul_gaussianReal_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P.real {ω | Y ω * Z ω < 0} = 1 / 2 := by
  have hneg : {ω | Y ω * Z ω < 0} = {ω | Y ω * Z ω ∈ Set.Iio (0 : ℝ)} := rfl
  rw [hneg, prob_mul_gaussianReal_measurableSet hYZ hY hZ measurableSet_Iio,
    ← integral_Iic_eq_integral_Iio, setIntegral_Iic_normalProdPDFReal]

/-- Auxiliary function expressing `nonsymmLimitMax x y z` in terms of `x` and `t = y * z`. -/
def nonsymmMaxOfProd (x t : ℝ) : ℝ :=
  if 0 < t then affineAbsMax x (2 * Real.sqrt t) else Real.sqrt (x ^ 2 - 4 * t)

/-- Unapplied definitional equality for `nonsymmMaxOfProd`. -/
theorem nonsymmMaxOfProd_def :
    nonsymmMaxOfProd = fun x t ↦
      if 0 < t then affineAbsMax x (2 * Real.sqrt t) else Real.sqrt (x ^ 2 - 4 * t) := by
  unfold nonsymmMaxOfProd; rfl

/-- Evaluation formula for `nonsymmMaxOfProd`. -/
theorem nonsymmMaxOfProd_apply (x t : ℝ) :
    nonsymmMaxOfProd x t =
      if 0 < t then affineAbsMax x (2 * Real.sqrt t) else Real.sqrt (x ^ 2 - 4 * t) := by
  unfold nonsymmMaxOfProd; rfl

/-- Auxiliary function expressing `nonsymmLimitMin x y z` in terms of `x` and `t = y * z`. -/
def nonsymmMinOfProd (x t : ℝ) : ℝ :=
  if 0 < t then affineIntervalMin x (2 * Real.sqrt t) else |x|

/-- Unapplied definitional equality for `nonsymmMinOfProd`. -/
theorem nonsymmMinOfProd_def :
    nonsymmMinOfProd = fun x t ↦
      if 0 < t then affineIntervalMin x (2 * Real.sqrt t) else |x| := by
  unfold nonsymmMinOfProd; rfl

/-- Evaluation formula for `nonsymmMinOfProd`. -/
@[simp] theorem nonsymmMinOfProd_apply (x t : ℝ) :
    nonsymmMinOfProd x t =
      if 0 < t then affineIntervalMin x (2 * Real.sqrt t) else |x| := by
  unfold nonsymmMinOfProd; rfl

/-- Joint measurability of `(x, t) ↦ nonsymmMinOfProd x t`. -/
theorem measurable_nonsymmMinOfProd :
    Measurable (fun p : ℝ × ℝ ↦ nonsymmMinOfProd p.1 p.2) := by
  classical
  unfold nonsymmMinOfProd
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_fst.norm
  have hr : MeasurableSet {p : ℝ × ℝ | affineRootInUnit p.1 (2 * Real.sqrt p.2)} := by
    have heq : {p : ℝ × ℝ | affineRootInUnit p.1 (2 * Real.sqrt p.2)} =
        ((fun p : ℝ × ℝ ↦ 2 * Real.sqrt p.2) ⁻¹' {(0 : ℝ)}ᶜ) ∩
          ((fun p : ℝ × ℝ ↦ -p.1 / (2 * Real.sqrt p.2)) ⁻¹' Set.Icc (-1 : ℝ) 1) := by
      ext p; simp [affineRootInUnit_iff]
    rw [heq]
    exact ((measurableSet_singleton (0 : ℝ)).compl.preimage
      (measurable_const.mul measurable_snd.sqrt)).inter
      (measurableSet_Icc.preimage (measurable_fst.neg.div
        (measurable_const.mul measurable_snd.sqrt)))
  have hfun : (fun p : ℝ × ℝ ↦ affineIntervalMin p.1 (2 * Real.sqrt p.2)) =
      fun p ↦ if affineRootInUnit p.1 (2 * Real.sqrt p.2) then 0
        else min |p.1 - 2 * Real.sqrt p.2| |p.1 + 2 * Real.sqrt p.2| := by
    ext p; by_cases h : affineRootInUnit p.1 (2 * Real.sqrt p.2)
    · rw [affineIntervalMin_of_root h, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    · rw [affineIntervalMin_of_not_root h, affineAbsMin_apply,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  rw [hfun]
  exact Measurable.ite hr measurable_const
    (((measurable_fst.sub (measurable_const.mul measurable_snd.sqrt)).norm).min
      ((measurable_fst.add (measurable_const.mul measurable_snd.sqrt)).norm))

/-- Measurability of the sublevel set `{p : ℝ × ℝ | nonsymmMaxOfProd p.1 p.2 ≤ y}`. -/
theorem measurableSet_nonsymmMaxOfProd_le (y : ℝ) :
    MeasurableSet {p : ℝ × ℝ | nonsymmMaxOfProd p.1 p.2 ≤ y} := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ nonsymmMaxOfProd p.1 p.2) := by
    unfold nonsymmMaxOfProd
    simp_rw [affineAbsMax_def]
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ ?_
    · exact ((measurable_fst.sub (measurable_const.mul measurable_snd.sqrt)).norm).max
        ((measurable_fst.add (measurable_const.mul measurable_snd.sqrt)).norm)
    · exact ((measurable_fst.pow_const 2).sub (measurable_const.mul measurable_snd)).sqrt
  exact measurableSet_Iic.preimage hm

/-- Measurability of the zero locus `{p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = 0}`. -/
theorem measurableSet_nonsymmMinOfProd_eq_zero :
    MeasurableSet {p : ℝ × ℝ | nonsymmMinOfProd p.1 p.2 = 0} :=
  (measurableSet_singleton (0 : ℝ)).preimage measurable_nonsymmMinOfProd

/-- Measurability of the positive bounded strip
`{p : ℝ × ℝ | 0 < nonsymmMinOfProd p.1 p.2 ∧ nonsymmMinOfProd p.1 p.2 ≤ w}`. -/
theorem measurableSet_nonsymmMinOfProd_pos_le (w : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < nonsymmMinOfProd p.1 p.2 ∧ nonsymmMinOfProd p.1 p.2 ≤ w} :=
  (measurableSet_Ioi.preimage measurable_nonsymmMinOfProd).inter
    (measurableSet_Iic.preimage measurable_nonsymmMinOfProd)

/-- Standard normal probability of a symmetric closed interval `[-a, a]` for `0 ≤ a`. -/
theorem gaussian01_real_Icc_symm {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Icc (-a) a) = 2 * cdf (gaussianReal 0 1) a - 1 := by
  rw [measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
    Set.Ioo_subset_Icc_self Set.Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, cdf_gaussianReal_zero_one_neg]
  ring

/-- Standard normal probability of the symmetric pair of intervals
`[-(b + w), -b) ∪ (b, b + w]` for `0 < b` and `0 ≤ w`. -/
theorem gaussian01_real_Ico_neg_union_Ioc {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    (gaussianReal 0 1).real (Set.Ico (-(b + w)) (-b) ∪ Set.Ioc b (b + w)) =
      2 * (cdf (gaussianReal 0 1) (w + b) - cdf (gaussianReal 0 1) b) := by
  have hdisj : Disjoint (Set.Ico (-(b + w)) (-b)) (Set.Ioc b (b + w)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [measureReal_union hdisj measurableSet_Ioc,
    measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
      Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self,
    measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
      Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, cdf_gaussianReal_zero_one_neg]
  rw [add_comm w b]; ring

/-- Standard normal probability of `{x : ℝ | 0 < |x| ∧ |x| ≤ w}` for `0 ≤ w`. -/
theorem gaussian01_real_abs_pos_le {w : ℝ} (hw : 0 ≤ w) :
    (gaussianReal 0 1).real {x : ℝ | 0 < |x| ∧ |x| ≤ w} =
      2 * (cdf (gaussianReal 0 1) w - cdf (gaussianReal 0 1) 0) := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hset : {x : ℝ | 0 < |x| ∧ |x| ≤ w} = Set.Icc (-w) w \ {(0 : ℝ)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff,
      abs_pos, abs_le]
    tauto
  rw [hset, measureReal_sdiff (Set.singleton_subset_iff.mpr (Set.mem_Icc.mpr ⟨by linarith, hw⟩))
    (measurableSet_singleton (0 : ℝ)),
    gaussian01_real_Icc_symm hw, measureReal_def, measure_singleton]
  simp only [ENNReal.toReal_zero, sub_zero, cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- Interval integral of the shifted standard normal density `u ↦ gaussianPDFReal 0 1 (u + c)`. -/
theorem integral_Ioc_gaussianPDFReal_shift (c w : ℝ) :
    ∫ u in (0 : ℝ)..w, gaussianPDFReal 0 1 (u + c) =
      cdf (gaussianReal 0 1) (w + c) - cdf (gaussianReal 0 1) c := by
  have hcont : Continuous (fun u : ℝ ↦ gaussianPDFReal 0 1 (u + c)) := by
    rw [gaussianPDFReal_def]; fun_prop
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x + c))
        (gaussianPDFReal 0 1 (u + c)) u := by
    intro u _
    have h := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u + c)).comp u
      ((hasDerivAt_id u).add_const c)
    simpa [Function.comp_def] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 w), zero_add]

/-- Independence of `X` and `Y * Z` deduced from `iIndepFun ![X, Y, Z] P`. -/
theorem indepFun_mul_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} (hindep : iIndepFun ![X, Y, Z] P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    IndepFun X (fun ω ↦ Y ω * Z ω) P := by
  have hm : ∀ i : Fin 3, AEMeasurable (![X, Y, Z] i) P := by
    intro i; fin_cases i <;> [exact hX; exact hY; exact hZ]
  exact hindep.indepFun_mul_right₀ hm 0 1 2 (by decide) (by decide)

end

end

end Papers.arxiv_2305_11971
