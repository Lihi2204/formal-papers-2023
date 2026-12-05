module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.Spectral
public import PaperLib.Analysis.UnboundedOperator.Complexification
public import TauCeti.Analysis.Semigroups.Complexification

import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
import PaperLib.Analysis.Normed.ComplexificationSpectrum
import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Spectral Mapping, Compact Spectral Lifting, and Positive Perron–Frobenius for C₀-Semigroups

This module establishes the core C₀-semigroup spectral tools used in Sections 2 and 3 of
Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
(`arXiv:2302.12613v1`), under standard Lean axioms:

1. **Gelfand spectral radius identity**: for any `C₀`-semigroup `S` on a real Banach space and
   `t > 0`, `gelfandRadius (S.realOperator t) = Real.exp (S.growthBound.toReal * t)` when
   `S.growthBound ≠ ⊥` and `0` when `S.growthBound = ⊥`, yielding unconditional sign equivalences
   between `S.growthBound` and `gelfandRadius (S.realOperator t) - 1`.
2. **Single-time compact spectral lifting**: if `S.realOperator t₁` is compact for some `t₁ > 0`,
   then `complexSpectralBound S.generator.complexify = S.growthBound`.
3. **Compact positive Perron–Frobenius**: if `S` is a positive `C₀`-semigroup on an ordered Banach
   space with a closed total positive cone and `S.realOperator t₁` is compact for some `t₁ > 0`,
   then whenever `S.growthBound ≠ ⊥`, `S.growthBound.toReal` is a real eigenvalue of `S.generator`
   with a nonzero positive eigenvector, so `spectralBound S.generator = S.growthBound`.

## Main declarations

* `realOperator_pow`, `gelfandRadius_realOperator_le_exp_of_hasGrowthBound`,
  `growthBound_le_of_gelfandRadius_lt_exp`, `gelfandRadius_realOperator_eq_zero_iff`,
  `gelfandRadius_realOperator_eq_exp_toReal`, `growthBound_eq_log_gelfandRadius_div`
* `growthBound_lt_zero_iff_gelfandRadius_lt_one`,
  `growthBound_eq_zero_iff_gelfandRadius_eq_one`,
  `zero_lt_growthBound_iff_one_lt_gelfandRadius`
* `complexGenerator_complexify_eq`, `realOperator_apply_eq_exp_smul_of_generator_eq`,
  `realOperator_apply_eq_cexp_smul_of_complexGenerator_eq`,
  `complexSpectralBound_complexify_eq_growthBound_of_isCompactOperator`
* `exists_nonneg_eigenvector_generator_of_isPositive_of_isCompactOperator`,
  `spectralBound_generator_eq_growthBound_of_isPositive_of_isCompactOperator`

## Source correspondence

* `main.tex`, Sections 2–3 (lines 158–164, 449–453, 544–547,
  572–576): spectral mapping $\omega(\mathcal{T}) = t_0^{-1} \ln r(\mathcal{T}(t_0))$ and
  equality of spectral bound and growth bound for eventually compact positive semigroups.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

open TauCeti TauCeti.Semigroups

section GelfandGrowthBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Power identity for the real-time semigroup operator at nonnegative time `t`. -/
theorem realOperator_pow (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (S.realOperator t) ^ n = S.realOperator ((n : ℝ) * t) := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def, Nat.cast_zero, zero_mul, S.realOperator_zero]
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (S.realOperator_add ((n : ℝ) * t) t (mul_nonneg (Nat.cast_nonneg n) ht) ht).symm

/-- Any growth exponent `ω` bounds `gelfandRadius (S.realOperator t) ≤ Real.exp (ω * t)`. -/
theorem gelfandRadius_realOperator_le_exp_of_hasGrowthBound
    {S : StronglyContinuousSemigroup X} {ω M t : ℝ} (hb : S.HasGrowthBound ω M) (ht : 0 ≤ t) :
    gelfandRadius (S.realOperator t) ≤ Real.exp (ω * t) := by
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  have hlim : Tendsto (fun n : ℕ ↦ M ^ ((n : ℝ)⁻¹) * Real.exp (ω * t)) atTop
      (𝓝 (1 * Real.exp (ω * t))) := by
    refine Tendsto.mul ?_ tendsto_const_nhds
    exact ((Real.continuous_const_rpow hM.ne').tendsto' 0 1 (Real.rpow_zero M)).comp
      tendsto_inv_atTop_nhds_zero_nat
  rw [one_mul] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius (S.realOperator t)) hlim ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [realOperator_pow S ht n]
  have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht
  have hpow : ‖S.realOperator ((n : ℝ) * t)‖ ≤ M * (Real.exp (ω * t)) ^ n := by
    refine (hb.bound ((n : ℝ) * t) hnt).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have hr := Real.rpow_le_rpow (norm_nonneg _) hpow (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine hr.trans_eq ?_
  rw [Real.mul_rpow hM.le (pow_nonneg (Real.exp_nonneg _) _),
    Real.pow_rpow_inv_natCast (Real.exp_nonneg _) hn]

variable [CompleteSpace X]

/-- If `gelfandRadius (S.realOperator t) < Real.exp (ω * t)` at some `t > 0`, then
`S.growthBound ≤ ω`. -/
theorem growthBound_le_of_gelfandRadius_lt_exp
    {S : StronglyContinuousSemigroup X} {ω t : ℝ} (ht : 0 < t)
    (h : gelfandRadius (S.realOperator t) < Real.exp (ω * t)) :
    S.growthBound ≤ (ω : EReal) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (((tendsto_gelfandRadius (S.realOperator t)).eventually (gt_mem_nhds h)).and
      (eventually_ne_atTop 0))
  set k : ℕ := max n 1
  have hk_ne : k ≠ 0 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hlt := (hn k (le_max_left n 1)).1
  have hle : ‖(S.realOperator t) ^ k‖ ^ ((k : ℝ)⁻¹) ≤ Real.exp (ω * t) := hlt.le
  have hpow := Real.rpow_le_rpow (by positivity) hle (Nat.cast_nonneg k)
  rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
    Real.rpow_natCast, ← Real.exp_nat_mul, realOperator_pow S ht.le k] at hpow
  have hnorm : ‖S.realOperator ((k : ℝ) * t)‖ ≤ Real.exp (ω * ((k : ℝ) * t)) := by
    refine hpow.trans_eq ?_
    congr 1
    ring
  exact S.growthBound_le_of_norm_realOperator_le_exp (mul_pos hk_pos ht) hnorm

/-- For `t > 0`, `gelfandRadius (S.realOperator t) = 0` iff `S.growthBound = ⊥`. -/
theorem gelfandRadius_realOperator_eq_zero_iff
    (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t) :
    gelfandRadius (S.realOperator t) = 0 ↔ S.growthBound = ⊥ := by
  constructor
  · intro h0
    rw [EReal.eq_bot_iff_forall_lt]
    intro ω
    have hlt : gelfandRadius (S.realOperator t) < Real.exp ((ω - 1) * t) := by
      rw [h0]
      exact Real.exp_pos _
    exact (growthBound_le_of_gelfandRadius_lt_exp ht hlt).trans_lt
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt ω))
  · intro hbot
    refine le_antisymm ?_ (gelfandRadius_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hlt : S.growthBound < ((Real.log ε / t : ℝ) : EReal) := hbot ▸ EReal.bot_lt_coe _
    obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hlt
    refine (gelfandRadius_realOperator_le_exp_of_hasGrowthBound hb ht.le).trans_eq ?_
    rw [div_mul_cancel₀ _ ht.ne', Real.exp_log hε]

/-- When `S.growthBound ≠ ⊥` and `t > 0`,
`gelfandRadius (S.realOperator t) = Real.exp (S.growthBound.toReal * t)`. -/
theorem gelfandRadius_realOperator_eq_exp_toReal
    {S : StronglyContinuousSemigroup X} (hbot : S.growthBound ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    gelfandRadius (S.realOperator t) = Real.exp (S.growthBound.toReal * t) := by
  set g : ℝ := S.growthBound.toReal
  have hg : (g : EReal) = S.growthBound := EReal.coe_toReal S.growthBound_lt_top.ne hbot
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun n : ℕ ↦ Real.exp ((g + 1 / ((n : ℝ) + 1)) * t)) atTop
        (𝓝 (Real.exp (g * t))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (g + 1 / ((n : ℝ) + 1)) * t) atTop (𝓝 (g * t)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const t
      exact (Real.continuous_exp.tendsto _).comp h0
    refine ge_of_tendsto hlim ?_
    filter_upwards with n
    have hlt : S.growthBound < ((g + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hg, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hlt
    exact gelfandRadius_realOperator_le_exp_of_hasGrowthBound hb ht.le
  · have hlim : Tendsto (fun n : ℕ ↦ Real.exp ((g - 1 / ((n : ℝ) + 1)) * t)) atTop
        (𝓝 (Real.exp (g * t))) := by
      have h0 : Tendsto (fun n : ℕ ↦ (g - 1 / ((n : ℝ) + 1)) * t) atTop (𝓝 (g * t)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).mul_const t
      exact (Real.continuous_exp.tendsto _).comp h0
    refine le_of_tendsto hlim ?_
    filter_upwards with n
    by_contra! hlt
    have hle := growthBound_le_of_gelfandRadius_lt_exp ht hlt
    rw [← hg, EReal.coe_le_coe_iff] at hle
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Logarithmic formula `S.growthBound.toReal = Real.log (gelfandRadius (S.realOperator t)) / t`
for `t > 0` when `S.growthBound ≠ ⊥`. -/
theorem growthBound_eq_log_gelfandRadius_div
    {S : StronglyContinuousSemigroup X} (hbot : S.growthBound ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    S.growthBound.toReal = Real.log (gelfandRadius (S.realOperator t)) / t := by
  rw [gelfandRadius_realOperator_eq_exp_toReal hbot ht, Real.log_exp,
    mul_div_cancel_right₀ _ ht.ne']

/-- Unconditional sign equivalence (`< 0`): `S.growthBound < 0` iff
`gelfandRadius (S.realOperator t) < 1` for `t > 0`. -/
theorem growthBound_lt_zero_iff_gelfandRadius_lt_one
    (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t) :
    S.growthBound < 0 ↔ gelfandRadius (S.realOperator t) < 1 := by
  rcases eq_or_ne S.growthBound ⊥ with hbot | hne
  · have hr : gelfandRadius (S.realOperator t) = 0 :=
      (gelfandRadius_realOperator_eq_zero_iff S ht).mpr hbot
    rw [hbot, hr]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ EReal.bot_lt_coe 0⟩
  · have hg : (S.growthBound.toReal : EReal) = S.growthBound :=
      EReal.coe_toReal S.growthBound_lt_top.ne hne
    have hmul : S.growthBound.toReal * t < 0 ↔ S.growthBound.toReal < 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h ht⟩
    rw [gelfandRadius_realOperator_eq_exp_toReal hne ht, Real.exp_lt_one_iff, hmul,
      ← EReal.coe_lt_coe_iff, hg, EReal.coe_zero]

/-- Unconditional sign equivalence (`= 0`): `S.growthBound = 0` iff
`gelfandRadius (S.realOperator t) = 1` for `t > 0`. -/
theorem growthBound_eq_zero_iff_gelfandRadius_eq_one
    (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t) :
    S.growthBound = 0 ↔ gelfandRadius (S.realOperator t) = 1 := by
  rcases eq_or_ne S.growthBound ⊥ with hbot | hne
  · have hr : gelfandRadius (S.realOperator t) = 0 :=
      (gelfandRadius_realOperator_eq_zero_iff S ht).mpr hbot
    rw [hbot, hr]
    simp
  · have hg : (S.growthBound.toReal : EReal) = S.growthBound :=
      EReal.coe_toReal S.growthBound_lt_top.ne hne
    rw [gelfandRadius_realOperator_eq_exp_toReal hne ht, Real.exp_eq_one_iff,
      mul_eq_zero, or_iff_left ht.ne', ← EReal.coe_eq_coe_iff, hg, EReal.coe_zero]

/-- Unconditional sign equivalence (`0 <`): `0 < S.growthBound` iff
`1 < gelfandRadius (S.realOperator t)` for `t > 0`. -/
theorem zero_lt_growthBound_iff_one_lt_gelfandRadius
    (S : StronglyContinuousSemigroup X) {t : ℝ} (ht : 0 < t) :
    0 < S.growthBound ↔ 1 < gelfandRadius (S.realOperator t) := by
  rcases eq_or_ne S.growthBound ⊥ with hbot | hne
  · have hr : gelfandRadius (S.realOperator t) = 0 :=
      (gelfandRadius_realOperator_eq_zero_iff S ht).mpr hbot
    rw [hbot, hr]
    exact ⟨fun h ↦ False.elim (not_lt_of_ge bot_le h), fun h ↦ by linarith⟩
  · have hg : (S.growthBound.toReal : EReal) = S.growthBound :=
      EReal.coe_toReal S.growthBound_lt_top.ne hne
    rw [gelfandRadius_realOperator_eq_exp_toReal hne ht, Real.one_lt_exp_iff,
      mul_pos_iff_of_pos_right ht, ← EReal.coe_lt_coe_iff, hg, EReal.coe_zero]

end GelfandGrowthBound

section CompactSpectralLifting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The complex generator of `S.complexify` coincides with `S.generator.complexify`. -/
theorem complexGenerator_complexify_eq (S : StronglyContinuousSemigroup X) :
    S.complexify.complexGenerator S.isComplexLinear_complexify = S.generator.complexify := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨z, w⟩
  exact (S.mem_complexify_complexGenerator_graph_iff z w).trans
    (S.generator.mem_graph_complexify_iff z w).symm

/-- Growth bound of `S.complexify` equals `S.growthBound`. -/
theorem growthBound_complexify_eq (S : StronglyContinuousSemigroup X) :
    S.complexify.growthBound = S.growthBound := by
  simp only [StronglyContinuousSemigroup.growthBound_def]
  simp_rw [S.hasGrowthBound_complexify_iff]

private lemma commute_complexLinearOperator_complexify (S : StronglyContinuousSemigroup X)
    (t₁ u : ℝ≥0) :
    Commute ((S t₁).complexify)
      (S.complexify.complexLinearOperator S.isComplexLinear_complexify u) := by
  rw [← S.complexLinearOperator_complexify t₁]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [mul_apply_eq_comp, S.complexify.complexLinearOperator_apply]
  rw [← S.complexify.map_add_apply, ← S.complexify.map_add_apply, add_comm]

variable [CompleteSpace X]

/-- Every real eigenvector `A v = ω • v` satisfies `S(t) v = exp(ω t) • v` for `t ≥ 0`. -/
theorem realOperator_apply_eq_exp_smul_of_generator_eq (S : StronglyContinuousSemigroup X)
    {v : S.generator.domain} {ω : ℝ} (hv : S.generator v = ω • (v : X)) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t (v : X) = Real.exp (ω * t) • (v : X) := by
  let u : ℝ → X := fun s ↦ Real.exp (ω * s) • (v : X)
  let u' : ℝ → X := fun s ↦ (ω * Real.exp (ω * s)) • (v : X)
  have hclass : IsClassicalSolution S.generator (v : X) u := by
    rw [isClassicalSolution_iff]
    refine ⟨by simp [u], u', ?_, fun s _ ↦ ?_⟩
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).smul continuous_const).continuousOn
    · have hus : u s ∈ S.generator.domain := S.generator.domain.smul_mem _ v.2
      refine ⟨hus, ?_, ?_⟩
      · have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
          simpa using (hasDerivAt_id s).const_mul ω
        simpa [mul_comm] using (hlin.exp.smul_const (v : X)).hasDerivWithinAt
      · have hmk : (⟨u s, hus⟩ : S.generator.domain) = Real.exp (ω * s) • v :=
          Subtype.ext rfl
        change u' s = S.generator ⟨u s, hus⟩
        rw [hmk, S.generator.map_smul, hv, smul_smul, mul_comm]
  exact (hclass.eq_realOperator ht).symm

/-- Every complex eigenvector `A v = λ • v` of a complex-linear semigroup satisfies
`S(t) v = cexp(λ t) • v` for `t ≥ 0`. -/
theorem realOperator_apply_eq_cexp_smul_of_complexGenerator_eq
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (S : StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear)
    {v : (S.complexGenerator hS).domain} {lam : ℂ}
    (hv : S.complexGenerator hS v = lam • (v : Z)) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t (v : Z) = Complex.exp (lam * (t : ℂ)) • (v : Z) := by
  let A := S.complexGenerator hS
  let u : ℝ → Z := fun s ↦ Complex.exp (lam * (s : ℂ)) • (v : Z)
  let u' : ℝ → Z := fun s ↦ (Complex.exp (lam * (s : ℂ)) * lam) • (v : Z)
  have hclass : IsClassicalSolution S.generator (v : Z) u := by
    rw [isClassicalSolution_iff]
    refine ⟨by simp [u], u', ?_, fun s _ ↦ ?_⟩
    · exact (((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).mul continuous_const).smul continuous_const).continuousOn
    · have husA : u s ∈ A.domain := A.domain.smul_mem _ v.2
      have hus : u s ∈ S.generator.domain := by
        rw [← S.complexGenerator_restrictScalars hS, LinearPMap.mem_restrictScalars_domain ℝ]
        exact husA
      refine ⟨hus, ?_, ?_⟩
      · have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (lam * (r : ℂ)))
            (Complex.exp (lam * (s : ℂ)) * lam) s := by
          have hlin : HasDerivAt (fun z : ℂ ↦ Complex.exp (lam * z))
              (Complex.exp (lam * (s : ℂ)) * lam) (s : ℂ) := by
            have h1 : HasDerivAt (fun z : ℂ ↦ lam * z) lam (s : ℂ) := by
              simpa using (hasDerivAt_id (s : ℂ)).const_mul lam
            exact (Complex.hasDerivAt_exp (lam * (s : ℂ))).comp (s : ℂ) h1
          exact hlin.comp_ofReal
        exact (hexp.smul_const (v : Z)).hasDerivWithinAt
      · have hmkA : (⟨u s, husA⟩ : A.domain) = Complex.exp (lam * (s : ℂ)) • v :=
          Subtype.ext rfl
        have hgen_eq : S.generator ⟨u s, hus⟩ = A ⟨u s, husA⟩ :=
          (S.complexGenerator_apply hS ⟨u s, husA⟩).symm
        change u' s = S.generator ⟨u s, hus⟩
        rw [hgen_eq, hmkA, A.map_smul, hv, smul_smul]
  exact (hclass.eq_realOperator ht).symm

private lemma mapsTo_maxGenEigenspace_of_commute {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {T L : Z →ₗ[ℂ] Z} (hcomm : Commute T L) (μ : ℂ) :
    ∀ x ∈ Module.End.maxGenEigenspace T μ, L x ∈ Module.End.maxGenEigenspace T μ := by
  intro x hx
  obtain ⟨n, -, hn⟩ := Module.End.mem_genEigenspace.mp hx
  rw [LinearMap.mem_ker] at hn
  refine Module.End.mem_genEigenspace.mpr ⟨n, le_top, LinearMap.mem_ker.mpr ?_⟩
  have hcomm_n : Commute ((T - μ • (1 : Module.End ℂ Z)) ^ n) L :=
    (hcomm.sub_left ((Commute.one_left L).smul_left μ)).pow_left n
  rw [← mul_apply_eq_comp, hcomm_n.eq, mul_apply_eq_comp, hn, map_zero]

private lemma sub_smul_pow_apply_eq_of_eq_smul {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (T : Z →ₗ[ℂ] Z) {w : Z} {ν μ : ℂ} (hw : T w = ν • w) :
    ∀ n : ℕ, ((T - μ • (1 : Module.End ℂ Z)) ^ n) w = (ν - μ) ^ n • w := fun n ↦ by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, hw, ← sub_smul, smul_smul, ← pow_succ]

open ContinuousLinearMap in
private lemma finiteDim_pointRiesz {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [CompleteSpace Z] {T : Z →L[ℂ] Z} {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (hlt : T.essentialSpectralRadiusReal < ‖μ‖) :
    FiniteDimensional ℂ
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap) :=
  finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt hμ hlt

/-- Single-time compact spectral lifting: if `S.realOperator t₁` is compact for some `t₁ > 0`,
then `complexSpectralBound S.generator.complexify = S.growthBound`. -/
theorem complexSpectralBound_complexify_eq_growthBound_of_isCompactOperator
    (S : StronglyContinuousSemigroup X) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hcomp : IsCompactOperator (S.realOperator t₁ : X → X)) :
    complexSpectralBound S.generator.complexify = S.growthBound := by
  have hle : complexSpectralBound S.generator.complexify ≤ S.growthBound := by
    rw [← complexGenerator_complexify_eq S, ← growthBound_complexify_eq S]
    exact S.complexify.complexSpectralBound_complexGenerator_le_growthBound
      S.isComplexLinear_complexify
  rcases eq_or_ne S.growthBound ⊥ with hbot | hne_bot
  · exact le_antisymm hle (hbot ▸ bot_le)
  refine le_antisymm hle ?_
  have hnt_X : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne_bot S.growthBound_subsingleton
  let Z := Complexification X
  have hnt_Z : Nontrivial Z := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine ⟨Complexification.ofReal x, 0, fun h0 ↦ ?_⟩
    exact hx (by simpa using congrArg Complexification.re h0)
  have hnt_End : Nontrivial (Z →L[ℂ] Z) := by
    obtain ⟨z, hz⟩ := exists_ne (0 : Z)
    exact ⟨1, 0, fun h0 ↦ hz (by simpa using congrArg (fun L : Z →L[ℂ] Z ↦ L z) h0)⟩
  set S_C := S.complexify
  have hSC := S.isComplexLinear_complexify
  set A_C := S_C.complexGenerator hSC
  let T₁ : Z →L[ℂ] Z := (S.realOperator t₁).complexify
  have hr_eq : gelfandRadius T₁ = Real.exp (S.growthBound.toReal * t₁) := by
    rw [ContinuousLinearMap.gelfandRadius_complexify,
      gelfandRadius_realOperator_eq_exp_toReal hne_bot ht₁]
  have hr_pos : 0 < gelfandRadius T₁ := hr_eq ▸ Real.exp_pos _
  obtain ⟨μ, hμ_spec, hμ_nn⟩ := spectrum.exists_nnNorm_eq_spectralRadius T₁
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hμ_nn
  have hμ_norm : ‖μ‖ = gelfandRadius T₁ := by
    simpa [ENNReal.toReal_ofReal hr_pos.le] using congrArg ENNReal.toReal hμ_nn
  have hcomp_t₁ : IsCompactOperator (S t₁.toNNReal : X → X) := by
    simpa only [S.realOperator_def] using hcomp
  have hT₁_comp : IsCompactOperator T₁ := by
    have : IsCompactOperator (S.realOperator t₁) := hcomp
    exact this.complexify
  have hT₁_esr : T₁.essentialSpectralRadiusReal = 0 :=
    ContinuousLinearMap.essentialSpectralRadiusReal_of_isCompactOperator hT₁_comp
  have hlt_esr : T₁.essentialSpectralRadiusReal < ‖μ‖ := by
    rw [hT₁_esr, hμ_norm]
    exact hr_pos
  let M : Submodule ℂ Z := Module.End.maxGenEigenspace T₁.toLinearMap μ
  have hM_eq : M = LinearMap.range ((T₁.toLinearMap.toPMap ⊤).pointRieszProjection μ).toLinearMap :=
    ContinuousLinearMap.maxGenEigenspace_eq_range_pointRieszProjection_of_essentialSpectralRadius_lt
      hμ_spec hlt_esr
  have hM_fin : FiniteDimensional ℂ M := by
    rw [hM_eq]
    exact finiteDim_pointRiesz hμ_spec hlt_esr
  have hM_closed : IsClosed (M : Set Z) := M.isClosed_of_finiteDimensional
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hP_ne : (T₁.toLinearMap.toPMap ⊤).pointRieszProjection μ ≠ 0 :=
    LinearPMap.pointRieszProjection_ne_zero
      (ContinuousLinearMap.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ_spec hlt_esr)
  have hM_nt : Nontrivial M := by
    rw [not_subsingleton_iff_nontrivial.symm]
    intro hsub
    apply hP_ne
    apply ContinuousLinearMap.ext
    intro z
    rw [zero_apply]
    have hzM : (T₁.toLinearMap.toPMap ⊤).pointRieszProjection μ z ∈ M := by
      rw [hM_eq]; exact ⟨z, rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨_, hzM⟩ : M) 0)
  have hM_inv : ∀ (u : ℝ≥0) (x : Z), x ∈ M → S_C.realOperator (u : ℝ) x ∈ M := by
    intro u x hx
    have hcomm : Commute T₁.toLinearMap (S_C.complexLinearOperator hSC u).toLinearMap := by
      have hc := commute_complexLinearOperator_complexify S t₁.toNNReal u
      have hT₁' : T₁ = (S t₁.toNNReal).complexify := by
        simp only [T₁, S.realOperator_def]
      rw [← hT₁'] at hc
      change T₁.toLinearMap * (S_C.complexLinearOperator hSC u).toLinearMap =
        (S_C.complexLinearOperator hSC u).toLinearMap * T₁.toLinearMap
      exact congrArg ContinuousLinearMap.toLinearMap hc.eq
    rw [S_C.realOperator_coe, ← S_C.complexLinearOperator_apply hSC u]
    exact mapsTo_maxGenEigenspace_of_commute hcomm μ x hx
  have hM_inv_real : ∀ (u : ℝ) (x : Z), x ∈ M → S_C.realOperator u x ∈ M := fun u x hx ↦ by
    rw [S_C.realOperator_def]
    simpa only [S_C.realOperator_coe] using hM_inv u.toNNReal x hx
  let orbitM : ℝ → M → M := fun u x ↦ ⟨S_C.realOperator u (x : Z), hM_inv_real u x x.2⟩
  have horbitM_cont : ∀ x : M, Continuous (fun u ↦ orbitM u x) := fun x ↦
    (S_C.continuous_realOperator_apply (x : Z)).subtype_mk _
  let J : ℝ → M →ₗ[ℂ] M := fun h ↦
    { toFun := fun x ↦ h⁻¹ • ∫ u in Set.Ioc 0 h, orbitM u x
      map_add' := fun x y ↦ by
        have hint_x : IntegrableOn (fun u ↦ orbitM u x) (Set.Ioc 0 h) volume :=
          ((horbitM_cont x).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        have hint_y : IntegrableOn (fun u ↦ orbitM u y) (Set.Ioc 0 h) volume :=
          ((horbitM_cont y).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        have hadd : (fun u ↦ orbitM u (x + y)) = fun u ↦ orbitM u x + orbitM u y := by
          funext u
          apply Subtype.ext
          exact (S_C.realOperator u).map_add (x : Z) (y : Z)
        rw [hadd, integral_add hint_x hint_y, smul_add]
      map_smul' := fun c x ↦ by
        have hsm : (fun u ↦ orbitM u (c • x)) = fun u ↦ c • orbitM u x := by
          funext u
          apply Subtype.ext
          exact hSC.realOperator_map_smul u c (x : Z)
        rw [hsm, integral_smul, RingHom.id_apply, smul_comm] }
  have hJ_coe : ∀ (h : ℝ) (x : M),
      ((J h x : M) : Z) = h⁻¹ • ∫ u in Set.Ioc 0 h, S_C.realOperator u (x : Z) := fun h x ↦ by
    have hint : IntegrableOn (fun u ↦ orbitM u x) (Set.Ioc 0 h) volume :=
      ((horbitM_cont x).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    change ((h⁻¹ • ∫ u in Set.Ioc 0 h, orbitM u x : M) : Z) = _
    rw [Submodule.coe_smul_of_tower]
    congr 1
    simpa [orbitM] using (M.subtypeL.integral_comp_comm hint).symm
  obtain ⟨ωS, MS, hbS⟩ := S_C.existsGrowthBound
  let K₀ : ℝ := MS * Real.exp (max ωS 0 * 1)
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _)
  have hJ_bound : ∀ {h : ℝ} (_hh0 : 0 < h) (_hh1 : h ≤ 1) (x : M), ‖J h x‖ ≤ K₀ * ‖x‖ := by
    intro h hh0 hh1 x
    have h1 : ‖J h x‖ = h⁻¹ * ‖∫ u in Set.Ioc 0 h, orbitM u x‖ := by
      change ‖h⁻¹ • ∫ u in Set.Ioc 0 h, orbitM u x‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh0)]
    have h2 : ‖∫ u in Set.Ioc 0 h, orbitM u x‖ ≤ ∫ u in Set.Ioc 0 h, ‖orbitM u x‖ :=
      norm_integral_le_integral_norm _
    have h3 : ∫ u in Set.Ioc 0 h, ‖orbitM u x‖ ≤ ∫ _u in Set.Ioc 0 h, (K₀ * ‖x‖) := by
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun u hu ↦ ?_
      · exact ((horbitM_cont x).norm.continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      · change ‖S_C.realOperator u (x : Z)‖ ≤ K₀ * ‖x‖
        exact ((S_C.realOperator u).le_opNorm (x : Z)).trans
          (mul_le_mul_of_nonneg_right
            (hbS.norm_le_mul_exp_max_zero_mul_of_le hu.1.le (hu.2.trans hh1)) (norm_nonneg x))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh0.le, sub_zero] at h3
    calc ‖J h x‖ = h⁻¹ * ‖∫ u in Set.Ioc 0 h, orbitM u x‖ := h1
      _ ≤ h⁻¹ * (h * (K₀ * ‖x‖)) := mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr hh0.le)
      _ = K₀ * ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hh0.ne', one_mul]
  have hex_inj : ∃ k : ℕ, Function.Injective (J (1 / ((k : ℝ) + 1))) := by
    by_contra hnot
    push Not at hnot
    have hstep : ∀ k : ℕ, ∃ y : M, ‖y‖ = 1 ∧ J (1 / ((k : ℝ) + 1)) y = 0 := fun k ↦ by
      have hker : LinearMap.ker (J (1 / ((k : ℝ) + 1))) ≠ ⊥ := by
        intro hbot
        exact hnot k (LinearMap.ker_eq_bot.mp hbot)
      obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨(‖x‖ : ℝ)⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
      · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
          LinearMap.mem_ker.mp hx_mem, smul_zero]
    choose y hy_norm hy_zero using hstep
    have hcomp_sph : IsCompact (Metric.sphere (0 : M) 1) := isCompact_sphere (0 : M) 1
    obtain ⟨y₀, hy₀_mem, ψ, hψ_mono, hy_lim⟩ :=
      hcomp_sph.tendsto_subseq fun k ↦ mem_sphere_zero_iff_norm.mpr (hy_norm k)
    have hy₀_ne : (y₀ : Z) ≠ 0 := by
      intro h0
      have hn : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hy₀_mem
      have h0' : y₀ = 0 := Subtype.ext h0
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    have htend_zero : Tendsto (fun k : ℕ ↦ ((J (1 / (((ψ k : ℕ) : ℝ) + 1)) y₀ : M) : Z))
        atTop (𝓝 (0 : Z)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ K₀ * ‖y₀ - y (ψ k)‖)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · have hk0 : (0 : ℝ) < 1 / (((ψ k : ℕ) : ℝ) + 1) := by positivity
        have hk1 : (1 : ℝ) / (((ψ k : ℕ) : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ψ k)]) (by positivity)
        have heq : J (1 / (((ψ k : ℕ) : ℝ) + 1)) y₀ =
            J (1 / (((ψ k : ℕ) : ℝ) + 1)) (y₀ - y (ψ k)) := by
          rw [map_sub, hy_zero (ψ k), sub_zero]
        change ‖J (1 / (((ψ k : ℕ) : ℝ) + 1)) y₀‖ ≤ K₀ * ‖y₀ - y (ψ k)‖
        rw [heq]
        exact hJ_bound hk0 hk1 (y₀ - y (ψ k))
      · simpa only [Function.comp_apply, norm_sub_rev, mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim).const_mul K₀
    have htend_y₀ : Tendsto (fun k : ℕ ↦ ((J (1 / (((ψ k : ℕ) : ℝ) + 1)) y₀ : M) : Z))
        atTop (𝓝 (y₀ : Z)) := by
      have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((ψ k : ℕ) : ℝ) + 1)) atTop
          (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp
          hψ_mono.tendsto_atTop, Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
      exact ((S_C.tendsto_average_orbit_zero (y₀ : Z)).comp hsub).congr fun k ↦ by
        simp only [Function.comp_apply, one_div]
        exact (hJ_coe _ y₀).symm
    exact hy₀_ne (tendsto_nhds_unique htend_y₀ htend_zero)
  obtain ⟨k₀, hk₀_inj⟩ := hex_inj
  set h₀ : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hh₀_pos : 0 < h₀ := by positivity
  have hk₀_surj : Function.Surjective (J h₀) := LinearMap.surjective_of_injective hk₀_inj
  have hM_sub : ∀ y : M, (y : Z) ∈ A_C.domain ∧ A_C ⟨(y : Z), by
      obtain ⟨x, rfl⟩ := hk₀_surj y
      rw [hJ_coe, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      refine A_C.domain.smul_mem ((h₀⁻¹ : ℝ) : ℂ) ?_
      rw [S_C.complexGenerator_domain hSC, S_C.mem_complexDomain_iff hSC]
      exact S_C.integral_orbit_mem_domain (x : Z) h₀⟩ ∈ M := by
    intro y
    obtain ⟨x, rfl⟩ := hk₀_surj y
    have hint_dom : (∫ u in Set.Ioc 0 h₀, S_C.realOperator u (x : Z)) ∈ A_C.domain := by
      rw [S_C.complexGenerator_domain hSC, S_C.mem_complexDomain_iff hSC]
      exact S_C.integral_orbit_mem_domain (x : Z) h₀
    have hdom : ((J h₀ x : M) : Z) ∈ A_C.domain := by
      rw [hJ_coe, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact A_C.domain.smul_mem ((h₀⁻¹ : ℝ) : ℂ) hint_dom
    refine ⟨hdom, ?_⟩
    have hmk1 : (⟨((J h₀ x : M) : Z), hdom⟩ : A_C.domain) =
        ((h₀⁻¹ : ℝ) : ℂ) • ⟨∫ u in Set.Ioc 0 h₀, S_C.realOperator u (x : Z), hint_dom⟩ := by
      apply Subtype.ext
      rw [hJ_coe, Submodule.coe_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hAC_int : A_C ⟨∫ u in Set.Ioc 0 h₀, S_C.realOperator u (x : Z), hint_dom⟩ =
        S_C.realOperator h₀ (x : Z) - (x : Z) := by
      have hdomR : (∫ u in Set.Ioc 0 h₀, S_C.realOperator u (x : Z)) ∈ S_C.generator.domain := by
        rw [S_C.generator_domain, ← S_C.mem_complexDomain_iff hSC,
          ← S_C.complexGenerator_domain hSC]
        exact hint_dom
      calc A_C ⟨∫ u in Set.Ioc 0 h₀, S_C.realOperator u (x : Z), hint_dom⟩
          = S_C.generator ⟨∫ u in Set.Ioc 0 h₀, S_C.realOperator u (x : Z), hdomR⟩ :=
            S_C.complexGenerator_apply hSC _
        _ = S_C.realOperator h₀ (x : Z) - (x : Z) := S_C.generator_integral_orbit (x : Z) h₀
    rw [hmk1, A_C.map_smul, hAC_int]
    exact M.smul_mem ((h₀⁻¹ : ℝ) : ℂ) (M.sub_mem (hM_inv_real h₀ (x : Z) x.2) x.2)
  let A_M : M →ₗ[ℂ] M :=
    { toFun := fun y ↦ ⟨A_C ⟨(y : Z), (hM_sub y).1⟩, (hM_sub y).2⟩
      map_add' := fun y₁ y₂ ↦ by
        apply Subtype.ext
        have hsum : (⟨((y₁ + y₂ : M) : Z), (hM_sub (y₁ + y₂)).1⟩ : A_C.domain) =
            ⟨(y₁ : Z), (hM_sub y₁).1⟩ + ⟨(y₂ : Z), (hM_sub y₂).1⟩ := Subtype.ext rfl
        change A_C ⟨((y₁ + y₂ : M) : Z), (hM_sub (y₁ + y₂)).1⟩ =
          A_C ⟨(y₁ : Z), (hM_sub y₁).1⟩ + A_C ⟨(y₂ : Z), (hM_sub y₂).1⟩
        rw [hsum, A_C.map_add]
      map_smul' := fun c y ↦ by
        apply Subtype.ext
        have hsm : (⟨((c • y : M) : Z), (hM_sub (c • y)).1⟩ : A_C.domain) =
            c • ⟨(y : Z), (hM_sub y).1⟩ := Subtype.ext rfl
        change A_C ⟨((c • y : M) : Z), (hM_sub (c • y)).1⟩ = c • A_C ⟨(y : Z), (hM_sub y).1⟩
        rw [hsm, A_C.map_smul] }
  obtain ⟨lam, hlam_eig⟩ := Module.End.exists_eigenvalue A_M
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_eig
  rw [Module.End.mem_eigenspace_iff] at hw_mem
  have hwZ_ne : (w : Z) ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  have hwZ_eig : A_C ⟨(w : Z), (hM_sub w).1⟩ = lam • (w : Z) := congrArg Subtype.val hw_mem
  have hT₁_w : T₁ (w : Z) = Complex.exp (lam * (t₁ : ℂ)) • (w : Z) := by
    have heq := realOperator_apply_eq_cexp_smul_of_complexGenerator_eq S_C hSC
      (v := ⟨(w : Z), (hM_sub w).1⟩) hwZ_eig ht₁.le
    dsimp only [S_C] at heq
    rw [S.complexify_realOperator t₁, ContinuousLinearMap.coe_restrictScalars'] at heq
    exact heq
  have hexp_eq : Complex.exp (lam * (t₁ : ℂ)) = μ := by
    by_contra hne
    obtain ⟨n, -, hn⟩ := Module.End.mem_genEigenspace.mp w.2
    rw [LinearMap.mem_ker] at hn
    have hpow := sub_smul_pow_apply_eq_of_eq_smul T₁.toLinearMap hT₁_w (μ := μ) n
    rw [hn] at hpow
    have hpow_ne : (Complex.exp (lam * (t₁ : ℂ)) - μ) ^ n ≠ 0 :=
      pow_ne_zero n (sub_ne_zero.mpr hne)
    exact hwZ_ne ((smul_eq_zero.mp hpow.symm).resolve_left hpow_ne)
  have hre_eq : lam.re = S.growthBound.toReal := by
    have hnorm := congrArg norm hexp_eq
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      hμ_norm, hr_eq, Real.exp_eq_exp] at hnorm
    exact mul_right_cancel₀ ht₁.ne' hnorm
  have hlam_spec : lam ∈ LinearPMap.spectrum A_C := by
    rw [LinearPMap.mem_spectrum_iff]
    intro hres
    exact hwZ_ne (congrArg Subtype.val
      (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨(w : Z), (hM_sub w).1⟩ hwZ_eig))
  have hgb_le : S.growthBound ≤ complexSpectralBound A_C := by
    have h1 := le_complexSpectralBound_of_mem_spectrum hlam_spec
    rwa [hre_eq, EReal.coe_toReal S.growthBound_lt_top.ne hne_bot] at h1
  dsimp only [A_C, S_C] at hgb_le
  rwa [complexGenerator_complexify_eq S] at hgb_le

end CompactSpectralLifting

section PositivePerronFrobenius

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [PosSMulMono ℝ X]

/-- If `S` is a positive `C₀`-semigroup on an ordered Banach space with closed total positive cone
and `S.realOperator t₁` is compact for some `t₁ > 0`, then whenever `S.growthBound ≠ ⊥`,
`S.growthBound.toReal` is a real eigenvalue of `S.generator` with a nonzero positive eigenvector. -/
theorem exists_nonneg_eigenvector_generator_of_isPositive_of_isCompactOperator
    {S : StronglyContinuousSemigroup X} (hpos : S.IsPositive)
    (htot : IsTotalCone {x : X | 0 ≤ x}) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hcomp : IsCompactOperator (S.realOperator t₁ : X → X)) (hbot : S.growthBound ≠ ⊥) :
    ∃ v : S.generator.domain, 0 ≤ (v : X) ∧ (v : X) ≠ 0 ∧
      S.generator v = S.growthBound.toReal • (v : X) := by
  set ω₀ : ℝ := S.growthBound.toReal
  have hω₀ : (ω₀ : EReal) = S.growthBound := EReal.coe_toReal S.growthBound_lt_top.ne hbot
  set U := S.expShift ω₀
  have hU_gb : U.growthBound = 0 := by
    dsimp only [U]
    rw [S.growthBound_expShift, ← hω₀, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hrU : gelfandRadius (U.realOperator t₁) = 1 :=
    (growthBound_eq_zero_iff_gelfandRadius_eq_one U ht₁).mp hU_gb
  have hU_eq : U.realOperator t₁ = Real.exp (-(ω₀ * t₁)) • S.realOperator t₁ := by
    ext x
    simp only [U, smul_apply, S.expShift_realOperator_apply_of_nonneg ω₀ t₁ ht₁.le]
  have hU_comp : IsCompactOperator (U.realOperator t₁ : X → X) := by
    rw [hU_eq]
    exact hcomp.smul _
  have hU_pos : MapsTo (U.realOperator t₁) {x : X | 0 ≤ x} {x : X | 0 ≤ x} := by
    intro x hx
    change 0 ≤ U.realOperator t₁ x
    dsimp only [U]
    rw [S.expShift_realOperator_apply_of_nonneg ω₀ t₁ ht₁.le]
    exact smul_nonneg (Real.exp_pos _).le (hpos.realOperator_nonneg t₁ hx)
  obtain ⟨w, hw_nn, hw_ne, hUw⟩ := ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius
    htot hU_comp hU_pos (by rw [hrU]; exact zero_lt_one)
  rw [hrU, one_smul] at hUw
  let v : X := ∫ s in Set.Ioc 0 t₁, U.realOperator s w
  have hvU : v ∈ U.generator.domain := by
    rw [U.generator_domain]
    exact U.integral_orbit_mem_domain w t₁
  have hv_dom : v ∈ S.generator.domain := by
    have hv' : v ∈ (S.expShift ω₀).generator.domain := hvU
    rwa [S.generator_expShift, LinearPMap.subScalar_domain] at hv'
  have hv_eig : S.generator ⟨v, hv_dom⟩ = ω₀ • v := by
    have h1 : U.generator ⟨v, hvU⟩ = 0 := by
      have h0 := U.generator_integral_orbit w t₁
      change U.generator ⟨v, hvU⟩ = U.realOperator t₁ w - w at h0
      rw [h0, hUw, sub_self]
    have hv_sub : v ∈ (LinearPMap.subScalar S.generator ω₀).domain := by
      rwa [LinearPMap.subScalar_domain]
    have hmem_g : (v, (U.generator ⟨v, hvU⟩ : X)) ∈
        (LinearPMap.subScalar S.generator ω₀).graph := by
      have hgr : U.generator.graph = (LinearPMap.subScalar S.generator ω₀).graph :=
        congrArg LinearPMap.graph (S.generator_expShift ω₀)
      rw [← hgr]
      exact U.generator.mem_graph ⟨v, hvU⟩
    have h2 : LinearPMap.subScalar S.generator ω₀ ⟨v, hv_sub⟩ = 0 := by
      obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem_g
      have hy_eq : y = ⟨v, hv_sub⟩ := Subtype.ext hy1
      dsimp only at hy2
      rw [← hy_eq, hy2, h1]
    rw [LinearPMap.subScalar_apply, sub_eq_zero] at h2
    exact h2
  have hv_nn : 0 ≤ v := by
    by_contra hnot
    obtain ⟨ℓ, hℓ_pos, hℓ_neg⟩ := htot.isProperConvexCone.exists_dualCone_apply_neg hnot
    have hint : IntegrableOn (fun s ↦ U.realOperator s w) (Set.Ioc 0 t₁) volume :=
      ((U.continuous_realOperator_apply w).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hℓ_v : 0 ≤ ℓ v := by
      dsimp only [v]
      rw [← ℓ.integral_comp_comm hint]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hℓ_pos _ ?_
      change 0 ≤ U.realOperator s w
      dsimp only [U]
      rw [S.expShift_realOperator_apply_of_nonneg ω₀ s hs.1.le]
      exact smul_nonneg (Real.exp_pos _).le (hpos.realOperator_nonneg s hw_nn)
    exact hℓ_neg.not_ge hℓ_v
  have hv_ne : v ≠ 0 := by
    obtain ⟨ℓ, hℓ_pos, hℓ_w⟩ := htot.isProperConvexCone.exists_dualCone_apply_pos hw_nn hw_ne
    let g : ℝ → ℝ := fun s ↦ ℓ (U.realOperator s w)
    have hg_cont : Continuous g := ℓ.continuous.comp (U.continuous_realOperator_apply w)
    have hg0 : ℓ w / 2 < g 0 := by
      dsimp only [g]
      rw [U.realOperator_zero_apply]
      linarith
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0))
      (ℓ w / 2) (by linarith)
    set δ : ℝ := min t₁ (δ' / 2)
    have hδ_pos : 0 < δ := lt_min ht₁ (half_pos hδ')
    have hδ_le : δ ≤ t₁ := min_le_left _ _
    have hg_int : IntegrableOn g (Set.Ioc 0 t₁) volume :=
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    let hfun : ℝ → ℝ := (Set.Ioc 0 δ).indicator (fun _ ↦ ℓ w / 2)
    have hh_int : IntegrableOn hfun (Set.Ioc 0 t₁) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ ↦ ℓ w / 2) (Set.Ioc 0 t₁) volume).indicator measurableSet_Ioc
    have hmono : ∀ s ∈ Set.Ioc 0 t₁, hfun s ≤ g s := fun s hs ↦ by
      by_cases hsδ : s ∈ Set.Ioc 0 δ
      · simp only [hfun, Set.indicator_of_mem hsδ]
        have hsδ1 : 0 < s := (Set.mem_Ioc.mp hsδ).1
        have hsδ2 : s ≤ δ := (Set.mem_Ioc.mp hsδ).2
        have hdist : dist s 0 < δ' := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hsδ1]
          exact lt_of_le_of_lt hsδ2 ((min_le_right _ _).trans_lt (half_lt_self hδ'))
        have hsub : dist (g s) (g 0) < ℓ w / 2 := hball hdist
        rw [Real.dist_eq, abs_lt] at hsub
        dsimp only [g] at hsub
        rw [U.realOperator_zero_apply] at hsub
        linarith
      · simp only [hfun, Set.indicator_of_notMem hsδ]
        refine hℓ_pos _ ?_
        change 0 ≤ U.realOperator s w
        dsimp only [U]
        rw [S.expShift_realOperator_apply_of_nonneg ω₀ s hs.1.le]
        exact smul_nonneg (Real.exp_pos _).le (hpos.realOperator_nonneg s hw_nn)
    have hint_w : IntegrableOn (fun s ↦ U.realOperator s w) (Set.Ioc 0 t₁) volume :=
      ((U.continuous_realOperator_apply w).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hlow : 0 < δ * (ℓ w / 2) := mul_pos hδ_pos (half_pos hℓ_w)
    have hint_low : δ * (ℓ w / 2) ≤ ℓ v := by
      have hm := setIntegral_mono_on hh_int hg_int measurableSet_Ioc hmono
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hδ_le),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ_pos.le, sub_zero] at hm
      dsimp only [v]
      rwa [← ℓ.integral_comp_comm hint_w]
    intro hv0
    rw [hv0, map_zero] at hint_low
    linarith
  exact ⟨⟨v, hv_dom⟩, hv_nn, hv_ne, hv_eig⟩

/-- For a positive `C₀`-semigroup on an ordered Banach space with closed total positive cone that is
compact at some `t₁ > 0`, `spectralBound S.generator = S.growthBound` unconditionally. -/
theorem spectralBound_generator_eq_growthBound_of_isPositive_of_isCompactOperator
    {S : StronglyContinuousSemigroup X} (hpos : S.IsPositive)
    (htot : IsTotalCone {x : X | 0 ≤ x}) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hcomp : IsCompactOperator (S.realOperator t₁ : X → X)) :
    spectralBound S.generator = S.growthBound := by
  have hle : spectralBound S.generator ≤ S.growthBound := S.spectralBound_generator_le_growthBound
  rcases eq_or_ne S.growthBound ⊥ with hbot | hne_bot
  · exact le_antisymm hle (hbot ▸ bot_le)
  refine le_antisymm hle ?_
  obtain ⟨v, _, hv_ne, hv_eig⟩ :=
    exists_nonneg_eigenvector_generator_of_isPositive_of_isCompactOperator
      hpos htot ht₁ hcomp hne_bot
  have hspec : S.growthBound.toReal ∈ LinearPMap.spectrum S.generator := by
    rw [LinearPMap.mem_spectrum_iff]
    intro hres
    exact hv_ne (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres v hv_eig))
  have h1 := le_spectralBound_of_mem_spectrum hspec
  rwa [EReal.coe_toReal S.growthBound_lt_top.ne hne_bot] at h1

end PositivePerronFrobenius

end Papers.arxiv_2302_12613

end
