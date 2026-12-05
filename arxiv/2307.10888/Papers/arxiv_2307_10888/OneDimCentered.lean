module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v1), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10888.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# 1D Centered and Approximated Quadratic Tests (`arXiv:2307.10888v1`, Sections 2.2 & 2.4)

Formalization under standard Lean axioms of:
* Section 2.2 (`prop:centeredstat_driftknown`): exact law of centered increments `dot_ξ_i` and
  statistic `dot_S ~ (σ²/n) χ²_n`, exact Type I error `α`, and necessary and sufficient Type II
  separability condition.
* Section 2.4 (`prop:process_dependent_drift`): algebraic quadratic approximation inequalities,
  exact chi-squared law of the theoretical statistic `statIdeal1D`, and non-asymptotic Type I
  bound `≤ α` and sufficient Type II bound `≤ β` for `statApprox1D` under `(A1)`
  (`ApproxDriftErrorBound`).

## Main declarations

* `Papers.«arxiv-2307.10888».hasLaw_centeredIncr1D`, `iIndepFun_centeredIncr1D`,
  `hasLaw_statCentered1D`, `prop_centeredstat_driftknown_typeI`,
  `prop_centeredstat_driftknown_typeII`, `prop_centeredstat_driftknown_typeII_le`.
* `Papers.«arxiv-2307.10888».idealCenteredIncr1D`, `statIdeal1D`, `hasLaw_idealCenteredIncr1D`,
  `iIndepFun_idealCenteredIncr1D`, `hasLaw_statIdeal1D`, `statApprox1D_ae_bounds`,
  `prop_process_dependent_drift_typeI`, `prop_process_dependent_drift_typeII`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`):
  `prop:centeredstat_driftknown` (L329–L360) and `prop:process_dependent_drift` (L481–L545).

## Formalization notes

Argument ordering in `eq:xiapproxbX` at L492 and integration limits in the proof display at
L525 are normalized to match `(A1)` at L484 and Euler–Maruyama at L488).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators

namespace Papers.arxiv_2307_10888

/-! ### Auxiliary grid and chi-squared quantile helpers -/

section Helpers

private lemma uniformGrid_succ_real_centered {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    uniformGrid (NNReal.mk Δ hΔ) n i.succ = (((i + 1 : ℕ) : ℝ) * Δ).toNNReal := by
  apply NNReal.coe_injective
  rw [uniformGrid_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk, Fin.val_succ,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hΔ)]

private lemma uniformGrid_castSucc_real_centered {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    uniformGrid (NNReal.mk Δ hΔ) n i.castSucc = ((i : ℝ) * Δ).toNNReal := by
  apply NNReal.coe_injective
  rw [uniformGrid_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk, Fin.val_castSucc,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hΔ)]

private lemma uniformGrid_succ_sub_castSucc_centered {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    ((uniformGrid (NNReal.mk Δ hΔ) n i.succ : ℝ) -
      (uniformGrid (NNReal.mk Δ hΔ) n i.castSucc : ℝ)) = Δ := by
  rw [uniformGrid_apply, uniformGrid_apply, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_mk, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

private lemma strictMonoOn_cdf_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (cdf (TauCeti.Probability.chiSquaredMeasure k)) (Ici 0) := by
  rw [← TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality k]
  exact TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure hk.le (Or.inl hk.ne')

private lemma quantile_chiSquaredMeasure_pos {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo 0 1) :
    0 < (TauCeti.Probability.chiSquaredMeasure k).quantile u := by
  rw [← TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality k]
  exact TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos hk.le hu
    (by simp [hk.ne', hu.1])

private lemma cdf_quantile_chiSquaredMeasure {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : u ∈ Ioo 0 1) :
    cdf (TauCeti.Probability.chiSquaredMeasure n)
      ((TauCeti.Probability.chiSquaredMeasure n).quantile u) = u := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hnoatom : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr hn)
  exact Measure.cdf_quantile_of_noAtoms _ hu.1 hu.2

private lemma measureReal_scaled_chiSquared_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {n : ℕ} {σ₀ α : ℝ}
    (hlaw : HasLaw S ((TauCeti.Probability.chiSquaredMeasure n).map ((σ₀ ^ 2 / (n : ℝ)) * ·)) P)
    (hσ₀ : σ₀ ≠ 0) (hn : 1 ≤ n) (hα : α ∈ Ioo 0 1) :
    P.real {ω | thresholdCentered1D n σ₀ α ≤ S ω} = α := by
  have hc_pos : 0 < σ₀ ^ 2 / (n : ℝ) := div_pos (sq_pos_iff.mpr hσ₀) (Nat.cast_pos.mpr hn)
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hnoatom : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr hn)
  have hpre : ((σ₀ ^ 2 / (n : ℝ)) * ·) ⁻¹' Ici (thresholdCentered1D n σ₀ α) =
      Ici ((TauCeti.Probability.chiSquaredMeasure n).quantile (1 - α)) := by
    ext x
    rw [mem_preimage, mem_Ici, mem_Ici, thresholdCentered1D_def]
    exact mul_le_mul_iff_right₀ hc_pos
  have h1α : 1 - α ∈ Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [hlaw.measureReal_eq measurableSet_Ici]
  change ((TauCeti.Probability.chiSquaredMeasure n).map ((σ₀ ^ 2 / (n : ℝ)) * ·)).real
      (Ici (thresholdCentered1D n σ₀ α)) = α
  rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Ici, hpre,
    ← measureReal_def, measureReal_congr Ioi_ae_eq_Ici.symm,
    Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_quantile_chiSquaredMeasure hn h1α]
  ring

private lemma measureReal_scaled_chiSquared_le_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} {n : ℕ} {σ β : ℝ}
    (hlaw : HasLaw S ((TauCeti.Probability.chiSquaredMeasure n).map ((σ ^ 2 / (n : ℝ)) * ·)) P)
    (hσ : σ ≠ 0) (hn : 1 ≤ n) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | S ω ≤ (σ ^ 2 / (n : ℝ)) * (TauCeti.Probability.chiSquaredMeasure n).quantile β} =
      β := by
  have hc_pos : 0 < σ ^ 2 / (n : ℝ) := div_pos (sq_pos_iff.mpr hσ) (Nat.cast_pos.mpr hn)
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hpre : ((σ ^ 2 / (n : ℝ)) * ·) ⁻¹'
      Iic ((σ ^ 2 / (n : ℝ)) * (TauCeti.Probability.chiSquaredMeasure n).quantile β) =
      Iic ((TauCeti.Probability.chiSquaredMeasure n).quantile β) := by
    ext x
    rw [mem_preimage, mem_Iic, mem_Iic]
    exact mul_le_mul_iff_right₀ hc_pos
  rw [hlaw.measureReal_eq measurableSet_Iic]
  change ((TauCeti.Probability.chiSquaredMeasure n).map ((σ ^ 2 / (n : ℝ)) * ·)).real
      (Iic ((σ ^ 2 / (n : ℝ)) * (TauCeti.Probability.chiSquaredMeasure n).quantile β)) = β
  rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Iic, hpre,
    ← measureReal_def, ← cdf_eq_real, cdf_quantile_chiSquaredMeasure hn hβ]

private lemma centeredIncr1D_eq_affine_brownian {Ω : Type*} {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ}
    {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ} (hX : IsTimeDriftSDE1D X x₀ b σ W)
    {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) (ω : Ω) :
    centeredIncr1D X b Δ i ω =
      (σ / √Δ) * (W ((((i + 1 : ℕ) : ℝ) * Δ).toNNReal) ω -
        W (((i : ℝ) * Δ).toNNReal) ω) := by
  have hs : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
  have hst : (i : ℝ) * Δ ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
    push_cast
    nlinarith
  rw [centeredIncr1D_apply, hX.increment_eq hs hst ω]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private lemma centeredIncr1D_eq_normalizedBrownian {Ω : Type*} {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ}
    {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ} (hX : IsTimeDriftSDE1D X x₀ b σ W)
    {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (i : Fin n) (ω : Ω) :
    centeredIncr1D X b Δ i ω =
      σ * TauCeti.normalizedBrownianIncrements W (uniformGrid (NNReal.mk Δ hΔ.le) n) ω i := by
  rw [centeredIncr1D_eq_affine_brownian hX hΔ i ω,
    TauCeti.normalizedBrownianIncrements_apply,
    uniformGrid_succ_sub_castSucc_centered hΔ.le n i, uniformGrid_succ_real_centered hΔ.le n i,
    uniformGrid_castSucc_real_centered hΔ.le n i]
  ring

end Helpers

/-! ### Section 2.2: Centered statistic with known drift (`prop:centeredstat_driftknown`) -/

section KnownDrift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- Each centered increment `dot_ξ_i` has centered Gaussian law `N(0, σ²)` under `P`. -/
theorem hasLaw_centeredIncr1D (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) :
    HasLaw (centeredIncr1D X b Δ i)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
  let t : Fin (i + 1 + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) (i + 1)
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) (i + 1)
  have hnorm := hW.hasLaw_normalizedBrownianIncrements ht
  let idx : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have heval : HasLaw (fun ω ↦ TauCeti.normalizedBrownianIncrements W t ω idx)
      (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin (i + 1) ↦ gaussianReal 0 1) idx).hasLaw.comp hnorm
  have hfn : centeredIncr1D X b Δ i =
      fun ω ↦ σ * TauCeti.normalizedBrownianIncrements W t ω idx := by
    ext ω
    simpa [t, idx] using centeredIncr1D_eq_normalizedBrownian hX hΔ (i + 1) idx ω
  rw [hfn]
  have hmul := gaussianReal_const_mul heval σ
  rwa [mul_zero, mul_one] at hmul

/-- The centered increments `dot_ξ_1, …, dot_ξ_n` are mutually independent under `P`. -/
theorem iIndepFun_centeredIncr1D (hX : IsTimeDriftSDE1D X x₀ b σ W)
    (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    iIndepFun (fun (i : Fin n) ω ↦ centeredIncr1D X b Δ i ω) P := by
  let t : Fin (n + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) n
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) n
  have hind := hW.hasIndepIncrements n t ht.monotone
  have hmeas_inc : ∀ i : Fin n, AEMeasurable (fun ω ↦ W (t i.succ) ω - W (t i.castSucc) ω) P :=
    fun i ↦ (hW.aemeasurable _).sub (hW.aemeasurable _)
  let g : Fin n → ℝ → ℝ := fun _ x ↦ (σ / √Δ) * x
  have hg : ∀ i : Fin n,
      AEMeasurable (g i) (P.map fun ω ↦ W (t i.succ) ω - W (t i.castSucc) ω) :=
    fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  have hcomp := hind.comp₀ g hmeas_inc hg
  refine hcomp.congr fun i ↦ .of_forall fun ω ↦ ?_
  simp only [Function.comp_apply, g, t, uniformGrid_succ_real_centered hΔ.le n i,
    uniformGrid_castSucc_real_centered hΔ.le n i]
  exact (centeredIncr1D_eq_affine_brownian hX hΔ i ω).symm

/-- The centered quadratic statistic `dot_S = (1/n) ∑_{i=1}^n dot_ξ_i²` follows the scaled
central chi-squared law `(σ²/n) χ²_n` under `P`. -/
theorem hasLaw_statCentered1D (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    {Δ : ℝ} (hΔ : 0 < Δ) (hσ : σ ≠ 0) (n : ℕ) :
    HasLaw (statCentered1D X b n Δ)
      ((TauCeti.Probability.chiSquaredMeasure n).map ((σ ^ 2 / (n : ℝ)) * ·)) P := by
  have hind := iIndepFun_centeredIncr1D hX hW hΔ n
  let Y : Fin n → Ω → ℝ := fun i ω ↦ centeredIncr1D X b Δ i ω / σ
  have hY_ind : iIndepFun Y P := by
    have hmeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ centeredIncr1D X b Δ i ω) P :=
      fun i ↦ (hasLaw_centeredIncr1D hX hW hΔ i).aemeasurable
    exact hind.comp₀ (fun _ x ↦ x / σ) hmeas fun _ ↦ (measurable_id.div_const σ).aemeasurable
  have hY_law : ∀ i : Fin n, HasLaw (Y i) (gaussianReal 0 1) P := fun i ↦ by
    have hdiv := gaussianReal_div_const (hasLaw_centeredIncr1D hX hW hΔ i) σ
    have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) / NNReal.mk (σ ^ 2) (sq_nonneg σ) = (1 : ℝ≥0) :=
      div_self (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ))
    simpa only [Y, zero_div, hv] using hdiv
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hY_ind hY_law
  rw [Fintype.card_fin] at hsum
  have hfn : statCentered1D X b n Δ =
      ((σ ^ 2 / (n : ℝ)) * ·) ∘ (fun ω ↦ ∑ i : Fin n, Y i ω ^ 2) := by
    ext ω
    simp only [statCentered1D_apply, Function.comp_apply, Y, div_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ]
  rw [hfn]
  have hscale : HasLaw ((σ ^ 2 / (n : ℝ)) * ·)
      ((TauCeti.Probability.chiSquaredMeasure n).map ((σ ^ 2 / (n : ℝ)) * ·))
      (TauCeti.Probability.chiSquaredMeasure n) :=
    ⟨(measurable_const_mul _).aemeasurable, rfl⟩
  exact hscale.comp hsum

/-- **`prop:centeredstat_driftknown` (Type I error)**: the centered test `dot_Υ` has exact
Type I error `α` under `H₀ : σ² = σ₀²` (`n ≥ 1`, `σ₀ ≠ 0`, `α ∈ (0, 1)`). -/
theorem prop_centeredstat_driftknown_typeI {σ₀ α Δ : ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ b σ₀ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hn : 1 ≤ n) (hα : α ∈ Ioo 0 1) :
    P.real {ω | testCentered1DReject b n Δ σ₀ α X ω} = α := by
  have hset : {ω | testCentered1DReject b n Δ σ₀ α X ω} =
      {ω | thresholdCentered1D n σ₀ α ≤ statCentered1D X b n Δ ω} := by
    ext ω
    simp [testCentered1DReject_iff]
  rw [hset]
  exact measureReal_scaled_chiSquared_ge (hasLaw_statCentered1D hX hW hΔ hσ₀ n) hσ₀ hn hα

/-- **`prop:centeredstat_driftknown` (Type II error)**: under `σ₀ ≠ 0`, `σ ≠ 0`, `n ≥ 1`,
`α, β ∈ (0, 1)`, the Type II error `P_{σ²}(dot_Υ accepts H₀)` is at most `β` if and only if
`σ² ≥ (q_{χ²_n, 1-α} / q_{χ²_n, β}) * σ₀²`. -/
theorem prop_centeredstat_driftknown_typeII {σ₀ σ α β Δ : ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (hn : 1 ≤ n)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | ¬ testCentered1DReject b n Δ σ₀ α X ω} ≤ β ↔
      σ ^ 2 ≥ ((TauCeti.Probability.chiSquaredMeasure n).quantile (1 - α) /
        (TauCeti.Probability.chiSquaredMeasure n).quantile β) * σ₀ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < σ ^ 2 := sq_pos_iff.mpr hσ
  have hc_pos : 0 < σ ^ 2 / (n : ℝ) := div_pos hσ_pos hn_pos
  let ν := TauCeti.Probability.chiSquaredMeasure n
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn_pos
  have hstrict : StrictMonoOn (cdf ν) (Ici 0) := strictMonoOn_cdf_chiSquaredMeasure hn_pos
  have hq1α_pos : 0 < ν.quantile (1 - α) :=
    quantile_chiSquaredMeasure_pos hn_pos ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hx_pos : 0 < (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) :=
    mul_pos (div_pos (sq_pos_iff.mpr hσ₀) hσ_pos) hq1α_pos
  have hqβ_pos : 0 < ν.quantile β := quantile_chiSquaredMeasure_pos hn_pos hβ
  have hcdf_qβ : cdf ν (ν.quantile β) = β := Measure.cdf_quantile_of_noAtoms ν hβ.1 hβ.2
  have hlaw := hasLaw_statCentered1D hX hW hΔ hσ n
  have hpre : ((σ ^ 2 / (n : ℝ)) * ·) ⁻¹' Iio (thresholdCentered1D n σ₀ α) =
      Iio ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) := by
    ext x
    rw [mem_preimage, mem_Iio, mem_Iio, thresholdCentered1D_def, ← lt_div_iff₀' hc_pos]
    have hdiv : (σ₀ ^ 2 / (n : ℝ)) * ν.quantile (1 - α) / (σ ^ 2 / (n : ℝ)) =
        (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) := by
      field_simp [hσ, hn_pos.ne']
    rw [hdiv]
  have hnot_eq : {ω | ¬ testCentered1DReject b n Δ σ₀ α X ω} =
      {ω | statCentered1D X b n Δ ω < thresholdCentered1D n σ₀ α} := by
    ext ω
    simp [testCentered1DReject_iff]
  have hmeas_eq :
      P.real {ω | statCentered1D X b n Δ ω < thresholdCentered1D n σ₀ α} =
        cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) := by
    rw [hlaw.measureReal_eq measurableSet_Iio]
    change (ν.map ((σ ^ 2 / (n : ℝ)) * ·)).real (Iio (thresholdCentered1D n σ₀ α)) = _
    rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Iio, hpre,
      ← measureReal_def, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  have hlhs : P.real {ω | ¬ testCentered1DReject b n Δ σ₀ α X ω} ≤ β ↔
      (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) ≤ ν.quantile β :=
    calc P.real {ω | ¬ testCentered1DReject b n Δ σ₀ α X ω} ≤ β
      _ ↔ cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) ≤ β := by rw [hnot_eq, hmeas_eq]
      _ ↔ cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) ≤ cdf ν (ν.quantile β) := by rw [hcdf_qβ]
      _ ↔ (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) ≤ ν.quantile β :=
          hstrict.le_iff_le hx_pos.le hqβ_pos.le
  rw [hlhs]
  constructor
  · intro hle
    change (ν.quantile (1 - α) / ν.quantile β) * σ₀ ^ 2 ≤ σ ^ 2
    rw [div_mul_eq_mul_div, div_le_iff₀ hqβ_pos]
    have hmul := mul_le_mul_of_nonneg_right hle hσ_pos.le
    have hsimp : (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) * σ ^ 2 =
        ν.quantile (1 - α) * σ₀ ^ 2 := by
      field_simp [hσ]
    linarith [hsimp]
  · intro hge
    change (ν.quantile (1 - α) / ν.quantile β) * σ₀ ^ 2 ≤ σ ^ 2 at hge
    rw [div_mul_eq_mul_div, div_le_iff₀ hqβ_pos] at hge
    rw [show (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) =
        (ν.quantile (1 - α) * σ₀ ^ 2) / σ ^ 2 by ring, div_le_iff₀ hσ_pos]
    linarith

/-- **`prop:centeredstat_driftknown` (Type II error, `≤` form)**: since `dot_S` is atomless for
`n ≥ 1`, `σ ≠ 0`, `P_{σ²}(dot_S ≤ dot_z_{1-α}) ≤ β` obeys the same equivalence. -/
theorem prop_centeredstat_driftknown_typeII_le {σ₀ σ α β Δ : ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (hn : 1 ≤ n)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | statCentered1D X b n Δ ω ≤ thresholdCentered1D n σ₀ α} ≤ β ↔
      σ ^ 2 ≥ ((TauCeti.Probability.chiSquaredMeasure n).quantile (1 - α) /
        (TauCeti.Probability.chiSquaredMeasure n).quantile β) * σ₀ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlaw := hasLaw_statCentered1D hX hW hΔ hσ n
  let ν := TauCeti.Probability.chiSquaredMeasure n
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn_pos
  have hc_pos : 0 < σ ^ 2 / (n : ℝ) := div_pos (sq_pos_iff.mpr hσ) hn_pos
  have hsing : P {ω | statCentered1D X b n Δ ω = thresholdCentered1D n σ₀ α} = 0 := by
    change P ((statCentered1D X b n Δ) ⁻¹' {thresholdCentered1D n σ₀ α}) = 0
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
      hlaw.map_eq, Measure.map_apply (measurable_const_mul _) (measurableSet_singleton _)]
    have hpre : ((σ ^ 2 / (n : ℝ)) * ·) ⁻¹' {thresholdCentered1D n σ₀ α} =
        {thresholdCentered1D n σ₀ α / (σ ^ 2 / (n : ℝ))} := by
      ext x
      simp [eq_div_iff hc_pos.ne', mul_comm]
    rw [hpre]
    exact measure_singleton _
  have hset_ae :
      ({ω | statCentered1D X b n Δ ω ≤ thresholdCentered1D n σ₀ α} : Set Ω) =ᵐ[P]
        {ω | ¬ testCentered1DReject b n Δ σ₀ α X ω} := by
    have hne : ∀ᵐ ω ∂P, statCentered1D X b n Δ ω ≠ thresholdCentered1D n σ₀ α :=
      ae_iff.mpr (by simpa only [not_not] using hsing)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hne] with ω hω
    rw [testCentered1DReject_iff, not_le]
    exact ⟨fun h ↦ lt_of_le_of_ne h hω, fun h ↦ h.le⟩
  rw [measureReal_congr hset_ae]
  exact prop_centeredstat_driftknown_typeII hX hW hΔ hσ₀ hσ hn hα hβ

end KnownDrift

/-! ### Section 2.4: Process-dependent drift approximation (`prop:process_dependent_drift`) -/

section ProcessDependentDrift

/-- Theoretical continuous-observation centered increment for autonomous drift `b(X_s)`. -/
def idealCenteredIncr1D {Ω : Type*} (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (Δ : ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
    ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b (X s ω)) / √Δ

theorem idealCenteredIncr1D_def {Ω : Type*} (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (Δ : ℝ) (i : ℕ) :
    idealCenteredIncr1D X b Δ i = fun ω ↦
      (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
        ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b (X s ω)) / √Δ := by rfl

@[simp]
theorem idealCenteredIncr1D_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (Δ : ℝ) (i : ℕ)
    (ω : Ω) :
    idealCenteredIncr1D X b Δ i ω =
      (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
        ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b (X s ω)) / √Δ := by rfl

/-- Theoretical continuous-observation centered 1D statistic `dot_S`. -/
def statIdeal1D {Ω : Type*} (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2

theorem statIdeal1D_def {Ω : Type*} (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (n : ℕ) (Δ : ℝ) :
    statIdeal1D X b n Δ = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2 := by rfl

@[simp]
theorem statIdeal1D_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    statIdeal1D X b n Δ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2 := by rfl

/-- Quadratic lower bound `(1 - η) a² - ((1 - η) / η) e² ≤ (a + e)²` for `0 < η`. -/
theorem sub_mul_sq_le_add_sq {a e η : ℝ} (hη : 0 < η) :
    (1 - η) * a ^ 2 - ((1 - η) / η) * e ^ 2 ≤ (a + e) ^ 2 := by
  have hdiff : (a + e) ^ 2 - ((1 - η) * a ^ 2 - ((1 - η) / η) * e ^ 2) =
      (η * a + e) ^ 2 / η := by
    field_simp [hη.ne']
    ring
  have hpos : 0 ≤ (η * a + e) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  linarith

/-- Quadratic upper bound `(a + e)² ≤ (1 + η) a² + ((1 + η) / η) e²` for `0 < η`. -/
theorem add_sq_le_add_mul_sq {a e η : ℝ} (hη : 0 < η) :
    (a + e) ^ 2 ≤ (1 + η) * a ^ 2 + ((1 + η) / η) * e ^ 2 := by
  have hdiff : ((1 + η) * a ^ 2 + ((1 + η) / η) * e ^ 2) - (a + e) ^ 2 =
      (η * a - e) ^ 2 / η := by
    field_simp [hη.ne']
    ring
  have hpos : 0 ≤ (η * a - e) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  linarith

section IdealLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] in
private lemma idealCenteredIncr1D_eq_affine_brownian (hX : IsStateDriftSDE1D X x₀ b σ W)
    {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) (ω : Ω) :
    idealCenteredIncr1D X b Δ i ω =
      (σ / √Δ) * (W ((((i + 1 : ℕ) : ℝ) * Δ).toNNReal) ω -
        W (((i : ℝ) * Δ).toNNReal) ω) := by
  have hs : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
  have hst : (i : ℝ) * Δ ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
    push_cast
    nlinarith
  rw [idealCenteredIncr1D_apply, hX.increment_eq hs hst ω]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

omit [MeasurableSpace Ω] in
private lemma idealCenteredIncr1D_eq_normalizedBrownian (hX : IsStateDriftSDE1D X x₀ b σ W)
    {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (i : Fin n) (ω : Ω) :
    idealCenteredIncr1D X b Δ i ω =
      σ * TauCeti.normalizedBrownianIncrements W (uniformGrid (NNReal.mk Δ hΔ.le) n) ω i := by
  rw [idealCenteredIncr1D_eq_affine_brownian hX hΔ i ω,
    TauCeti.normalizedBrownianIncrements_apply,
    uniformGrid_succ_sub_castSucc_centered hΔ.le n i, uniformGrid_succ_real_centered hΔ.le n i,
    uniformGrid_castSucc_real_centered hΔ.le n i]
  ring

theorem hasLaw_idealCenteredIncr1D (hX : IsStateDriftSDE1D X x₀ b σ W)
    (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) :
    HasLaw (idealCenteredIncr1D X b Δ i)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
  let t : Fin (i + 1 + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) (i + 1)
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) (i + 1)
  have hnorm := hW.hasLaw_normalizedBrownianIncrements ht
  let idx : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have heval : HasLaw (fun ω ↦ TauCeti.normalizedBrownianIncrements W t ω idx)
      (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin (i + 1) ↦ gaussianReal 0 1) idx).hasLaw.comp hnorm
  have hfn : idealCenteredIncr1D X b Δ i =
      fun ω ↦ σ * TauCeti.normalizedBrownianIncrements W t ω idx := by
    ext ω
    simpa [t, idx] using idealCenteredIncr1D_eq_normalizedBrownian hX hΔ (i + 1) idx ω
  rw [hfn]
  have hmul := gaussianReal_const_mul heval σ
  rwa [mul_zero, mul_one] at hmul

theorem iIndepFun_idealCenteredIncr1D (hX : IsStateDriftSDE1D X x₀ b σ W)
    (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    iIndepFun (fun (i : Fin n) ω ↦ idealCenteredIncr1D X b Δ i ω) P := by
  let t : Fin (n + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) n
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) n
  have hind := hW.hasIndepIncrements n t ht.monotone
  have hmeas_inc : ∀ i : Fin n, AEMeasurable (fun ω ↦ W (t i.succ) ω - W (t i.castSucc) ω) P :=
    fun i ↦ (hW.aemeasurable _).sub (hW.aemeasurable _)
  let g : Fin n → ℝ → ℝ := fun _ x ↦ (σ / √Δ) * x
  have hg : ∀ i : Fin n,
      AEMeasurable (g i) (P.map fun ω ↦ W (t i.succ) ω - W (t i.castSucc) ω) :=
    fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  have hcomp := hind.comp₀ g hmeas_inc hg
  refine hcomp.congr fun i ↦ .of_forall fun ω ↦ ?_
  simp only [Function.comp_apply, g, t, uniformGrid_succ_real_centered hΔ.le n i,
    uniformGrid_castSucc_real_centered hΔ.le n i]
  exact (idealCenteredIncr1D_eq_affine_brownian hX hΔ i ω).symm

theorem hasLaw_statIdeal1D (hX : IsStateDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    {Δ : ℝ} (hΔ : 0 < Δ) (hσ : σ ≠ 0) (n : ℕ) :
    HasLaw (statIdeal1D X b n Δ)
      ((TauCeti.Probability.chiSquaredMeasure n).map ((σ ^ 2 / (n : ℝ)) * ·)) P := by
  have hind := iIndepFun_idealCenteredIncr1D hX hW hΔ n
  let Y : Fin n → Ω → ℝ := fun i ω ↦ idealCenteredIncr1D X b Δ i ω / σ
  have hY_ind : iIndepFun Y P := by
    have hmeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ idealCenteredIncr1D X b Δ i ω) P :=
      fun i ↦ (hasLaw_idealCenteredIncr1D hX hW hΔ i).aemeasurable
    exact hind.comp₀ (fun _ x ↦ x / σ) hmeas fun _ ↦ (measurable_id.div_const σ).aemeasurable
  have hY_law : ∀ i : Fin n, HasLaw (Y i) (gaussianReal 0 1) P := fun i ↦ by
    have hdiv := gaussianReal_div_const (hasLaw_idealCenteredIncr1D hX hW hΔ i) σ
    have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) / NNReal.mk (σ ^ 2) (sq_nonneg σ) = (1 : ℝ≥0) :=
      div_self (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ))
    simpa only [Y, zero_div, hv] using hdiv
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hY_ind hY_law
  rw [Fintype.card_fin] at hsum
  have hfn : statIdeal1D X b n Δ =
      ((σ ^ 2 / (n : ℝ)) * ·) ∘ (fun ω ↦ ∑ i : Fin n, Y i ω ^ 2) := by
    ext ω
    simp only [statIdeal1D_apply, Function.comp_apply, Y, div_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ]
  rw [hfn]
  have hscale : HasLaw ((σ ^ 2 / (n : ℝ)) * ·)
      ((TauCeti.Probability.chiSquaredMeasure n).map ((σ ^ 2 / (n : ℝ)) * ·))
      (TauCeti.Probability.chiSquaredMeasure n) :=
    ⟨(measurable_const_mul _).aemeasurable, rfl⟩
  exact hscale.comp hsum

end IdealLaw

section ApproxBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {x₀ : Ω → ℝ} {b : ℝ → ℝ} {A : ℝ → ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- Almost-sure two-sided comparison `(1 - η) dot_S - ((1 - η)/η) Δ K² ≤ dot_S_A` and
`dot_S_A ≤ (1 + η) dot_S + ((1 + η)/η) Δ K²` under `(A1)`. -/
theorem statApprox1D_ae_bounds {n : ℕ} {Δ η K : ℝ}
    (hA : ApproxDriftErrorBound P X b A n Δ K)
    (hΔ : 0 < Δ) (hn : 1 ≤ n) (hη : η ∈ Ioo 0 1) :
    ∀ᵐ ω ∂P,
      (1 - η) * statIdeal1D X b n Δ ω - ((1 - η) / η) * Δ * K ^ 2 ≤
          statApprox1D X A n Δ ω ∧
        statApprox1D X A n Δ ω ≤
          (1 + η) * statIdeal1D X b n Δ ω + ((1 + η) / η) * Δ * K ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1mη_nonneg : 0 ≤ (1 - η) / η := div_nonneg (sub_nonneg.mpr hη.2.le) hη.1.le
  have h1pη_nonneg : 0 ≤ (1 + η) / η := div_nonneg (by linarith [hη.1]) hη.1.le
  filter_upwards [approxDriftErrorBound_iff.mp hA] with ω hω
  have hincr : ∀ i : Fin n,
      (1 - η) * idealCenteredIncr1D X b Δ i ω ^ 2 - ((1 - η) / η) * (Δ * K ^ 2) ≤
          approxCenteredIncr1D X A Δ i ω ^ 2 ∧
        approxCenteredIncr1D X A Δ i ω ^ 2 ≤
          (1 + η) * idealCenteredIncr1D X b Δ i ω ^ 2 + ((1 + η) / η) * (Δ * K ^ 2) := by
    intro i
    let t : ℝ := (i : ℝ) * Δ
    have ht_mem : t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * Δ) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg i) hΔ.le, ?_⟩
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hΔ.le
    have hbd := hω t ht_mem
    have ht_add : t + Δ = (((i : ℕ) + 1 : ℕ) : ℝ) * Δ := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    let e : ℝ :=
      ((∫ s in t..(t + Δ), b (X s ω)) - A (X t ω) (X (t + Δ) ω)) / √Δ
    have hsplit : approxCenteredIncr1D X A Δ i ω = idealCenteredIncr1D X b Δ i ω + e := by
      simp only [approxCenteredIncr1D_apply, idealCenteredIncr1D_apply, e, t, ht_add]
      ring
    have he_sq : e ^ 2 ≤ Δ * K ^ 2 := by
      have hsqrt_pos : 0 < √Δ := Real.sqrt_pos.mpr hΔ
      have habs : |e| ≤ Δ * K / √Δ := by
        simpa only [e, abs_div, abs_of_pos hsqrt_pos] using
          div_le_div_of_nonneg_right hbd hsqrt_pos.le
      have hsq : |e| ^ 2 ≤ (Δ * K / √Δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg e) habs 2
      rw [sq_abs] at hsq
      have hrhs : (Δ * K / √Δ) ^ 2 = Δ * K ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hΔ.le]
        field_simp [hΔ.ne']
      rwa [hrhs] at hsq
    rw [hsplit]
    constructor
    · have h1 := sub_mul_sq_le_add_sq (a := idealCenteredIncr1D X b Δ i ω) (e := e) hη.1
      have h2 : ((1 - η) / η) * e ^ 2 ≤ ((1 - η) / η) * (Δ * K ^ 2) :=
        mul_le_mul_of_nonneg_left he_sq h1mη_nonneg
      linarith
    · have h1 := add_sq_le_add_mul_sq (a := idealCenteredIncr1D X b Δ i ω) (e := e) hη.1
      have h2 : ((1 + η) / η) * e ^ 2 ≤ ((1 + η) / η) * (Δ * K ^ 2) :=
        mul_le_mul_of_nonneg_left he_sq h1pη_nonneg
      linarith
  have hsum_lo :
      ∑ i : Fin n, ((1 - η) * idealCenteredIncr1D X b Δ i ω ^ 2 -
          ((1 - η) / η) * (Δ * K ^ 2)) ≤
        ∑ i : Fin n, approxCenteredIncr1D X A Δ i ω ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ (hincr i).1
  have hsum_hi :
      ∑ i : Fin n, approxCenteredIncr1D X A Δ i ω ^ 2 ≤
        ∑ i : Fin n, ((1 + η) * idealCenteredIncr1D X b Δ i ω ^ 2 +
          ((1 + η) / η) * (Δ * K ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ (hincr i).2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lo hsum_hi
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo (div_nonneg zero_le_one hn_pos.le)
  have hmul_hi := mul_le_mul_of_nonneg_left hsum_hi (div_nonneg zero_le_one hn_pos.le)
  simp only [statApprox1D_apply, statIdeal1D_apply]
  constructor
  · have heq : (1 / (n : ℝ)) * ((1 - η) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2 -
        (n : ℝ) * (((1 - η) / η) * (Δ * K ^ 2))) =
      (1 - η) * ((1 / (n : ℝ)) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2) -
        ((1 - η) / η) * Δ * K ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  · have heq : (1 / (n : ℝ)) * ((1 + η) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2 +
        (n : ℝ) * (((1 + η) / η) * (Δ * K ^ 2))) =
      (1 + η) * ((1 / (n : ℝ)) * ∑ i : Fin n, idealCenteredIncr1D X b Δ i ω ^ 2) +
        ((1 + η) / η) * Δ * K ^ 2 := by
      field_simp [hn_pos.ne']
    linarith

/-- **`prop:process_dependent_drift` (Type I error)**: under `(A1)` (`ApproxDriftErrorBound`),
the approximated test `dot_Υ_A` has Type I error at most `α` under `H₀ : σ² = σ₀²`. -/
theorem prop_process_dependent_drift_typeI {σ₀ α η Δ K : ℝ} {n : ℕ}
    (hX : IsStateDriftSDE1D X x₀ b σ₀ W) (hW : IsPreBrownianReal W P)
    (hA : ApproxDriftErrorBound P X b A n Δ K)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hn : 1 ≤ n) (hα : α ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    P.real {ω | testApprox1DReject A n Δ σ₀ α η K X ω} ≤ α := by
  have hprobP : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have h1pη : 0 < 1 + η := by linarith [hη.1]
  have hsub_ae :
      ({ω | testApprox1DReject A n Δ σ₀ α η K X ω} : Set Ω) ≤ᵐ[P]
        {ω | thresholdCentered1D n σ₀ α ≤ statIdeal1D X b n Δ ω} := by
    filter_upwards [statApprox1D_ae_bounds hA hΔ hn hη] with ω ⟨_, hhi⟩ hrej
    rw [testApprox1DReject_iff, thresholdApprox1D_def] at hrej
    have hmul : (1 + η) * thresholdCentered1D n σ₀ α ≤
        (1 + η) * statIdeal1D X b n Δ ω := by
      have hrhs : ((η + 1) / η) * Δ * K ^ 2 = ((1 + η) / η) * Δ * K ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul h1pη
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans_eq
    (measureReal_scaled_chiSquared_ge (hasLaw_statIdeal1D hX hW hΔ hσ₀ n) hσ₀ hn hα)

/-- **`prop:process_dependent_drift` (Type II error)**: under `(A1)` (`ApproxDriftErrorBound`),
`σ ≠ 0`, `n ≥ 1`, `β ∈ (0, 1)`, `η ∈ (0, 1)`, the sufficient variance bound for `σ²`
implies `P_{σ²}(dot_Υ_A accepts H₀) ≤ β`. -/
theorem prop_process_dependent_drift_typeII {σ₀ σ α β η Δ K : ℝ} {n : ℕ}
    (hX : IsStateDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    (hA : ApproxDriftErrorBound P X b A n Δ K)
    (hΔ : 0 < Δ) (hσ : σ ≠ 0) (hn : 1 ≤ n)
    (hβ : β ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1)
    (hsep : ((1 + η) / (1 - η)) *
        ((TauCeti.Probability.chiSquaredMeasure n).quantile (1 - α) /
          (TauCeti.Probability.chiSquaredMeasure n).quantile β) * σ₀ ^ 2 +
        (2 / (η * (1 - η))) *
          ((n : ℝ) * Δ * K ^ 2 / (TauCeti.Probability.chiSquaredMeasure n).quantile β) ≤
      σ ^ 2) :
    P.real {ω | ¬ testApprox1DReject A n Δ σ₀ α η K X ω} ≤ β := by
  have hprobP : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη.2
  let ν := TauCeti.Probability.chiSquaredMeasure n
  have hqβ_pos : 0 < ν.quantile β := quantile_chiSquaredMeasure_pos hn_pos hβ
  have hcutoff : ((1 + η) / (1 - η)) * thresholdCentered1D n σ₀ α +
      (2 / (η * (1 - η))) * Δ * K ^ 2 ≤ (σ ^ 2 / (n : ℝ)) * ν.quantile β := by
    have hmul := mul_le_mul_of_nonneg_right hsep (div_pos hqβ_pos hn_pos).le
    rw [thresholdCentered1D_def]
    have hlhs :
        (((1 + η) / (1 - η)) * (ν.quantile (1 - α) / ν.quantile β) * σ₀ ^ 2 +
            (2 / (η * (1 - η))) * ((n : ℝ) * Δ * K ^ 2 / ν.quantile β)) *
          (ν.quantile β / (n : ℝ)) =
        ((1 + η) / (1 - η)) * ((σ₀ ^ 2 / (n : ℝ)) * ν.quantile (1 - α)) +
          (2 / (η * (1 - η))) * Δ * K ^ 2 := by
      field_simp [hn_pos.ne', hqβ_pos.ne', hη.1.ne', h1mη_pos.ne']
    have hrhs : σ ^ 2 * (ν.quantile β / (n : ℝ)) = (σ ^ 2 / (n : ℝ)) * ν.quantile β := by
      ring
    linarith [hlhs, hrhs]
  have hsub_ae :
      ({ω | ¬ testApprox1DReject A n Δ σ₀ α η K X ω} : Set Ω) ≤ᵐ[P]
        {ω | statIdeal1D X b n Δ ω ≤ (σ ^ 2 / (n : ℝ)) * ν.quantile β} := by
    filter_upwards [statApprox1D_ae_bounds hA hΔ hn hη] with ω ⟨hlo, _⟩ hnot
    rw [testApprox1DReject_iff, thresholdApprox1D_def, not_le] at hnot
    have h1 : (1 - η) * statIdeal1D X b n Δ ω <
        (1 + η) * thresholdCentered1D n σ₀ α +
          (((η + 1) / η) + ((1 - η) / η)) * Δ * K ^ 2 := by
      linarith
    have h2 : ((η + 1) / η) + ((1 - η) / η) = 2 / η := by
      field_simp [hη.1.ne']
      ring
    rw [h2] at h1
    have h3 : statIdeal1D X b n Δ ω <
        ((1 + η) / (1 - η)) * thresholdCentered1D n σ₀ α +
          (2 / (η * (1 - η))) * Δ * K ^ 2 := by
      have hd := div_lt_div_of_pos_right h1 h1mη_pos
      have hls : (1 - η) * statIdeal1D X b n Δ ω / (1 - η) = statIdeal1D X b n Δ ω := by
        field_simp [h1mη_pos.ne']
      have hrs : ((1 + η) * thresholdCentered1D n σ₀ α + 2 / η * Δ * K ^ 2) / (1 - η) =
          ((1 + η) / (1 - η)) * thresholdCentered1D n σ₀ α +
            (2 / (η * (1 - η))) * Δ * K ^ 2 := by
        field_simp [hη.1.ne', h1mη_pos.ne']
      linarith
    exact h3.le.trans hcutoff
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans_eq
    (measureReal_scaled_chiSquared_le_quantile (hasLaw_statIdeal1D hX hW hΔ hσ n) hσ hn hβ)

end ApproxBounds

end ProcessDependentDrift

end Papers.arxiv_2307_10888
