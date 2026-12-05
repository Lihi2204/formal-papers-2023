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
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# 1D Non-centered Quadratic Test (`arXiv:2307.10888v1`, Section 2.1)

Formalization of Lemma `lemma:properties_xi` (exact Gaussian law and independence of the
normalized increments, scaled noncentral chi-squared law of `‖ξ‖²` and `S`, Marcum Q-function
series for even sample size `n = 2m` and positive `u, v`, plus explicit counterexamples for
`u = 0` and odd `n = 1`) and Proposition `prop:separability` (exact Type I error `α` and
necessary and sufficient Type II separability condition), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.10888».hasLaw_normIncr1D`, `iIndepFun_normIncr1D`,
  `hasLaw_sum_sq_normIncr1D`, `hasLaw_statNoncentered1D`, `measureReal_statNoncentered1D_le`.
* `Papers.«arxiv-2307.10888».one_sub_cdf_noncentralChiSquaredMeasure_even_eq_marcumQ`,
  `measureReal_statNoncentered1D_le_marcumQ`, `marcumQ_series_ne_at_zero_noncentrality`,
  `marcumQ_series_ne_odd_degree`.
* `Papers.«arxiv-2307.10888».prop_separability_typeI`, `prop_separability_typeII`,
  `prop_separability_typeII_le`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`):
  `lemma:properties_xi` (L200–L221), `eq:markum_q_function` (L215–L218), and
  `prop:separability` (L233–L258).

## Formalization notes

* The Bessel-series Marcum Q identity (`eq:markum_q_function`, `L217`) holds for even degrees of
  freedom `n = 2m` (`m ≥ 1`) and `u, v > 0`, and does not hold at `u = 0` (`n = 4, v = 1`,
  `marcumQ_series_ne_at_zero_noncentrality`) or odd `n = 1` (`u = v = 1/4`,
  `marcumQ_series_ne_odd_degree`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators

namespace Papers.arxiv_2307_10888

/-! ### Auxiliary lemmas for normalized increments and scaled noncentral laws -/

section Helpers

private lemma normIncr1D_eq_affine_brownian {Ω : Type*} {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ}
    {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ} (hX : IsTimeDriftSDE1D X x₀ b σ W)
    {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) (ω : Ω) :
    normIncr1D X Δ i ω =
      (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ +
        (σ / √Δ) * (W ((((i + 1 : ℕ) : ℝ) * Δ).toNNReal) ω -
          W (((i : ℝ) * Δ).toNNReal) ω) := by
  have hs : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
  have hst : (i : ℝ) * Δ ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
    push_cast
    nlinarith
  rw [normIncr1D_apply, hX.increment_eq hs hst ω]
  ring

private lemma uniformGrid_succ_real {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    uniformGrid (NNReal.mk Δ hΔ) n i.succ = (((i + 1 : ℕ) : ℝ) * Δ).toNNReal := by
  apply NNReal.coe_injective
  rw [uniformGrid_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk, Fin.val_succ,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hΔ)]

private lemma uniformGrid_castSucc_real {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    uniformGrid (NNReal.mk Δ hΔ) n i.castSucc = ((i : ℝ) * Δ).toNNReal := by
  apply NNReal.coe_injective
  rw [uniformGrid_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk, Fin.val_castSucc,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hΔ)]

private lemma uniformGrid_succ_sub_castSucc {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    ((uniformGrid (NNReal.mk Δ hΔ) n i.succ : ℝ) -
      (uniformGrid (NNReal.mk Δ hΔ) n i.castSucc : ℝ)) = Δ := by
  rw [uniformGrid_apply, uniformGrid_apply, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_mk, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

private lemma normIncr1D_eq_normalizedBrownian {Ω : Type*} {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ}
    {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ} (hX : IsTimeDriftSDE1D X x₀ b σ W)
    {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (i : Fin n) (ω : Ω) :
    normIncr1D X Δ i ω =
      (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ +
        σ * TauCeti.normalizedBrownianIncrements W
          (uniformGrid (NNReal.mk Δ hΔ.le) n) ω i := by
  rw [normIncr1D_eq_affine_brownian hX hΔ i ω, TauCeti.normalizedBrownianIncrements_apply,
    uniformGrid_succ_sub_castSucc hΔ.le n i, uniformGrid_succ_real hΔ.le n i,
    uniformGrid_castSucc_real hΔ.le n i]
  ring

end Helpers

/-! ### `lemma:properties_xi`: distribution and independence of 1D non-centered statistics -/

section PropertiesXi

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- **`lemma:properties_xi` (1a)**: each normalized increment `ξ_i` has normal law
`N((∫_{(i-1)Δ}^{iΔ} b_s ds) / √Δ, σ²)` under `P`. -/
theorem hasLaw_normIncr1D (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    {Δ : ℝ} (hΔ : 0 < Δ) (i : ℕ) :
    HasLaw (normIncr1D X Δ i)
      (gaussianReal ((∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ)
        (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
  let t : Fin (i + 1 + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) (i + 1)
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) (i + 1)
  have hnorm := hW.hasLaw_normalizedBrownianIncrements ht
  let idx : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have heval : HasLaw (fun ω ↦ TauCeti.normalizedBrownianIncrements W t ω idx)
      (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin (i + 1) ↦ gaussianReal 0 1) idx).hasLaw.comp hnorm
  have hfn : normIncr1D X Δ i =
      fun ω ↦ (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ +
        σ * TauCeti.normalizedBrownianIncrements W t ω idx := by
    ext ω
    simpa [t, idx] using normIncr1D_eq_normalizedBrownian hX hΔ (i + 1) idx ω
  rw [hfn]
  have haff := gaussianReal_const_add (gaussianReal_const_mul heval σ)
    ((∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ)
  rwa [mul_zero, zero_add, mul_one] at haff

/-- **`lemma:properties_xi` (1b)**: the normalized increments `ξ_1, …, ξ_n` are mutually
independent under `P`. -/
theorem iIndepFun_normIncr1D (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    iIndepFun (fun (i : Fin n) ω ↦ normIncr1D X Δ i ω) P := by
  let t : Fin (n + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) n
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) n
  have hind := hW.hasIndepIncrements n t ht.monotone
  have hmeas_inc : ∀ i : Fin n, AEMeasurable (fun ω ↦ W (t i.succ) ω - W (t i.castSucc) ω) P :=
    fun i ↦ (hW.aemeasurable _).sub (hW.aemeasurable _)
  let g : Fin n → ℝ → ℝ := fun i x ↦
    (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ + (σ / √Δ) * x
  have hg : ∀ i : Fin n,
      AEMeasurable (g i) (P.map fun ω ↦ W (t i.succ) ω - W (t i.castSucc) ω) :=
    fun i ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
  have hcomp := hind.comp₀ g hmeas_inc hg
  refine hcomp.congr fun i ↦ .of_forall fun ω ↦ ?_
  simp only [Function.comp_apply, g, t, uniformGrid_succ_real hΔ.le n i,
    uniformGrid_castSucc_real hΔ.le n i]
  exact (normIncr1D_eq_affine_brownian hX hΔ i ω).symm

/-- **`lemma:properties_xi` (2)**: `‖ξ‖² = ∑_{i=1}^n ξ_i²` follows the scaled noncentral
chi-squared law `σ² χ²_n(λ(σ))` under `P`. -/
theorem hasLaw_sum_sq_normIncr1D (hX : IsTimeDriftSDE1D X x₀ b σ W)
    (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ) (hσ : σ ≠ 0) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ i : Fin n, normIncr1D X Δ i ω ^ 2)
      ((TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))).map (σ ^ 2 * ·)) P := by
  have hind := iIndepFun_normIncr1D hX hW hΔ n
  let Y : Fin n → Ω → ℝ := fun i ω ↦ normIncr1D X Δ i ω / σ
  have hY_ind : iIndepFun Y P := by
    have hmeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ normIncr1D X Δ i ω) P :=
      fun i ↦ (hasLaw_normIncr1D hX hW hΔ i).aemeasurable
    exact hind.comp₀ (fun _ x ↦ x / σ) hmeas fun _ ↦ (measurable_id.div_const σ).aemeasurable
  let m : Fin n → ℝ := fun i ↦
    (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / (σ * √Δ)
  have hY_law : ∀ i : Fin n, HasLaw (Y i) (gaussianReal (m i) 1) P := fun i ↦ by
    have hdiv := gaussianReal_div_const (hasLaw_normIncr1D hX hW hΔ i) σ
    have hm : ((∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ) / σ = m i := by
      simp only [m]
      ring
    have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) / NNReal.mk (σ ^ 2) (sq_nonneg σ) = (1 : ℝ≥0) :=
      div_self (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ))
    simpa only [Y, hm, hv] using hdiv
  have hsum := hY_ind.hasLaw_sum_sq_gaussianReal_noncentral hY_law
  have hlam : ∑ i : Fin n, ‖m i‖₊ ^ 2 = Real.toNNReal (noncentrality1D b n Δ σ) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (noncentrality1D_nonneg b n hΔ.le σ), noncentrality1D_def]
    simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, m]
    have hsq : ∀ i : Fin n,
        ((∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / (σ * √Δ)) ^ 2 =
          (∫ s in ((i : ℝ) * Δ)..(((i : ℝ) + 1 : ℝ) * Δ), b s) ^ 2 / (σ ^ 2 * Δ) := fun i ↦ by
      rw [div_pow, mul_pow, Real.sq_sqrt hΔ.le]
      simp only [Nat.cast_add, Nat.cast_one]
    simp_rw [hsq, ← Finset.sum_div]
  have hcomp : (fun ω ↦ ∑ i : Fin n, normIncr1D X Δ i ω ^ 2) =
      (σ ^ 2 * ·) ∘ (fun ω ↦ ∑ i : Fin n, Y i ω ^ 2) := by
    ext ω
    simp only [Function.comp_apply, Y, div_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ]
  rw [hcomp]
  have hscale : HasLaw (σ ^ 2 * ·)
      ((TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))).map (σ ^ 2 * ·))
      (TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))) :=
    ⟨(measurable_const_mul (σ ^ 2)).aemeasurable, rfl⟩
  rw [Fintype.card_fin, hlam] at hsum
  exact hscale.comp hsum

/-- **`lemma:properties_xi` (3a)**: the non-centered test statistic `S = (1/n) ∑_{i=1}^n ξ_i²`
follows the scaled noncentral chi-squared law `(σ²/n) χ²_n(λ(σ))` under `P`. -/
theorem hasLaw_statNoncentered1D (hX : IsTimeDriftSDE1D X x₀ b σ W)
    (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ) (hσ : σ ≠ 0) (n : ℕ) :
    HasLaw (statNoncentered1D X n Δ)
      ((TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))).map ((σ ^ 2 / (n : ℝ)) * ·)) P := by
  have hsum := hasLaw_sum_sq_normIncr1D hX hW hΔ hσ n
  have hfn : statNoncentered1D X n Δ =
      ((1 / (n : ℝ)) * ·) ∘ (fun ω ↦ ∑ i : Fin n, normIncr1D X Δ i ω ^ 2) := by
    ext ω
    simp [statNoncentered1D_apply]
  rw [hfn]
  have hmul : HasLaw ((1 / (n : ℝ)) * ·)
      (((TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))).map (σ ^ 2 * ·)).map ((1 / (n : ℝ)) * ·))
      ((TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))).map (σ ^ 2 * ·)) :=
    ⟨(measurable_const_mul (1 / (n : ℝ))).aemeasurable, rfl⟩
  have hres := hmul.comp hsum
  rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _)] at hres
  have hmap : (((1 / (n : ℝ)) * ·) ∘ (σ ^ 2 * ·)) = ((σ ^ 2 / (n : ℝ)) * ·) := by
    ext x
    simp only [Function.comp_apply]
    ring
  rwa [hmap] at hres

/-- **`lemma:properties_xi` (3b)**: CDF formula `P(S ≤ t) = F_{χ²_n(λ(σ))}(nt / σ²)` for `n ≥ 1`
and `σ ≠ 0`. -/
theorem measureReal_statNoncentered1D_le (hX : IsTimeDriftSDE1D X x₀ b σ W)
    (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ) (hσ : σ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    P.real {ω | statNoncentered1D X n Δ ω ≤ t} =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure n
        (Real.toNNReal (noncentrality1D b n Δ σ))) ((n : ℝ) * t / σ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < σ ^ 2 / (n : ℝ) := div_pos (sq_pos_iff.mpr hσ) hn_pos
  have hlaw := hasLaw_statNoncentered1D hX hW hΔ hσ n
  let ν := TauCeti.Probability.noncentralChiSquaredMeasure n
    (Real.toNNReal (noncentrality1D b n Δ σ))
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg n) _
  rw [hlaw.measureReal_eq measurableSet_Iic]
  change (ν.map ((σ ^ 2 / (n : ℝ)) * ·)).real (Iic t) = _
  rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
  have hpre : ((σ ^ 2 / (n : ℝ)) * ·) ⁻¹' Iic t = Iic ((n : ℝ) * t / σ ^ 2) := by
    ext x
    simp only [mem_preimage, mem_Iic]
    rw [← le_div_iff₀' hc_pos]
    have hdiv : t / (σ ^ 2 / (n : ℝ)) = (n : ℝ) * t / σ ^ 2 := by
      field_simp [hσ, hn_pos.ne']
    rw [hdiv]
  rw [hpre, ← measureReal_def, cdf_eq_real]

end PropertiesXi

/-! ### Even-`n` Marcum Q-function series (`eq:markum_q_function`) and counterexamples -/

section MarcumQ

/-- Symmetry of the modified Bessel function `I_ν` at negative integer orders:
`I_{-m}(x) = I_m(x)` for every `m : ℕ` and `x : ℝ`. -/
theorem besselI_neg_natCast (m : ℕ) (x : ℝ) :
    Real.besselI (-(m : ℝ)) x = Real.besselI m x := by
  let f : ℕ → ℝ := fun j ↦
    (x / 2) ^ (2 * (j : ℝ) + -(m : ℝ)) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + -(m : ℝ) + 1))
  have hf : HasSum f (Real.besselI (-(m : ℝ)) x) := Real.hasSum_besselI (-(m : ℝ)) x
  have hzero : ∀ i ∈ Finset.range m, f i = 0 := fun i hi ↦ by
    have him : i < m := Finset.mem_range.mp hi
    have harg : (i : ℝ) + -(m : ℝ) + 1 = -((m - 1 - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      ring
    simp only [f, harg, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  have hshift : HasSum (fun k : ℕ ↦ f (k + m)) (Real.besselI (-(m : ℝ)) x) := by
    rw [← sub_zero (Real.besselI (-(m : ℝ)) x), ← Finset.sum_eq_zero hzero]
    exact (hasSum_nat_add_iff' m).mpr hf
  have hcongr : (fun k : ℕ ↦ f (k + m)) =
      fun k : ℕ ↦ (x / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by
    ext k
    have hexp : 2 * ((k + m : ℕ) : ℝ) + -(m : ℝ) = ((2 * k + m : ℕ) : ℝ) := by
      push_cast; ring
    have hg : ((k + m : ℕ) : ℝ) + -(m : ℝ) + 1 = (k : ℝ) + 1 := by
      push_cast; ring
    dsimp only [f]
    rw [hexp, Real.rpow_natCast, hg, Real.Gamma_nat_eq_factorial]
    ring
  rw [hcongr] at hshift
  exact hshift.unique (Real.hasSum_besselI_natCast m x)

/-- For every integer `k : ℤ` and `x : ℝ`, `I_k(x) = I_{|k|}(x)`. -/
theorem besselI_intCast (k : ℤ) (x : ℝ) :
    Real.besselI (k : ℝ) x = Real.besselI k.natAbs x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp
  · simp [besselI_neg_natCast]

private def marcumIndexEquiv (m : ℕ) (hm : 1 ≤ m) :
    ℕ × ℕ ≃ {p : ℕ × ℕ // p.2 < m + p.1} where
  toFun rt :=
    if h : rt.1 < m - 1 then
      ⟨(rt.2, rt.2 + (m - 1 - rt.1)), by dsimp; omega⟩
    else
      ⟨(rt.2 + (rt.1 - (m - 1)), rt.2), by dsimp; omega⟩
  invFun p :=
    (m + p.1.1 - 1 - p.1.2, min p.1.1 p.1.2)
  left_inv rt := by
    rcases rt with ⟨r, t⟩
    dsimp only
    split_ifs with h
    · ext <;> dsimp <;> omega
    · ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨⟨j, s⟩, hp⟩
    dsimp only
    split_ifs with h
    · ext <;> dsimp <;> omega
    · ext <;> dsimp <;> omega

private lemma marcum_term_neg {u v : ℝ} (hu : 0 < u) (d t : ℕ) :
    ((u ^ 2 / 2) ^ t / (t.factorial : ℝ)) *
        ((v ^ 2 / 2) ^ (t + d) / ((t + d).factorial : ℝ)) =
      (u / v) ^ (-(d : ℤ)) *
        ((u * v / 2) ^ (2 * t + d) / ((t.factorial : ℝ) * ((t + d).factorial : ℝ))) := by
  have h1 : (u / v) ^ (-(d : ℤ)) = (v / u) ^ d := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  rw [h1]
  have h2 : (u ^ 2 / 2) ^ t * (v ^ 2 / 2) ^ (t + d) =
      (v / u) ^ d * (u * v / 2) ^ (2 * t + d) := by
    have hpow1 : (u ^ 2 / 2) ^ t = u ^ (2 * t) / 2 ^ t := by
      rw [div_pow, ← pow_mul]
    have hpow2 : (v ^ 2 / 2) ^ (t + d) = v ^ (2 * t + 2 * d) / 2 ^ (t + d) := by
      rw [div_pow, ← pow_mul, mul_add]
    have hpow3 : (u * v / 2) ^ (2 * t + d) =
        (u ^ (2 * t + d) * v ^ (2 * t + d)) / 2 ^ (2 * t + d) := by
      rw [div_pow, mul_pow]
    rw [hpow1, hpow2, hpow3, div_pow]
    field_simp [hu.ne']
    ring_nf
  calc
    ((u ^ 2 / 2) ^ t / (t.factorial : ℝ)) *
        ((v ^ 2 / 2) ^ (t + d) / ((t + d).factorial : ℝ))
        = ((u ^ 2 / 2) ^ t * (v ^ 2 / 2) ^ (t + d)) /
            ((t.factorial : ℝ) * ((t + d).factorial : ℝ)) := by ring
    _ = ((v / u) ^ d * (u * v / 2) ^ (2 * t + d)) /
            ((t.factorial : ℝ) * ((t + d).factorial : ℝ)) := by rw [h2]
    _ = (v / u) ^ d *
            ((u * v / 2) ^ (2 * t + d) / ((t.factorial : ℝ) * ((t + d).factorial : ℝ))) := by ring

private lemma marcum_term_pos {u v : ℝ} (hv : 0 < v) (d t : ℕ) :
    ((u ^ 2 / 2) ^ (t + d) / ((t + d).factorial : ℝ)) *
        ((v ^ 2 / 2) ^ t / (t.factorial : ℝ)) =
      (u / v) ^ (d : ℤ) *
        ((u * v / 2) ^ (2 * t + d) / ((t.factorial : ℝ) * ((t + d).factorial : ℝ))) := by
  rw [zpow_natCast]
  have h2 : (u ^ 2 / 2) ^ (t + d) * (v ^ 2 / 2) ^ t =
      (u / v) ^ d * (u * v / 2) ^ (2 * t + d) := by
    rw [div_pow, div_pow, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
    field_simp [hv.ne']
    ring_nf
  calc
    ((u ^ 2 / 2) ^ (t + d) / ((t + d).factorial : ℝ)) *
        ((v ^ 2 / 2) ^ t / (t.factorial : ℝ))
        = ((u ^ 2 / 2) ^ (t + d) * (v ^ 2 / 2) ^ t) /
            ((t.factorial : ℝ) * ((t + d).factorial : ℝ)) := by ring
    _ = ((u / v) ^ d * (u * v / 2) ^ (2 * t + d)) /
            ((t.factorial : ℝ) * ((t + d).factorial : ℝ)) := by rw [h2]
    _ = (u / v) ^ d *
            ((u * v / 2) ^ (2 * t + d) / ((t.factorial : ℝ) * ((t + d).factorial : ℝ))) := by ring

/-- **`eq:markum_q_function` (even `n = 2m`, `u, v > 0`)**: the upper tail probability
`1 - P(χ²_{2m}(u²) ≤ v²)` equals the Marcum Q-function series
`exp(-(u² + v²)/2) * ∑_{k = 1 - m}^∞ (u/v)^k I_k(uv)`. -/
theorem one_sub_cdf_noncentralChiSquaredMeasure_even_eq_marcumQ {m : ℕ} (hm : 1 ≤ m)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * m : ℕ) : ℝ)
        (Real.toNNReal (u ^ 2))) (v ^ 2) =
      Real.exp (-(u ^ 2 + v ^ 2) / 2) *
        ∑' r : ℕ, (u / v) ^ ((r : ℤ) + 1 - m) *
          Real.besselI (((r : ℤ) + 1 - m : ℤ) : ℝ) (u * v) := by
  let a : ℝ := u ^ 2 / 2
  let y : ℝ := v ^ 2 / 2
  have hk_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  let l : ℝ≥0 := Real.toNNReal (u ^ 2)
  have hl_coe : (l : ℝ) = u ^ 2 := Real.coe_toNNReal (u ^ 2) (sq_nonneg u)
  change 1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * m : ℕ) : ℝ) l) (v ^ 2) = _
  rw [TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq hk_pos l (v ^ 2)]
  let P : ℕ → ℝ := fun j ↦ Real.exp (-a) * a ^ j / (j.factorial : ℝ)
  let S : ℕ → ℝ := fun j ↦ Real.exp (-y) * ∑ s ∈ Finset.range (m + j), y ^ s / (s.factorial : ℝ)
  have hP_hasSum : HasSum P 1 := by
    have hpow := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp a).mul_left
      (Real.exp (-a))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hpow
    refine hpow.congr_fun fun j ↦ by simp [P, mul_div_assoc]
  have hterm_eq : ∀ j : ℕ,
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ j / (j.factorial : ℝ)) *
          TauCeti.regularizedGamma ((((2 * m : ℕ) : ℝ) + 2 * j) / 2) (v ^ 2 / 2) =
        P j - P j * S j := fun j ↦ by
    have hdeg : ((((2 * m : ℕ) : ℝ) + 2 * j) / 2) = ((m + j : ℕ) : ℝ) := by
      push_cast; ring
    have hne : m + j ≠ 0 := by omega
    rw [hdeg, TauCeti.regularizedGamma_natCast hne (by positivity), hl_coe]
    simp only [P, S, a, y, mul_sub, mul_one]
    have h1 : Real.exp (-u ^ 2 / 2) = Real.exp (-(u ^ 2 / 2)) := by ring_nf
    rw [h1]
  have hPS_bound : ∀ j : ℕ, 0 ≤ P j * S j ∧ P j * S j ≤ P j := fun j ↦ by
    have hP0 : 0 ≤ P j := by simp only [P]; positivity
    have hS0 : 0 ≤ S j := by
      simp only [S]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun s _ ↦
          div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _))
    have hS1 : S j ≤ 1 := by
      have hgam := TauCeti.regularizedGamma_nonneg ((m + j : ℕ) : ℝ) y
      rw [TauCeti.regularizedGamma_natCast (by omega : m + j ≠ 0) (by positivity)] at hgam
      linarith
    exact ⟨mul_nonneg hP0 hS0, mul_le_of_le_one_right hP0 hS1⟩
  have hPS_sum : Summable fun j : ℕ ↦ P j * S j :=
    Summable.of_nonneg_of_le (fun j ↦ (hPS_bound j).1) (fun j ↦ (hPS_bound j).2)
      hP_hasSum.summable
  have hcdf_eq : (∑' j : ℕ,
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ j / (j.factorial : ℝ)) *
          TauCeti.regularizedGamma ((((2 * m : ℕ) : ℝ) + 2 * j) / 2) (v ^ 2 / 2)) =
      1 - ∑' j : ℕ, P j * S j := by
    simp_rw [hterm_eq]
    rw [hP_hasSum.summable.tsum_sub hPS_sum, hP_hasSum.tsum_eq]
  rw [hcdf_eq, sub_sub_cancel]
  let f : ℕ × ℕ → ℝ := fun p ↦ (a ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))
  have hf_sum : Summable f := by
    have hfa : Summable fun n : ℕ ↦ ‖a ^ n / (n.factorial : ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using (Real.summable_pow_div_factorial a).abs
    have hfy : Summable fun n : ℕ ↦ ‖y ^ n / (n.factorial : ℝ)‖ := by
      simpa only [Real.norm_eq_abs] using (Real.summable_pow_div_factorial y).abs
    exact summable_mul_of_summable_norm hfa hfy
  have hf_sub : Summable fun p : {p : ℕ × ℕ // p.2 < m + p.1} ↦ f p.1 := hf_sum.subtype _
  let e := marcumIndexEquiv m hm
  have he_sum : Summable (fun rt : ℕ × ℕ ↦ f (e rt).1) :=
    (e.summable_iff (f := fun p : {p : ℕ × ℕ // p.2 < m + p.1} ↦ f p.1)).mpr hf_sub
  have htsum_sub :
      (∑' j : ℕ, (a ^ j / (j.factorial : ℝ)) *
          ∑ s ∈ Finset.range (m + j), y ^ s / (s.factorial : ℝ)) =
        ∑' p : {p : ℕ × ℕ // p.2 < m + p.1}, f p.1 := by
    let g : ℕ → ℕ → ℝ := fun j s ↦ if s < m + j then f (j, s) else 0
    have hg_sum : Summable (Function.uncurry g) := by
      refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hf_sum
      · dsimp only [Function.uncurry, g]
        split_ifs <;> positivity
      · dsimp only [Function.uncurry, g]
        split_ifs
        · exact le_rfl
        · positivity
    have h1 :
        (∑' j : ℕ, (a ^ j / (j.factorial : ℝ)) *
            ∑ s ∈ Finset.range (m + j), y ^ s / (s.factorial : ℝ)) =
          ∑' p : ℕ × ℕ, g p.1 p.2 := by
      change _ = ∑' p : ℕ × ℕ, Function.uncurry g p
      rw [hg_sum.tsum_prod]
      refine tsum_congr fun j ↦ ?_
      change _ = ∑' s : ℕ, g j s
      rw [tsum_eq_sum (s := Finset.range (m + j))
          (fun s hs ↦ by simp [g, Finset.mem_range.mpr.mt hs]),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs ↦ by simp [g, Finset.mem_range.mp hs, f]
    have h2 : (∑' p : {p : ℕ × ℕ // p.2 < m + p.1}, f p.1) = ∑' p : ℕ × ℕ, g p.1 p.2 := by
      have hsub : (fun p : ℕ × ℕ ↦ g p.1 p.2) =
          Set.indicator {p : ℕ × ℕ | p.2 < m + p.1} f := by
        ext ⟨j, s⟩
        simp [g, Set.indicator_apply]
      rw [hsub, ← tsum_subtype {p : ℕ × ℕ | p.2 < m + p.1} f]
      rfl
    exact h1.trans h2.symm
  have htsum_eq : (∑' j : ℕ, P j * S j) =
      Real.exp (-(u ^ 2 + v ^ 2) / 2) *
        ∑' p : {p : ℕ × ℕ // p.2 < m + p.1}, f p.1 := by
    have hPS_eq : (fun j ↦ P j * S j) =
        fun j ↦ Real.exp (-(u ^ 2 + v ^ 2) / 2) *
          ((a ^ j / (j.factorial : ℝ)) *
            ∑ s ∈ Finset.range (m + j), y ^ s / (s.factorial : ℝ)) := by
      ext j
      simp only [P, S, a, y]
      have hexp : Real.exp (-(u ^ 2 / 2)) * Real.exp (-(v ^ 2 / 2)) =
          Real.exp (-(u ^ 2 + v ^ 2) / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hexp]
      ring
    rw [hPS_eq, tsum_mul_left, htsum_sub]
  rw [htsum_eq, ← e.tsum_eq (fun p : {p : ℕ × ℕ // p.2 < m + p.1} ↦ f p.1)]
  change Real.exp (-(u ^ 2 + v ^ 2) / 2) * ∑' p : ℕ × ℕ, (fun r t ↦ f (e (r, t)).1) p.1 p.2 = _
  rw [(he_sum : Summable (Function.uncurry fun r t ↦ f (e (r, t)).1)).tsum_prod]
  congr 1
  refine tsum_congr fun r ↦ ?_
  by_cases hr : r < m - 1
  · let d : ℕ := m - 1 - r
    have hdeg : ((r : ℤ) + 1 - m) = -(d : ℤ) := by omega
    have hrow : (fun t : ℕ ↦ f (e (r, t)).1) = fun t ↦
        (u / v) ^ (-(d : ℤ)) *
          ((u * v / 2) ^ (2 * t + d) / ((t.factorial : ℝ) * ((t + d).factorial : ℝ))) := by
      ext t
      have he : (e (r, t)).1 = (t, t + d) := by
        simp [e, marcumIndexEquiv, hr, d]
      dsimp only [f, a, y]
      rw [he]
      exact marcum_term_neg hu d t
    rw [hrow, tsum_mul_left, (Real.hasSum_besselI_natCast d (u * v)).tsum_eq,
      hdeg, besselI_intCast]
    simp [d]
  · let d : ℕ := r - (m - 1)
    have hdeg : ((r : ℤ) + 1 - m) = (d : ℤ) := by omega
    have hrow : (fun t : ℕ ↦ f (e (r, t)).1) = fun t ↦
        (u / v) ^ (d : ℤ) *
          ((u * v / 2) ^ (2 * t + d) / ((t.factorial : ℝ) * ((t + d).factorial : ℝ))) := by
      ext t
      have he : (e (r, t)).1 = (t + d, t) := by
        simp [e, marcumIndexEquiv, hr, d]
      dsimp only [f, a, y]
      rw [he]
      exact marcum_term_pos hv d t
    rw [hrow, tsum_mul_left, (Real.hasSum_besselI_natCast d (u * v)).tsum_eq,
      hdeg, besselI_intCast]
    simp [d]

/-- **`lemma:properties_xi` (3c, even `n = 2m`)**: Marcum Q-function CDF formula for `S`
when `n = 2m ≥ 2`, `0 < t`, and `noncentrality1D b (2 * m) Δ σ > 0`. -/
theorem measureReal_statNoncentered1D_le_marcumQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P) {Δ : ℝ} (hΔ : 0 < Δ)
    (hσ : σ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hlam : 0 < noncentrality1D b (2 * m) Δ σ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | statNoncentered1D X (2 * m) Δ ω ≤ t} =
      1 - Real.exp (-(noncentrality1D b (2 * m) Δ σ +
          ((2 * m : ℕ) : ℝ) * t / σ ^ 2) / 2) *
        ∑' r : ℕ, (√(noncentrality1D b (2 * m) Δ σ) /
            √(((2 * m : ℕ) : ℝ) * t / σ ^ 2)) ^ ((r : ℤ) + 1 - m) *
          Real.besselI (((r : ℤ) + 1 - m : ℤ) : ℝ)
            (√(noncentrality1D b (2 * m) Δ σ) *
              √(((2 * m : ℕ) : ℝ) * t / σ ^ 2)) := by
  have hcdf := measureReal_statNoncentered1D_le hX hW hΔ hσ (n := 2 * m) (by omega) t
  let u : ℝ := √(noncentrality1D b (2 * m) Δ σ)
  let v : ℝ := √(((2 * m : ℕ) : ℝ) * t / σ ^ 2)
  have hu : 0 < u := Real.sqrt_pos.mpr hlam
  have hv : 0 < v := Real.sqrt_pos.mpr (div_pos (mul_pos (by positivity) ht) (sq_pos_iff.mpr hσ))
  have hu_sq : u ^ 2 = noncentrality1D b (2 * m) Δ σ := Real.sq_sqrt hlam.le
  have hv_sq : v ^ 2 = ((2 * m : ℕ) : ℝ) * t / σ ^ 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.le) (sq_nonneg σ))
  have hmar := one_sub_cdf_noncentralChiSquaredMeasure_even_eq_marcumQ hm hu hv
  rw [hu_sq, hv_sq] at hmar
  rw [hcdf]
  exact eq_sub_of_add_eq (by linarith)

/-- **Counterexample to `eq:markum_q_function` at `u = 0` (`n = 4, m = 2, v = 1`)**:
the literal series collapses at `r = 1` (`k = 0`) to `exp(-1/2)`, whereas
`1 - P(χ²_4(0) ≤ 1) = (3/2) exp(-1/2)`. -/
theorem marcumQ_series_ne_at_zero_noncentrality :
    1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure 4 0) (1 ^ 2) ≠
      Real.exp (-(0 ^ 2 + 1 ^ 2) / 2) *
        ∑' r : ℕ, (0 / 1 : ℝ) ^ ((r : ℤ) + 1 - 2) *
          Real.besselI (((r : ℤ) + 1 - 2 : ℤ) : ℝ) (0 * 1) := by
  have hlhs : 1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure 4 0) (1 ^ 2) =
      (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
      TauCeti.Probability.cdf_chiSquaredMeasure_eq (by norm_num)]
    have h4 : (4 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h4, TauCeti.regularizedGamma_natCast (by norm_num) (by norm_num)]
    simp [Finset.sum_range_succ]
    ring
  have hrhs : Real.exp (-(0 ^ 2 + 1 ^ 2) / 2) *
      ∑' r : ℕ, (0 / 1 : ℝ) ^ ((r : ℤ) + 1 - 2) *
        Real.besselI (((r : ℤ) + 1 - 2 : ℤ) : ℝ) (0 * 1) =
      Real.exp (-(1 / 2 : ℝ)) := by
    have hterm : (fun r : ℕ ↦ (0 / 1 : ℝ) ^ ((r : ℤ) + 1 - 2) *
        Real.besselI (((r : ℤ) + 1 - 2 : ℤ) : ℝ) (0 * 1)) =
        fun r : ℕ ↦ if r = 1 then (1 : ℝ) else 0 := by
      ext r
      rcases r with _ | _ | r
      · simp [Real.besselI_zero]
      · simp [Real.besselI_zero]
      · have hne : (((r + 2 : ℕ) : ℤ) + 1 - 2 : ℤ) ≠ 0 := by omega
        have hneR : ((((r + 2 : ℕ) : ℤ) + 1 - 2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
        simp only [zero_div, mul_zero, zero_mul, Real.besselI_zero, ite_eq_right hneR]
        rw [ite_eq_right (by omega)]
    rw [hterm, (hasSum_ite_eq 1 (1 : ℝ)).tsum_eq]
    ring_nf
  rw [hlhs, hrhs]
  have hexp : Real.exp (-(1 / 2 : ℝ)) ≠ 0 := Real.exp_ne_zero _
  intro h
  have : ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 2 : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · norm_num at h0
  · exact hexp h0

private lemma regularizedGamma_add_nat_le {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (k : ℕ) :
    TauCeti.regularizedGamma (s + k) x ≤ TauCeti.regularizedGamma s x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : 0 < s + (k : ℝ) := by positivity
    have hstep := TauCeti.regularizedGamma_add_one hsk hx
    have hrem : 0 ≤ x ^ (s + (k : ℝ)) * Real.exp (-x) / Real.Gamma (s + (k : ℝ) + 1) := by
      have hg : 0 < Real.Gamma (s + (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have heq : s + ((k + 1 : ℕ) : ℝ) = s + (k : ℝ) + 1 := by push_cast; ring
    rw [heq, hstep]
    linarith

private lemma gamma_three_halves_le_add_nat (k : ℕ) :
    Real.Gamma (3 / 2 : ℝ) ≤ Real.Gamma ((k : ℝ) + 3 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
    have hge : (1 : ℝ) ≤ (k : ℝ) + 3 / 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have heq : ((k + 1 : ℕ) : ℝ) + 3 / 2 = ((k : ℝ) + 3 / 2) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hk]
    have hpos : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    nlinarith

/-- **Counterexample to `eq:markum_q_function` for odd degree (`n = 1`, `m = 1/2`,
`u = 1/4 > 0, v = 1/4 > 0`)**: the literal half-integer Bessel series does not equal
`1 - P(χ²_1(u²) ≤ v²)`. -/
theorem marcumQ_series_ne_odd_degree :
    1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure 1 (Real.toNNReal ((1 / 4 : ℝ) ^ 2)))
        ((1 / 4 : ℝ) ^ 2) ≠
      Real.exp (-((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) / 2) *
        ∑' r : ℕ, ((1 / 4 : ℝ) / (1 / 4 : ℝ)) ^ ((r : ℝ) + 1 - 1 / 2) *
          Real.besselI ((r : ℝ) + 1 - 1 / 2) ((1 / 4 : ℝ) * (1 / 4 : ℝ)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt2pi : (2 : ℝ) < √(2 : ℝ) * √Real.pi := by
    rw [← Real.sqrt_mul zero_le_two]
    have hlt : (4 : ℝ) < 2 * Real.pi := by linarith
    have hsq := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ 4) hlt
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    linarith [hsq, h4]
  have hgam_half :
      TauCeti.regularizedGamma (1 / 2 : ℝ) (1 / 32 : ℝ) ≤ (1 / 4 : ℝ) := by
    rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral (by norm_num),
      Real.Gamma_one_half_eq]
    have hsub : (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) =
        fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-t) := by
      ext t; norm_num
    have hle_int :
        (∫ t in (0 : ℝ)..(1 / 32 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) ≤
          ∫ t in (0 : ℝ)..(1 / 32 : ℝ), t ^ (-1 / 2 : ℝ) := by
      rw [hsub]
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
      · exact TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := -1 / 2) (by norm_num) 0 (1 / 32)
      · exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      · exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
          (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    have hint_val : ∫ t in (0 : ℝ)..(1 / 32 : ℝ), t ^ (-1 / 2 : ℝ) = 2 * √(1 / 32 : ℝ) := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      simp only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    have hsqrt32 : 2 * √(1 / 32 : ℝ) = 1 / (2 * √(2 : ℝ)) := by
      have hpos : 0 < 2 * √(2 : ℝ) := by positivity
      rw [eq_div_iff hpos.ne']
      have hsq : (2 * √(1 / 32 : ℝ) * (2 * √(2 : ℝ))) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt zero_le_two]
        norm_num
      have hnonneg : 0 ≤ 2 * √(1 / 32 : ℝ) * (2 * √(2 : ℝ)) := by positivity
      nlinarith
    calc
      (∫ t in (0 : ℝ)..(1 / 32 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) / √Real.pi
          ≤ (1 / (2 * √(2 : ℝ))) / √Real.pi := by
            gcongr
            exact hle_int.trans_eq (hint_val.trans hsqrt32)
      _ = 1 / (2 * (√(2 : ℝ) * √Real.pi)) := by ring
      _ ≤ 1 / (2 * 2) := by gcongr
      _ = 1 / 4 := by norm_num
  have hlhs_ge : (3 / 4 : ℝ) ≤
      1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure 1
          (Real.toNNReal ((1 / 4 : ℝ) ^ 2)))
        ((1 / 4 : ℝ) ^ 2) := by
    let l : ℝ≥0 := Real.toNNReal ((1 / 4 : ℝ) ^ 2)
    have hl_coe : (l : ℝ) = (1 / 4 : ℝ) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    change (3 / 4 : ℝ) ≤
      1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure 1 l) ((1 / 4 : ℝ) ^ 2)
    rw [TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq (by norm_num : (0 : ℝ) < 1) l _]
    let w : ℕ → ℝ := fun k ↦
      Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ k / (k.factorial : ℝ)
    have hw_hasSum : HasSum w 1 := by
      have ha : (l : ℝ) / 2 = 1 / 32 := by rw [hl_coe]; norm_num
      have hpow := (Real.exp_eq_exp_ℝ ▸
        NormedSpace.expSeries_div_hasSum_exp (1 / 32 : ℝ)).mul_left (Real.exp (-(1 / 32 : ℝ)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hpow
      refine hpow.congr_fun fun k ↦ ?_
      simp only [w, ha, neg_div]
      ring
    have hterm_le : ∀ k : ℕ,
        w k * TauCeti.regularizedGamma ((1 + 2 * (k : ℝ)) / 2) (((1 / 4 : ℝ) ^ 2) / 2) ≤
          (1 / 4 : ℝ) * w k := fun k ↦ by
      have hw0 : 0 ≤ w k := by simp only [w]; positivity
      have hdeg : (1 + 2 * (k : ℝ)) / 2 = 1 / 2 + (k : ℝ) := by ring
      have harg : ((1 / 4 : ℝ) ^ 2) / 2 = 1 / 32 := by norm_num
      rw [hdeg, harg]
      have hg := (regularizedGamma_add_nat_le (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 32) k).trans hgam_half
      nlinarith
    have hterm_sum : Summable fun k : ℕ ↦
        w k * TauCeti.regularizedGamma ((1 + 2 * (k : ℝ)) / 2) (((1 / 4 : ℝ) ^ 2) / 2) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) hterm_le
        (hw_hasSum.summable.mul_left (1 / 4 : ℝ))
      have hw0 : 0 ≤ w k := by simp only [w]; positivity
      exact mul_nonneg hw0 (TauCeti.regularizedGamma_nonneg _ _)
    have hcdf_le :
        (∑' k : ℕ, w k *
            TauCeti.regularizedGamma ((1 + 2 * (k : ℝ)) / 2) (((1 / 4 : ℝ) ^ 2) / 2)) ≤
          1 / 4 := by
      calc
        (∑' k : ℕ, w k *
            TauCeti.regularizedGamma ((1 + 2 * (k : ℝ)) / 2) (((1 / 4 : ℝ) ^ 2) / 2))
            ≤ ∑' k : ℕ, (1 / 4 : ℝ) * w k :=
              hterm_sum.tsum_le_tsum hterm_le (hw_hasSum.summable.mul_left _)
        _ = (1 / 4 : ℝ) * ∑' k : ℕ, w k := tsum_mul_left
        _ = 1 / 4 := by rw [hw_hasSum.tsum_eq, mul_one]
    have hcdf_eq : (∑' k : ℕ,
        (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ k / (k.factorial : ℝ)) *
            TauCeti.regularizedGamma ((1 + 2 * (k : ℝ)) / 2) (((1 / 4 : ℝ) ^ 2) / 2)) =
        ∑' k : ℕ, w k *
          TauCeti.regularizedGamma ((1 + 2 * (k : ℝ)) / 2) (((1 / 4 : ℝ) ^ 2) / 2) := rfl
    rw [hcdf_eq]
    linarith
  have hgam32 : (1 / 2 : ℝ) < Real.Gamma (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have h1 : (1 : ℝ) < √Real.pi := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) < Real.pi)
      simpa using h
    linarith
  have hbes_le : ∀ r : ℕ,
      Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ) ≤
        (1 / 2 : ℝ) * (1024 / 1023 : ℝ) * (1 / 32 : ℝ) ^ r := fun r ↦ by
    have hhs := Real.hasSum_besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ)
    have hgeom : HasSum (fun j : ℕ ↦ ((1 / 2 : ℝ) * (1 / 32 : ℝ) ^ r) * (1 / 1024 : ℝ) ^ j)
        (((1 / 2 : ℝ) * (1 / 32 : ℝ) ^ r) * (1 - (1 / 1024 : ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm : ∀ j : ℕ,
        ((1 / 16 : ℝ) / 2) ^ (2 * (j : ℝ) + ((r : ℝ) + 1 / 2)) /
            ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ((r : ℝ) + 1 / 2) + 1)) ≤
          ((1 / 2 : ℝ) * (1 / 32 : ℝ) ^ r) * (1 / 1024 : ℝ) ^ j := fun j ↦ by
      have harg : (j : ℝ) + ((r : ℝ) + 1 / 2) + 1 = ((j + r : ℕ) : ℝ) + 3 / 2 := by
        push_cast; ring
      have hgam_ge : (1 / 2 : ℝ) ≤ Real.Gamma ((j : ℝ) + ((r : ℝ) + 1 / 2) + 1) := by
        rw [harg]
        exact hgam32.le.trans (gamma_three_halves_le_add_nat (j + r))
      have hfac_ge : (1 : ℝ) ≤ (j.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
      have hden : (1 / 2 : ℝ) ≤
          (j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ((r : ℝ) + 1 / 2) + 1) := by
        nlinarith
      have hnum : ((1 / 16 : ℝ) / 2) ^ (2 * (j : ℝ) + ((r : ℝ) + 1 / 2)) =
          (1 / 32 : ℝ) ^ (1 / 2 : ℝ) * (1 / 32 : ℝ) ^ r * (1 / 1024 : ℝ) ^ j := by
        rw [show (1 / 16 : ℝ) / 2 = 1 / 32 by norm_num,
          show 2 * (j : ℝ) + ((r : ℝ) + 1 / 2) =
            ((2 * j + r : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
          Real.rpow_add (by norm_num), Real.rpow_natCast, pow_add, pow_mul]
        norm_num
        ring
      have hsqrt32_le : (1 / 32 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
        rw [← Real.sqrt_eq_rpow]
        have h := Real.sqrt_le_sqrt (by norm_num : (1 / 32 : ℝ) ≤ (1 / 4) ^ 2)
        have h4 : √((1 / 4 : ℝ) ^ 2) = 1 / 4 := Real.sqrt_sq (by norm_num)
        linarith [h, h4]
      calc
        ((1 / 16 : ℝ) / 2) ^ (2 * (j : ℝ) + ((r : ℝ) + 1 / 2)) /
            ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ((r : ℝ) + 1 / 2) + 1))
            ≤ ((1 / 16 : ℝ) / 2) ^ (2 * (j : ℝ) + ((r : ℝ) + 1 / 2)) / (1 / 2 : ℝ) := by
              gcongr
        _ = 2 * ((1 / 32 : ℝ) ^ (1 / 2 : ℝ) * (1 / 32 : ℝ) ^ r * (1 / 1024 : ℝ) ^ j) := by
              rw [hnum]; ring
        _ ≤ 2 * ((1 / 4 : ℝ) * (1 / 32 : ℝ) ^ r * (1 / 1024 : ℝ) ^ j) := by
              gcongr
        _ = ((1 / 2 : ℝ) * (1 / 32 : ℝ) ^ r) * (1 / 1024 : ℝ) ^ j := by ring
    have hle := hhs.summable.tsum_le_tsum hterm hgeom.summable
    rw [hhs.tsum_eq, hgeom.tsum_eq] at hle
    norm_num at hle ⊢
    linarith
  have hrhs_lt :
      Real.exp (-((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) / 2) *
        ∑' r : ℕ, ((1 / 4 : ℝ) / (1 / 4 : ℝ)) ^ ((r : ℝ) + 1 - 1 / 2) *
          Real.besselI ((r : ℝ) + 1 - 1 / 2) ((1 / 4 : ℝ) * (1 / 4 : ℝ)) < (3 / 4 : ℝ) := by
    have hsimp : (fun r : ℕ ↦ ((1 / 4 : ℝ) / (1 / 4 : ℝ)) ^ ((r : ℝ) + 1 - 1 / 2) *
          Real.besselI ((r : ℝ) + 1 - 1 / 2) ((1 / 4 : ℝ) * (1 / 4 : ℝ))) =
        fun r : ℕ ↦ Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ) := by
      ext r
      rw [div_self (by norm_num), Real.one_rpow, one_mul]
      ring_nf
    rw [hsimp]
    have hgeom_r : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) * (1024 / 1023 : ℝ) * (1 / 32 : ℝ) ^ r)
        (((1 / 2 : ℝ) * (1024 / 1023 : ℝ)) * (1 - (1 / 32 : ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hbes_nonneg : ∀ r : ℕ, 0 ≤ Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ) := fun r ↦
      (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by norm_num)).le
    have hbes_sum : Summable fun r : ℕ ↦ Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ) :=
      Summable.of_nonneg_of_le hbes_nonneg hbes_le hgeom_r.summable
    have hsum_le : (∑' r : ℕ, Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ)) ≤
        ((1 / 2 : ℝ) * (1024 / 1023 : ℝ)) * (1 - (1 / 32 : ℝ))⁻¹ := by
      have h := hbes_sum.tsum_le_tsum hbes_le hgeom_r.summable
      rwa [hgeom_r.tsum_eq] at h
    have hexp_le : Real.exp (-((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hsum_nonneg : 0 ≤ ∑' r : ℕ, Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ) :=
      tsum_nonneg hbes_nonneg
    have hmul : Real.exp (-((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) / 2) *
        (∑' r : ℕ, Real.besselI ((r : ℝ) + 1 / 2) (1 / 16 : ℝ)) ≤
          1 * (((1 / 2 : ℝ) * (1024 / 1023 : ℝ)) * (1 - (1 / 32 : ℝ))⁻¹) :=
      mul_le_mul hexp_le hsum_le hsum_nonneg zero_le_one
    linarith [show (1 : ℝ) * (((1 / 2 : ℝ) * (1024 / 1023 : ℝ)) * (1 - (1 / 32 : ℝ))⁻¹) < 3 / 4 by
      norm_num]
  linarith

end MarcumQ

/-! ### `prop:separability`: Type I error and exact Type II separability condition -/

section Separability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {x₀ : Ω → ℝ} {b : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- **`prop:separability` (Type I error)**: the non-centered test `Υ` has exact Type I error `α`
under `H₀ : σ² = σ₀²` (`n ≥ 1`, `σ₀ ≠ 0`, `α ∈ (0, 1)`). -/
theorem prop_separability_typeI {σ₀ α Δ : ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ b σ₀ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hn : 1 ≤ n) (hα : α ∈ Ioo 0 1) :
    P.real {ω | testNoncentered1DReject b n Δ σ₀ α X ω} = α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < σ₀ ^ 2 / (n : ℝ) := div_pos (sq_pos_iff.mpr hσ₀) hn_pos
  let ν := TauCeti.Probability.noncentralChiSquaredMeasure n
    (Real.toNNReal (noncentrality1D b n Δ σ₀))
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg n) _
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_noncentralChiSquaredMeasure hn_pos _
  have hlaw := hasLaw_statNoncentered1D hX hW hΔ hσ₀ n
  have hset : {ω | testNoncentered1DReject b n Δ σ₀ α X ω} =
      {ω | thresholdNoncentered1D b n Δ σ₀ α ≤ statNoncentered1D X n Δ ω} := by
    ext ω
    simp [testNoncentered1DReject_iff]
  have hpre : ((σ₀ ^ 2 / (n : ℝ)) * ·) ⁻¹' Ici (thresholdNoncentered1D b n Δ σ₀ α) =
      Ici (ν.quantile (1 - α)) := by
    ext x
    rw [mem_preimage, mem_Ici, mem_Ici, thresholdNoncentered1D_def]
    exact mul_le_mul_iff_right₀ hc_pos
  have h1α : 1 - α ∈ Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [hset, hlaw.measureReal_eq measurableSet_Ici]
  change (ν.map ((σ₀ ^ 2 / (n : ℝ)) * ·)).real (Ici (thresholdNoncentered1D b n Δ σ₀ α)) = α
  rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Ici, hpre,
    ← measureReal_def, measureReal_congr (Ioi_ae_eq_Ici.symm),
    Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.cdf_quantile_of_noAtoms ν h1α.1 h1α.2]
  ring

/-- **`prop:separability` (Type II error)**: under `σ₀ ≠ 0`, `σ ≠ 0`, `n ≥ 1`, `α, β ∈ (0, 1)`,
the Type II error `P_{σ²}(Υ accepts H₀)` is at most `β` if and only if
`σ² ≥ σ₀² * q_{χ²_n(λ(σ₀)), 1-α} / q_{χ²_n(λ(σ)), β}`. -/
theorem prop_separability_typeII {σ₀ σ α β Δ : ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (hn : 1 ≤ n)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | ¬ testNoncentered1DReject b n Δ σ₀ α X ω} ≤ β ↔
      σ ^ 2 ≥ σ₀ ^ 2 *
        ((TauCeti.Probability.noncentralChiSquaredMeasure n
            (Real.toNNReal (noncentrality1D b n Δ σ₀))).quantile (1 - α) /
          (TauCeti.Probability.noncentralChiSquaredMeasure n
            (Real.toNNReal (noncentrality1D b n Δ σ))).quantile β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < σ ^ 2 := sq_pos_iff.mpr hσ
  have hc_pos : 0 < σ ^ 2 / (n : ℝ) := div_pos hσ_pos hn_pos
  let ν₀ := TauCeti.Probability.noncentralChiSquaredMeasure n
    (Real.toNNReal (noncentrality1D b n Δ σ₀))
  let ν := TauCeti.Probability.noncentralChiSquaredMeasure n
    (Real.toNNReal (noncentrality1D b n Δ σ))
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg n) _
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_noncentralChiSquaredMeasure hn_pos _
  have hstrict : StrictMonoOn (cdf ν) (Ici 0) :=
    TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure (Nat.cast_nonneg n)
      (Or.inl hn_pos.ne')
  have h1α : 1 - α ∈ Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hq1α_pos : 0 < ν₀.quantile (1 - α) :=
    TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos (Nat.cast_nonneg n) h1α
      (by simp [hn_pos.ne', h1α.1])
  have hx_pos : 0 < (σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α) :=
    mul_pos (div_pos (sq_pos_iff.mpr hσ₀) hσ_pos) hq1α_pos
  have hqβ_pos : 0 < ν.quantile β :=
    TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos (Nat.cast_nonneg n) hβ
      (by simp [hn_pos.ne', hβ.1])
  have hcdf_qβ : cdf ν (ν.quantile β) = β :=
    Measure.cdf_quantile_of_noAtoms ν hβ.1 hβ.2
  have hlaw := hasLaw_statNoncentered1D hX hW hΔ hσ n
  have hpre : ((σ ^ 2 / (n : ℝ)) * ·) ⁻¹' Iio (thresholdNoncentered1D b n Δ σ₀ α) =
      Iio ((σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α)) := by
    ext x
    rw [mem_preimage, mem_Iio, mem_Iio, thresholdNoncentered1D_def]
    rw [← lt_div_iff₀' hc_pos]
    have hdiv : (σ₀ ^ 2 / (n : ℝ)) * ν₀.quantile (1 - α) / (σ ^ 2 / (n : ℝ)) =
        (σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α) := by
      field_simp [hσ, hn_pos.ne']
    rw [hdiv]
  have hnot_eq : {ω | ¬ testNoncentered1DReject b n Δ σ₀ α X ω} =
      {ω | statNoncentered1D X n Δ ω < thresholdNoncentered1D b n Δ σ₀ α} := by
    ext ω
    simp [testNoncentered1DReject_iff]
  have hmeas_eq :
      P.real {ω | statNoncentered1D X n Δ ω < thresholdNoncentered1D b n Δ σ₀ α} =
        cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α)) := by
    rw [hlaw.measureReal_eq measurableSet_Iio]
    change (ν.map ((σ ^ 2 / (n : ℝ)) * ·)).real (Iio (thresholdNoncentered1D b n Δ σ₀ α)) = _
    rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Iio, hpre,
      ← measureReal_def, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  have hlhs : P.real {ω | ¬ testNoncentered1DReject b n Δ σ₀ α X ω} ≤ β ↔
      (σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α) ≤ ν.quantile β :=
    calc P.real {ω | ¬ testNoncentered1DReject b n Δ σ₀ α X ω} ≤ β
      _ ↔ cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α)) ≤ β := by rw [hnot_eq, hmeas_eq]
      _ ↔ cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α)) ≤ cdf ν (ν.quantile β) := by rw [hcdf_qβ]
      _ ↔ (σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α) ≤ ν.quantile β :=
          hstrict.le_iff_le hx_pos.le hqβ_pos.le
  rw [hlhs]
  constructor
  · intro hle
    change σ₀ ^ 2 * (ν₀.quantile (1 - α) / ν.quantile β) ≤ σ ^ 2
    rw [← mul_div_assoc, div_le_iff₀ hqβ_pos]
    have hmul := mul_le_mul_of_nonneg_right hle hσ_pos.le
    have hsimp : (σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α) * σ ^ 2 =
        σ₀ ^ 2 * ν₀.quantile (1 - α) := by
      field_simp [hσ]
    linarith [hsimp]
  · intro hge
    change σ₀ ^ 2 * (ν₀.quantile (1 - α) / ν.quantile β) ≤ σ ^ 2 at hge
    rw [← mul_div_assoc, div_le_iff₀ hqβ_pos] at hge
    rw [show (σ₀ ^ 2 / σ ^ 2) * ν₀.quantile (1 - α) =
        (σ₀ ^ 2 * ν₀.quantile (1 - α)) / σ ^ 2 by ring, div_le_iff₀ hσ_pos]
    linarith

/-- **`prop:separability` (Type II error, `≤` form)**: since `S` has no atoms for `n ≥ 1` and
`σ ≠ 0`, `P_{σ²}(S ≤ z_{1-α}) ≤ β` obeys the same necessary and sufficient condition. -/
theorem prop_separability_typeII_le {σ₀ σ α β Δ : ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ b σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (hn : 1 ≤ n)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | statNoncentered1D X n Δ ω ≤ thresholdNoncentered1D b n Δ σ₀ α} ≤ β ↔
      σ ^ 2 ≥ σ₀ ^ 2 *
        ((TauCeti.Probability.noncentralChiSquaredMeasure n
            (Real.toNNReal (noncentrality1D b n Δ σ₀))).quantile (1 - α) /
          (TauCeti.Probability.noncentralChiSquaredMeasure n
            (Real.toNNReal (noncentrality1D b n Δ σ))).quantile β) := by
  have hlaw := hasLaw_statNoncentered1D hX hW hΔ hσ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < σ ^ 2 / (n : ℝ) := div_pos (sq_pos_iff.mpr hσ) hn_pos
  let ν := TauCeti.Probability.noncentralChiSquaredMeasure n
    (Real.toNNReal (noncentrality1D b n Δ σ))
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_noncentralChiSquaredMeasure hn_pos _
  have hsing : P {ω | statNoncentered1D X n Δ ω = thresholdNoncentered1D b n Δ σ₀ α} = 0 := by
    change P ((statNoncentered1D X n Δ) ⁻¹' {thresholdNoncentered1D b n Δ σ₀ α}) = 0
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
      hlaw.map_eq, Measure.map_apply (measurable_const_mul _) (measurableSet_singleton _)]
    have hpre : ((σ ^ 2 / (n : ℝ)) * ·) ⁻¹' {thresholdNoncentered1D b n Δ σ₀ α} =
        {thresholdNoncentered1D b n Δ σ₀ α / (σ ^ 2 / (n : ℝ))} := by
      ext x
      simp [eq_div_iff hc_pos.ne', mul_comm]
    rw [hpre]
    exact measure_singleton _
  have hset_ae :
      ({ω | statNoncentered1D X n Δ ω ≤ thresholdNoncentered1D b n Δ σ₀ α} : Set Ω) =ᵐ[P]
        {ω | ¬ testNoncentered1DReject b n Δ σ₀ α X ω} := by
    have hne : ∀ᵐ ω ∂P, statNoncentered1D X n Δ ω ≠ thresholdNoncentered1D b n Δ σ₀ α :=
      ae_iff.mpr (by simpa only [not_not] using hsing)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hne] with ω hω
    rw [testNoncentered1DReject_iff, not_le]
    exact ⟨fun h ↦ lt_of_le_of_ne h hω, fun h ↦ h.le⟩
  rw [measureReal_congr hset_ae]
  exact prop_separability_typeII hX hW hΔ hσ₀ hσ hn hα hβ

end Separability

end Papers.arxiv_2307_10888
