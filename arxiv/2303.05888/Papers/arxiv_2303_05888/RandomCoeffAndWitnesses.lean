module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2303_05888.Defs
public import Papers.arxiv_2303_05888.Duality
public import Papers.arxiv_2303_05888.RumAndDivergence
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gumbel.Max
import TauCeti.Probability.Distributions.Gumbel.Moments
import TauCeti.Probability.Distributions.Gumbel.PDF

/-!
# Distributionally Robust Random Coefficient Model and Non-Vacuity Witnesses

This module formalizes Section 4.2 (Eq. (30)) of *A Distributionally Robust Random
Utility Model* (`arXiv:2303.05888v1`) inside `Papers.arxiv_2303_05888`, together with concrete
end-to-end non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` under the standard i.i.d. Gumbel
nominal law and Kullback–Leibler divergence.

## Main declarations

* **Random coefficient model & iterated expectation (Sec. 4.2)**:
  `rcmInnerSurplus`, `rcmExpNorm`, `rcm_iterated_expectation`.
* **KL-robust random coefficient duality (Sec. 4.2, Eq. (30))**:
  `rcmKlPhi`, `isPhiDivGen_rcmKlPhi`, `phiConj_rcmKlPhi`, `rcmDroSurplus`, `rcmConj`,
  `rcmDroSurplus_kl_eq_iInf`, `robust_rcm_kl_dual`.
* **Concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `witness_isRumNominal_mnl`, `witness_kl_mgf_finite_above_one`,
  `witness_droSurplus_finite_and_bounded`.

## Source correspondence

Compiled source `Robust_RUM_March_2023_copy.tex`
(`arXiv:2303.05888v1`):
* Sec. 4.2 (Eq. (30)): random coefficient specification `ε = Z e + T η`,
  iterated expectation `W(u) = E_{F_e}[T log(∑_j exp((u_j + (Z e)_j)/T)) + T γ]`,
  and KL dual program for `-W^{(DRO)*}(p)`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2303_05888/Errata.lean`:
* Eq. (30) (Sec. 4.2) omits the `1 / λ` exponent inside `‖e^{u + Z e}‖_{T⁻¹}^{1 / λ}`
  and the additive `T γ` constant from `E_η[max_j η_j] = γ`; `robust_rcm_kl_dual` establishes
  the exact dual identity.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05888

/-! ### Section 4.2: Random Coefficient Model and Iterated Expectation -/

section RandomCoefficientSetup

/-- Conditional MNL social surplus given random coefficients `e`:
`W(u + Z e) = T log(∑_{j=0}^J exp((u_j + (Z e)_j) / T)) + T γ`. -/
def rcmInnerSurplus {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) : ℝ :=
  T * Real.log (∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) +
    T * Real.eulerMascheroniConstant

/-- Definitional unfolding of `rcmInnerSurplus`. -/
theorem rcmInnerSurplus_def {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    rcmInnerSurplus T Z u = fun e ↦
      T * Real.log (∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) +
        T * Real.eulerMascheroniConstant := by rfl

/-- Evaluation of `rcmInnerSurplus`. -/
@[simp] theorem rcmInnerSurplus_apply {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) :
    rcmInnerSurplus T Z u e =
      T * Real.log (∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) +
        T * Real.eulerMascheroniConstant := by rfl

/-- Exponential `T⁻¹`-norm `‖e^{u + Z e}‖_{T⁻¹} = (∑_{j=0}^J exp((u_j + (Z e)_j) / T))^T`. -/
def rcmExpNorm {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) ^ T

/-- Definitional unfolding of `rcmExpNorm`. -/
theorem rcmExpNorm_def {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    rcmExpNorm T Z u = fun e ↦ (∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) ^ T := by rfl

/-- Evaluation of `rcmExpNorm`. -/
@[simp] theorem rcmExpNorm_apply {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) :
    rcmExpNorm T Z u e = (∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) ^ T := by rfl

/-- `rcmExpNorm T Z u e` is strictly positive for all parameters. -/
theorem rcmExpNorm_pos {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) :
    0 < rcmExpNorm T Z u e := by
  rw [rcmExpNorm_apply]
  exact Real.rpow_pos_of_pos (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty) T

/-- Logarithmic relation `rcmInnerSurplus T Z u e = log (rcmExpNorm T Z u e) + T * γ`. -/
theorem rcmInnerSurplus_eq_log_rcmExpNorm {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) :
    rcmInnerSurplus T Z u e = Real.log (rcmExpNorm T Z u e) + T * Real.eulerMascheroniConstant := by
  have hS : 0 < ∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [rcmInnerSurplus_apply, rcmExpNorm_apply, Real.log_rpow hS T]

private lemma continuous_toLp_fin (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm.continuous

private lemma isProbabilityMeasure_gumbelPi (J : ℕ) :
    IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (J + 1) ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)) := by
  have _ : IsProbabilityMeasure (gumbelMeasure 0 1) :=
    isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  exact ⟨by rw [Measure.map_apply (continuous_toLp_fin (J + 1)).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma measurePreserving_eval_gumbel (n : ℕ) (j : Fin n) :
    MeasurePreserving (Function.eval j)
      (Measure.pi fun _ : Fin n ↦ gumbelMeasure 0 1) (gumbelMeasure 0 1) := by
  have hinst : IsProbabilityMeasure (gumbelMeasure 0 1) :=
    isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  exact measurePreserving_eval (fun _ : Fin n ↦ gumbelMeasure 0 1) j

private lemma integrable_coord_gumbelPi (J : ℕ) (j : Fin (J + 1)) :
    Integrable (fun η : EuclideanSpace ℝ (Fin (J + 1)) ↦ η j)
      ((Measure.pi fun _ : Fin (J + 1) ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)) := by
  have hinst : IsProbabilityMeasure (gumbelMeasure 0 1) :=
    isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hemp := measurePreserving_eval_gumbel (J + 1) j
  have hid : Integrable id (gumbelMeasure 0 1) := (memLp_id_gumbelMeasure 0 1 1).integrable le_rfl
  exact (integrable_map_measure (PiLp.continuous_apply 2 _ j).aestronglyMeasurable
    (continuous_toLp_fin (J + 1)).aemeasurable).2
    ((hemp.integrable_comp hid.aestronglyMeasurable).2 hid)

private lemma surplusKernel_shift_smul {J : ℕ} {T : ℝ} (hT : 0 < T)
    (u z η : EuclideanSpace ℝ (Fin (J + 1))) :
    surplusKernel u (z + T • η) = T * surplusKernel (T⁻¹ • (u + z)) η := by
  have hterm : ∀ j : Fin (J + 1), u j + (z + T • η) j = T * ((T⁻¹ • (u + z)) j + η j) := fun j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hT.ne']; ring
  simp_rw [surplusKernel_def, hterm]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro j _
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun l : Fin (J + 1) ↦ (T⁻¹ • (u + z)) l + η l) (Finset.mem_univ j)) hT.le
  · rw [← le_div_iff₀' hT, Finset.sup'_le_iff]; intro j _; rw [le_div_iff₀' hT]
    exact Finset.le_sup' (fun l : Fin (J + 1) ↦ T * ((T⁻¹ • (u + z)) l + η l)) (Finset.mem_univ j)

/-- **Iterated expectation for the random coefficient model (Sec. 4.2)**:
when `ε = Z e + T η` with `e ~ F_e` independent of `η ~ Gumbel(0, 1)^{J+1}` (`T > 0`),
`W(u) = E_{F_e}[T log(∑_j exp((u_j + (Z e)_j)/T)) + T γ]`. -/
theorem rcm_iterated_expectation {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    let F_η : Measure (EuclideanSpace ℝ (Fin (J + 1))) :=
      (Measure.pi fun _ : Fin (J + 1) ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)
    let F_joint : Measure (EuclideanSpace ℝ (Fin (J + 1))) :=
      (F_e.prod F_η).map (fun p ↦ Z p.1 + T • p.2)
    rumSurplus F_joint u = ∫ e, rcmInnerSurplus T Z u e ∂F_e := by
  intro F_η F_joint
  have _ : IsProbabilityMeasure F_η := isProbabilityMeasure_gumbelPi J
  have hmap_cont : Continuous
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (J + 1)) ↦ Z p.1 + T • p.2) :=
    (Z.continuous_of_finiteDimensional.comp continuous_fst).add
      ((continuous_id.const_smul T).comp continuous_snd)
  have hjoint_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (J + 1)) ↦
        surplusKernel u (Z p.1 + T • p.2)) (F_e.prod F_η) := by
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (J + 1)) ↦
          ∑ j : Fin (J + 1), (|u j| + ‖Z p.1‖ + T * |p.2 j|)) (F_e.prod F_η) :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((integrable_const _).add (he_int.comp_fst F_η)).add
          (((integrable_coord_gumbelPi J j).abs.const_mul T).comp_snd F_e)
    refine hdom.mono' ((continuous_surplusKernel_right u).comp hmap_cont).aestronglyMeasurable ?_
    filter_upwards with p; rw [Real.norm_eq_abs, abs_le]
    have hge : -(∑ j : Fin (J + 1), (|u j| + ‖Z p.1‖ + T * |p.2 j|)) ≤
        u 0 + (Z p.1 + T • p.2) 0 := by
      have h0 : |u 0| + ‖Z p.1‖ + T * |p.2 0| ≤
          ∑ j : Fin (J + 1), (|u j| + ‖Z p.1‖ + T * |p.2 j|) :=
        Finset.single_le_sum (f := fun j : Fin (J + 1) ↦ |u j| + ‖Z p.1‖ + T * |p.2 j|)
          (fun j _ ↦ by positivity) (Finset.mem_univ (0 : Fin (J + 1)))
      have hZ0 : |Z p.1 0| ≤ ‖Z p.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z p.1) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [neg_abs_le (u 0), neg_abs_le (Z p.1 0),
        mul_le_mul_of_nonneg_left (neg_abs_le (p.2 0)) hT.le]
    refine ⟨hge.trans (le_surplusKernel u (Z p.1 + T • p.2) 0), ?_⟩
    rw [surplusKernel_le_iff]; intro j
    have hj : |u j| + ‖Z p.1‖ + T * |p.2 j| ≤
        ∑ l : Fin (J + 1), (|u l| + ‖Z p.1‖ + T * |p.2 l|) :=
      Finset.single_le_sum (f := fun l : Fin (J + 1) ↦ |u l| + ‖Z p.1‖ + T * |p.2 l|)
        (fun l _ ↦ by positivity) (Finset.mem_univ j)
    have hZj : |Z p.1 j| ≤ ‖Z p.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z p.1) j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [le_abs_self (u j), le_abs_self (Z p.1 j),
      mul_le_mul_of_nonneg_left (le_abs_self (p.2 j)) hT.le]
  rw [rumSurplus_apply,
    integral_map hmap_cont.aemeasurable (continuous_surplusKernel_right u).aestronglyMeasurable,
    integral_prod _ hjoint_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
  simp_rw [surplusKernel_shift_smul hT u (Z e)]
  rw [integral_const_mul, ← rumSurplus_apply, rumSurplus_gumbel_eq_mnlSurplus zero_lt_one,
    mnlSurplus_def, rcmInnerSurplus_apply, mul_add, one_mul, one_mul]
  refine congrArg (· + T * Real.eulerMascheroniConstant)
    (congrArg (T * ·) (congrArg Real.log (Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_)))
  refine congrArg Real.exp ?_
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, div_one]; field_simp [hT.ne']

end RandomCoefficientSetup

/-! ### KL Divergence Generator, RCM DRO Surplus, and KL Dual -/

section RandomCoefficientKLDuality

/-- Normalized Kullback–Leibler divergence generator `φ(t) = t log t - t + 1` for `t ≥ 0`
(and `⊤` for `t < 0`), belonging to `IsPhiDivGen` with smooth conjugate `φ*(s) = exp s - 1`. -/
def rcmKlPhi (t : ℝ) : EReal :=
  if 0 ≤ t then ((t * Real.log t - t + 1 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `rcmKlPhi`. -/
theorem rcmKlPhi_def (t : ℝ) :
    rcmKlPhi t = if 0 ≤ t then ((t * Real.log t - t + 1 : ℝ) : EReal) else ⊤ := by rfl

/-- Evaluation of `rcmKlPhi` at nonnegative arguments. -/
@[simp] theorem rcmKlPhi_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    rcmKlPhi t = ((t * Real.log t - t + 1 : ℝ) : EReal) := by rw [rcmKlPhi_def, ite_eq_left ht]

/-- Evaluation of `rcmKlPhi` at negative arguments. -/
@[simp] theorem rcmKlPhi_of_neg {t : ℝ} (ht : t < 0) : rcmKlPhi t = ⊤ := by
  rw [rcmKlPhi_def, ite_eq_right (not_le.mpr ht)]

/-- `rcmKlPhi 1 = 0`. -/
theorem rcmKlPhi_one : rcmKlPhi 1 = 0 := by simp

/-- `rcmKlPhi 0 = 1`. -/
theorem rcmKlPhi_zero : rcmKlPhi 0 = 1 := by simp

private lemma real_sub_one_le_mul_log {r : ℝ} (hr : 0 < r) : r - 1 ≤ r * Real.log r := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hr.le
  have hmul : r * (1 - r⁻¹) = r - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hr.ne']
  linarith

private lemma kl_real_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * Real.log t - t + 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · linarith [real_sub_one_le_mul_log ht_pos]

/-- `rcmKlPhi` belongs to the class `Φ` (`IsPhiDivGen`) of $\phi$-divergence generators. -/
theorem isPhiDivGen_rcmKlPhi : IsPhiDivGen rcmKlPhi where
  convex_epigraph := by
    intro p hp q hq a b ha hb hab; simp only [mem_ofPred_eq] at hp hq ⊢
    have hp0 : 0 ≤ p.1 := by
      by_contra! hlt; rw [rcmKlPhi_of_neg hlt, top_le_iff] at hp; exact EReal.coe_ne_top _ hp
    have hq0 : 0 ≤ q.1 := by
      by_contra! hlt; rw [rcmKlPhi_of_neg hlt, top_le_iff] at hq; exact EReal.coe_ne_top _ hq
    rw [rcmKlPhi_of_nonneg hp0, EReal.coe_le_coe_iff] at hp
    rw [rcmKlPhi_of_nonneg hq0, EReal.coe_le_coe_iff] at hq
    have hab0 : 0 ≤ (a • p + b • q).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
    rw [rcmKlPhi_of_nonneg hab0, EReal.coe_le_coe_iff]
    have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hp0) (Set.mem_Ici.mpr hq0) ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconv ⊢
    nlinarith
  closed_lsc := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    induction y using EReal.rec with
    | bot =>
      have hempty : rcmKlPhi ⁻¹' Set.Iic ⊥ = ∅ := by
        ext t; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        rcases le_or_gt 0 t with ht | ht
        · rw [rcmKlPhi_of_nonneg ht]; exact EReal.coe_ne_bot _
        · rw [rcmKlPhi_of_neg ht]; exact top_ne_bot
      rw [hempty]; exact isClosed_empty
    | top =>
      have huniv : rcmKlPhi ⁻¹' Set.Iic ⊤ = Set.univ := by ext t; simp
      rw [huniv]; exact isClosed_univ
    | coe r =>
      have heq : rcmKlPhi ⁻¹' Set.Iic (r : EReal) =
          Set.Ici 0 ∩ { t : ℝ | t * Real.log t - t + 1 ≤ r } := by
        ext t; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Ici, Set.mem_ofPred_eq]
        rcases le_or_gt 0 t with ht | ht
        · rw [rcmKlPhi_of_nonneg ht, EReal.coe_le_coe_iff]; exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
        · rw [rcmKlPhi_of_neg ht]; simp [not_le.mpr ht]
      rw [heq]; exact isClosed_Ici.inter
        (isClosed_le ((Real.continuous_mul_log.sub continuous_id).add continuous_const)
          continuous_const)
  nonneg t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [rcmKlPhi_of_nonneg ht]; exact EReal.coe_nonneg.mpr (kl_real_nonneg ht)
    · rw [rcmKlPhi_of_neg ht]; exact le_top
  map_one := rcmKlPhi_one
  dom_nonneg _ ht := rcmKlPhi_of_neg ht
  one_mem_interior_dom := by
    have hdom : { t : ℝ | rcmKlPhi t ≠ ⊤ } = Set.Ici 0 := by
      ext t; simp only [Set.mem_ofPred_eq, mem_Ici]
      rcases le_or_gt 0 t with ht | ht
      · rw [rcmKlPhi_of_nonneg ht]; exact ⟨fun _ ↦ ht, fun _ ↦ EReal.coe_ne_top _⟩
      · rw [rcmKlPhi_of_neg ht]; simp [not_le.mpr ht]
    rw [hdom, interior_Ici]; exact zero_lt_one
  finite_at_zero := by rw [rcmKlPhi_zero]; exact EReal.coe_ne_top 1

/-- Convex conjugate `(rcmKlPhi)*(s) = exp s - 1`. -/
theorem phiConj_rcmKlPhi (s : ℝ) : phiConj rcmKlPhi s = ((Real.exp s - 1 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [phiConj_apply]; refine iSup_le fun t ↦ ?_
    rcases le_or_gt 0 t with ht | ht
    · rw [rcmKlPhi_of_nonneg ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp; linarith [Real.add_one_le_exp s, Real.exp_pos s]
      · set r : ℝ := t / Real.exp s
        have hr_pos : 0 < r := div_pos ht_pos (Real.exp_pos _)
        have ht_eq : t = r * Real.exp s := (div_mul_cancel₀ t (Real.exp_pos _).ne').symm
        have h1 := real_sub_one_le_mul_log hr_pos
        conv_lhs => rw [ht_eq, Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        have hid : r * Real.exp s * s - (r * Real.exp s * (Real.log r + s) - r * Real.exp s + 1) =
            Real.exp s * (r - r * Real.log r) - 1 := by ring
        rw [hid]; nlinarith [Real.exp_pos s]
    · rw [rcmKlPhi_of_neg ht]; simp
  · rw [phiConj_apply]; refine le_iSup_of_le (Real.exp s) ?_
    rw [rcmKlPhi_of_nonneg (Real.exp_pos s).le, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.log_exp]
    ring_nf; exact le_rfl

/-- Distributionally robust random-coefficient social surplus `W^{DRO}(u)` over
`G_e ≪ F_e` with `D_φ(G_e ‖ F_e) ≤ ρ` (Sec. 4.2). -/
def rcmDroSurplus {k J : ℕ} (φ : ℝ → EReal) (F_e : Measure (EuclideanSpace ℝ (Fin k))) (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1))) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : EReal :=
  ⨆ G_e ∈ { G_e : Measure (EuclideanSpace ℝ (Fin k)) |
      IsProbabilityMeasure G_e ∧ G_e ≪ F_e ∧
      phiDivergence φ G_e F_e ≤ ENNReal.ofReal ρ ∧ Integrable (rcmInnerSurplus T Z 0) G_e },
    ((∫ e, rcmInnerSurplus T Z u e ∂G_e : ℝ) : EReal)

/-- Definitional unfolding of `rcmDroSurplus`. -/
theorem rcmDroSurplus_def {k J : ℕ} (φ : ℝ → EReal) (F_e : Measure (EuclideanSpace ℝ (Fin k)))
    (T : ℝ) (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1))) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    rcmDroSurplus φ F_e T Z ρ u =
      ⨆ G_e ∈ { G_e : Measure (EuclideanSpace ℝ (Fin k)) |
          IsProbabilityMeasure G_e ∧ G_e ≪ F_e ∧
          phiDivergence φ G_e F_e ≤ ENNReal.ofReal ρ ∧ Integrable (rcmInnerSurplus T Z 0) G_e },
        ((∫ e, rcmInnerSurplus T Z u e ∂G_e : ℝ) : EReal) := by rfl

/-- Fenchel conjugate `W^{(DRO)*}(p)` of the KL-robust random-coefficient surplus over normalized
utilities `u = embedU J v ∈ U`. -/
def rcmConj {k J : ℕ} (F_e : Measure (EuclideanSpace ℝ (Fin k))) (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1))) (ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin J)) : EReal :=
  ⨆ v : EuclideanSpace ℝ (Fin J),
    ((⟪v, p⟫_ℝ : ℝ) : EReal) - rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v)

/-- Definitional unfolding of `rcmConj`. -/
theorem rcmConj_def {k J : ℕ} (F_e : Measure (EuclideanSpace ℝ (Fin k))) (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1))) (ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin J)) :
    rcmConj F_e T Z ρ p =
      ⨆ v : EuclideanSpace ℝ (Fin J),
        ((⟪v, p⟫_ℝ : ℝ) : EReal) - rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v) := by rfl

private lemma continuous_rcmInnerSurplus {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) : Continuous (rcmInnerSurplus T Z u) := by
  have _ := Z.continuous_of_finiteDimensional
  have hS_cont : Continuous (fun e : EuclideanSpace ℝ (Fin k) ↦
      ∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T)) := by fun_prop
  have hS_pos : ∀ e, 0 < ∑ j : Fin (J + 1), Real.exp ((u j + Z e j) / T) := fun _ ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact (continuous_const.mul (hS_cont.log fun e ↦ (hS_pos e).ne')).add continuous_const

private lemma abs_rcmInnerSurplus_sub_le {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (u v : EuclideanSpace ℝ (Fin (J + 1))) (e : EuclideanSpace ℝ (Fin k)) :
    |rcmInnerSurplus T Z u e - rcmInnerSurplus T Z v e| ≤ ‖u - v‖ := by
  have hpt : ∀ x y : EuclideanSpace ℝ (Fin (J + 1)),
      rcmInnerSurplus T Z x e - rcmInnerSurplus T Z y e ≤ ‖x - y‖ := by
    intro x y
    let Sx := ∑ j : Fin (J + 1), Real.exp ((x j + Z e j) / T)
    let Sy := ∑ j : Fin (J + 1), Real.exp ((y j + Z e j) / T)
    have hSx : 0 < Sx := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hSy : 0 < Sy := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hsum : Sx ≤ Real.exp (‖x - y‖ / T) * Sy := by
      dsimp [Sx, Sy]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Real.exp_add, ← add_div]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hT.le)
      have hnorm : |x j - y j| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
      linarith [(abs_le.mp hnorm).2]
    have hlog := Real.log_le_log hSx hsum
    rw [Real.log_mul (Real.exp_pos _).ne' hSy.ne', Real.log_exp] at hlog
    simp only [rcmInnerSurplus_apply]
    have hmul := mul_le_mul_of_nonneg_left hlog hT.le
    rw [mul_add, mul_div_cancel₀ _ hT.ne'] at hmul; linarith
  rw [abs_le]; refine ⟨?_, hpt u v⟩
  have := hpt v u; rw [norm_sub_rev] at this; linarith

private lemma integrable_rcmInnerSurplus_iff_zero {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (G_e : Measure (EuclideanSpace ℝ (Fin k))) [IsFiniteMeasure G_e]
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Integrable (rcmInnerSurplus T Z u) G_e ↔ Integrable (rcmInnerSurplus T Z 0) G_e := by
  have hiff : ∀ x y : EuclideanSpace ℝ (Fin (J + 1)),
      Integrable (rcmInnerSurplus T Z x) G_e → Integrable (rcmInnerSurplus T Z y) G_e := by
    intro x y hx
    have hdiff : Integrable (fun e ↦ rcmInnerSurplus T Z y e - rcmInnerSurplus T Z x e) G_e := by
      refine (integrable_const ‖y - x‖).mono'
        ((continuous_rcmInnerSurplus T Z y).sub
          (continuous_rcmInnerSurplus T Z x)).aestronglyMeasurable ?_
      filter_upwards with e; rw [Real.norm_eq_abs]; exact abs_rcmInnerSurplus_sub_le hT Z y x e
    have hsum := hdiff.add hx
    rwa [show ((fun e ↦ rcmInnerSurplus T Z y e - rcmInnerSurplus T Z x e) +
        rcmInnerSurplus T Z x) = rcmInnerSurplus T Z y from
      funext fun e ↦ sub_add_cancel _ _] at hsum
  exact ⟨hiff u 0, hiff 0 u⟩

private lemma integrable_rcmInnerSurplus_of_norm {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsFiniteMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Integrable (rcmInnerSurplus T Z u) F_e := by
  rw [integrable_rcmInnerSurplus_iff_zero hT Z F_e u]
  let C : ℝ := T * Real.log (J + 1 : ℝ) + T * |Real.eulerMascheroniConstant|
  refine ((integrable_const C).add he_int).mono'
    (continuous_rcmInnerSurplus T Z 0).aestronglyMeasurable ?_
  filter_upwards with e; rw [Real.norm_eq_abs, abs_le]
  let S : ℝ := ∑ j : Fin (J + 1), Real.exp ((0 + Z e j) / T)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ0 : |Z e 0| ≤ ‖Z e‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z e) 0
  have hS_lb : Real.exp (-‖Z e‖ / T) ≤ S :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by have := (abs_le.mp hZ0).1; linarith) hT.le)).trans
      (Finset.single_le_sum (f := fun j : Fin (J + 1) ↦ Real.exp ((0 + Z e j) / T))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (J + 1))))
  have hS_ub : S ≤ (J + 1 : ℝ) * Real.exp (‖Z e‖ / T) := by
    calc S ≤ ∑ _ : Fin (J + 1), Real.exp (‖Z e‖ / T) := Finset.sum_le_sum fun j _ ↦ by
          have hZj : |Z e j| ≤ ‖Z e‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z e) j
          exact Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hZj).2]) hT.le)
      _ = (J + 1 : ℝ) * Real.exp (‖Z e‖ / T) := by simp
  have hlog_lb : -‖Z e‖ / T ≤ Real.log S := by
    have h := Real.log_le_log (Real.exp_pos _) hS_lb; rwa [Real.log_exp] at h
  have hJ_pos : (0 : ℝ) < (J + 1 : ℝ) := by positivity
  have hlog_ub : Real.log S ≤ Real.log (J + 1 : ℝ) + ‖Z e‖ / T := by
    have h := Real.log_le_log hS_pos hS_ub
    rwa [Real.log_mul hJ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have hmul_lb := mul_le_mul_of_nonneg_left hlog_lb hT.le
  have hmul_ub := mul_le_mul_of_nonneg_left hlog_ub hT.le
  rw [mul_div_cancel₀ _ hT.ne'] at hmul_lb; rw [mul_add, mul_div_cancel₀ _ hT.ne'] at hmul_ub
  have hlogJ_nn : 0 ≤ Real.log (J + 1 : ℝ) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
  simp only [rcmInnerSurplus_apply]; dsimp [C]
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hT.le hlogJ_nn,
      mul_le_mul_of_nonneg_left (neg_abs_le Real.eulerMascheroniConstant) hT.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self Real.eulerMascheroniConstant) hT.le]

private lemma rcm_rnDeriv_props {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    {F_e G_e : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure F_e] [IsProbabilityMeasure G_e] (hG_ac : G_e ≪ F_e)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (hG0 : Integrable (rcmInnerSurplus T Z 0) G_e) :
    let L : EuclideanSpace ℝ (Fin k) → ℝ := fun e ↦ (G_e.rnDeriv F_e e).toReal
    Measurable L ∧ (∀ e, 0 ≤ L e) ∧ Integrable L F_e ∧ ∫ e, L e ∂F_e = 1 ∧
      Integrable (fun e ↦ L e * rcmInnerSurplus T Z u e) F_e ∧
      ∫ e, rcmInnerSurplus T Z u e ∂G_e = ∫ e, L e * rcmInnerSurplus T Z u e ∂F_e := by
  intro L
  have hld : G_e.HaveLebesgueDecomposition F_e :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hL_meas : Measurable L := (G_e.measurable_rnDeriv F_e).ennreal_toReal
  have hL_nn : ∀ e, 0 ≤ L e := fun _ ↦ ENNReal.toReal_nonneg
  have hae : (fun e ↦ ENNReal.ofReal (L e)) =ᵐ[F_e] G_e.rnDeriv F_e := by
    filter_upwards [G_e.rnDeriv_ne_top F_e] with e he using ENNReal.ofReal_toReal he
  have hlint_one : ∫⁻ e, ENNReal.ofReal (L e) ∂F_e = 1 := by
    rw [lintegral_congr_ae hae, @Measure.lintegral_rnDeriv _ _ G_e F_e hld hG_ac, measure_univ]
  have hL_int : Integrable L F_e := ⟨hL_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hL_nn), hlint_one]
    exact ENNReal.one_lt_top⟩
  have hL_mean : ∫ e, L e ∂F_e = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hL_int (Filter.Eventually.of_forall hL_nn)
    rw [hlint_one] at h
    simpa [ENNReal.toReal_ofReal (integral_nonneg hL_nn)] using congrArg ENNReal.toReal h
  have hwd : F_e.withDensity (G_e.rnDeriv F_e) = G_e :=
    @Measure.withDensity_rnDeriv_eq _ _ G_e F_e hld hG_ac
  have hLH_int : Integrable (fun e ↦ L e * rcmInnerSurplus T Z u e) F_e := by
    have h1 : Integrable (rcmInnerSurplus T Z u) (F_e.withDensity (G_e.rnDeriv F_e)) := by
      rw [hwd]; exact (integrable_rcmInnerSurplus_iff_zero hT Z G_e u).2 hG0
    rw [integrable_withDensity_iff_integrable_smul' (G_e.measurable_rnDeriv F_e)
      (G_e.rnDeriv_lt_top F_e)] at h1; simpa [L, smul_eq_mul] using h1
  have hLH_eq : ∫ e, rcmInnerSurplus T Z u e ∂G_e = ∫ e, L e * rcmInnerSurplus T Z u e ∂F_e := by
    have hlhs : ∫ e, rcmInnerSurplus T Z u e ∂G_e =
        ∫ e, rcmInnerSurplus T Z u e ∂(F_e.withDensity (G_e.rnDeriv F_e)) := by rw [hwd]
    rw [hlhs, integral_withDensity_eq_integral_toReal_smul (G_e.measurable_rnDeriv F_e)
      (G_e.rnDeriv_lt_top F_e) (rcmInnerSurplus T Z u)]; simp [L, smul_eq_mul]
  exact ⟨hL_meas, hL_nn, hL_int, hL_mean, hLH_int, hLH_eq⟩

private lemma rcm_weak_duality {k J : ℕ} {T ρ lam : ℝ} (hT : 0 < T) (hρ : 0 ≤ ρ) (hlam : 0 < lam)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hint : Integrable (fun e ↦ (rcmExpNorm T Z u e) ^ (1 / lam)) F_e) :
    rcmDroSurplus rcmKlPhi F_e T Z ρ u ≤
      ((lam * ρ + lam * Real.log (∫ e, (rcmExpNorm T Z u e) ^ (1 / lam) ∂F_e) +
        T * Real.eulerMascheroniConstant : ℝ) : EReal) := by
  let H : EuclideanSpace ℝ (Fin k) → ℝ := rcmInnerSurplus T Z u
  let M : ℝ := ∫ e, (rcmExpNorm T Z u e) ^ (1 / lam) ∂F_e
  have hM_pos : 0 < M := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun e ↦ (Real.rpow_pos_of_pos (rcmExpNorm_pos T Z u e) _).le)
      hint]
    have hsupp : Function.support (fun e ↦ (rcmExpNorm T Z u e) ^ (1 / lam)) = Set.univ := by
      ext e; simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (Real.rpow_pos_of_pos (rcmExpNorm_pos T Z u e) _).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  let mu : ℝ := lam * Real.log M + T * Real.eulerMascheroniConstant
  rw [rcmDroSurplus_def]; refine iSup₂_le fun G_e hG ↦ ?_
  rcases hG with ⟨hG_prob, hG_ac, hG_div, hG0⟩
  obtain ⟨hL_meas, hL_nn, hL_int, hL_mean, hLH_int, hLH_eq⟩ :=
    @rcm_rnDeriv_props k J T hT Z F_e G_e ‹_› hG_prob hG_ac u hG0
  let L : EuclideanSpace ℝ (Fin k) → ℝ := fun e ↦ (G_e.rnDeriv F_e e).toReal
  rw [EReal.coe_le_coe_iff, phiDivergence_of_ac rcmKlPhi hG_ac] at *
  have hkl_lint : ∫⁻ e, ENNReal.ofReal (L e * Real.log (L e) - L e + 1) ∂F_e ≤
      ENNReal.ofReal ρ := by
    have hcongr : (fun e ↦ ENNReal.ofReal (L e * Real.log (L e) - L e + 1)) =
        fun e ↦ erealToENNReal (rcmKlPhi (L e)) := funext fun e ↦ by
      rw [rcmKlPhi_of_nonneg (hL_nn e), erealToENNReal_coe]
    rwa [hcongr]
  have hkl_int : Integrable (fun e ↦ L e * Real.log (L e) - L e + 1) F_e :=
    ⟨(((hL_meas.mul (Real.measurable_log.comp hL_meas)).sub hL_meas).add
      measurable_const).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun e ↦ kl_real_nonneg (hL_nn e))]
      exact hkl_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hkl_le : ∫ e, L e * Real.log (L e) - L e + 1 ∂F_e ≤ ρ := by
    have h := ofReal_integral_eq_lintegral_ofReal hkl_int
      (Filter.Eventually.of_forall fun e ↦ kl_real_nonneg (hL_nn e))
    exact (ENNReal.ofReal_le_ofReal_iff hρ).mp (h.symm ▸ hkl_lint)
  have hexp_eq : ∀ e, Real.exp ((H e - mu) / lam) = (rcmExpNorm T Z u e) ^ (1 / lam) / M := by
    intro e; dsimp [H, mu]; rw [rcmInnerSurplus_eq_log_rcmExpNorm]
    have harg : (Real.log (rcmExpNorm T Z u e) + T * Real.eulerMascheroniConstant -
        (lam * Real.log M + T * Real.eulerMascheroniConstant)) / lam =
        Real.log (rcmExpNorm T Z u e) * (1 / lam) - Real.log M := by field_simp [hlam.ne']; ring
    rw [harg, Real.exp_sub, Real.rpow_def_of_pos (rcmExpNorm_pos T Z u e), Real.exp_log hM_pos]
  have hexp_int : Integrable (fun e ↦ Real.exp ((H e - mu) / lam) - 1) F_e := by
    simp_rw [hexp_eq]; exact (hint.div_const M).sub (integrable_const 1)
  have hexp_mean : ∫ e, (Real.exp ((H e - mu) / lam) - 1) ∂F_e = 0 := by
    simp_rw [hexp_eq]; rw [integral_sub (hint.div_const M) (integrable_const 1), integral_div,
      integral_const (1 : ℝ)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    exact sub_eq_zero.mpr (div_self hM_pos.ne')
  have hyoung : ∀ e, L e * H e - mu * L e ≤
      lam * (L e * Real.log (L e) - L e + 1) + lam * (Real.exp ((H e - mu) / lam) - 1) := by
    intro e
    have hle := le_iSup (fun x : ℝ ↦ ((x * ((H e - mu) / lam) : ℝ) : EReal) - rcmKlPhi x) (L e)
    rw [← phiConj_apply, phiConj_rcmKlPhi, rcmKlPhi_of_nonneg (hL_nn e), ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hlam.le
    have hcancel : lam * (L e * ((H e - mu) / lam)) = L e * (H e - mu) := by field_simp [hlam.ne']
    linarith
  have hint_mono := integral_mono (hLH_int.sub (hL_int.const_mul mu))
    ((hkl_int.const_mul lam).add (hexp_int.const_mul lam)) hyoung
  simp only [Pi.sub_apply, Pi.add_apply] at hint_mono
  rw [integral_sub hLH_int (hL_int.const_mul mu), integral_const_mul, hL_mean, ← hLH_eq,
    integral_add (hkl_int.const_mul lam) (hexp_int.const_mul lam), integral_const_mul,
    integral_const_mul, hexp_mean, mul_zero, add_zero] at hint_mono
  dsimp [mu] at hint_mono; nlinarith [mul_le_mul_of_nonneg_left hkl_le hlam.le]

private def rcmSepSet {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { q : ℝ × ℝ × ℝ | ∃ L : EuclideanSpace ℝ (Fin k) → ℝ,
      Measurable L ∧ (∀ e, 0 ≤ L e) ∧
      Integrable L F_e ∧ Integrable (fun e ↦ L e * Real.log (L e) - L e + 1) F_e ∧
      Integrable (fun e ↦ L e * rcmInnerSurplus T Z u e) F_e ∧
      ∫ e, L e ∂F_e = q.1 ∧ ∫ e, (L e * Real.log (L e) - L e + 1) ∂F_e ≤ q.2.1 ∧
      W_opt - q.2.2 ≤ ∫ e, L e * rcmInnerSurplus T Z u e ∂F_e }

private lemma convex_rcmSepSet {k J : ℕ} (T : ℝ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k)))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ) : Convex ℝ (rcmSepSet T Z F_e u W_opt) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases hq₁ with ⟨L₁, hL₁m, hL₁nn, hL₁i, hφ₁i, hH₁i, ha₁, hb₁, hc₁⟩
  rcases hq₂ with ⟨L₂, hL₂m, hL₂nn, hL₂i, hφ₂i, hH₂i, ha₂, hb₂, hc₂⟩
  let L : EuclideanSpace ℝ (Fin k) → ℝ := fun e ↦ a * L₁ e + b * L₂ e
  have hLm : Measurable L := (measurable_const.mul hL₁m).add (measurable_const.mul hL₂m)
  have hLnn : ∀ e, 0 ≤ L e := fun e ↦ add_nonneg (mul_nonneg ha (hL₁nn e)) (mul_nonneg hb (hL₂nn e))
  have hconv_pt : ∀ e, L e * Real.log (L e) - L e + 1 ≤
      a * (L₁ e * Real.log (L₁ e) - L₁ e + 1) +
        b * (L₂ e * Real.log (L₂ e) - L₂ e + 1) := fun e ↦ by
    have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hL₁nn e))
      (Set.mem_Ici.mpr (hL₂nn e)) ha hb hab
    simp only [smul_eq_mul] at hconv; dsimp [L]; nlinarith
  have hφi : Integrable (fun e ↦ L e * Real.log (L e) - L e + 1) F_e := by
    refine ((hφ₁i.const_mul a).add (hφ₂i.const_mul b)).mono'
      (((hLm.mul (Real.measurable_log.comp hLm)).sub hLm).add
        measurable_const).aestronglyMeasurable ?_
    filter_upwards with e; rw [Real.norm_of_nonneg (kl_real_nonneg (hLnn e))]; exact hconv_pt e
  have hLH_eq : (fun e ↦ L e * rcmInnerSurplus T Z u e) =
      fun e ↦ a * (L₁ e * rcmInnerSurplus T Z u e) + b * (L₂ e * rcmInnerSurplus T Z u e) :=
    funext fun e ↦ by dsimp [L]; ring
  have hHi : Integrable (fun e ↦ L e * rcmInnerSurplus T Z u e) F_e := by
    rw [hLH_eq]; exact (hH₁i.const_mul a).add (hH₂i.const_mul b)
  refine ⟨L, hLm, hLnn, (hL₁i.const_mul a).add (hL₂i.const_mul b), hφi, hHi, ?_, ?_, ?_⟩
  · dsimp [L]; rw [integral_add (hL₁i.const_mul a) (hL₂i.const_mul b),
      integral_const_mul, integral_const_mul, ha₁, ha₂]
  · calc ∫ e, (L e * Real.log (L e) - L e + 1) ∂F_e
        ≤ ∫ e, (a * (L₁ e * Real.log (L₁ e) - L₁ e + 1) +
            b * (L₂ e * Real.log (L₂ e) - L₂ e + 1)) ∂F_e :=
          integral_mono hφi ((hφ₁i.const_mul a).add (hφ₂i.const_mul b)) hconv_pt
      _ = a * ∫ e, (L₁ e * Real.log (L₁ e) - L₁ e + 1) ∂F_e +
            b * ∫ e, (L₂ e * Real.log (L₂ e) - L₂ e + 1) ∂F_e := by
          rw [integral_add (hφ₁i.const_mul a) (hφ₂i.const_mul b),
            integral_const_mul, integral_const_mul]
      _ ≤ a * q₁.2.1 + b * q₂.2.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hb₁ ha) (mul_le_mul_of_nonneg_left hb₂ hb)
  · rw [hLH_eq, integral_add (hH₁i.const_mul a) (hH₂i.const_mul b),
      integral_const_mul, integral_const_mul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hW : W_opt - (a * q₁.2.2 + b * q₂.2.2) = a * (W_opt - q₁.2.2) + b * (W_opt - q₂.2.2) := by
      calc W_opt - (a * q₁.2.2 + b * q₂.2.2)
          = (a + b) * W_opt - (a * q₁.2.2 + b * q₂.2.2) := by rw [hab, one_mul]
        _ = a * (W_opt - q₁.2.2) + b * (W_opt - q₂.2.2) := by ring
    rw [hW]; exact add_le_add (mul_le_mul_of_nonneg_left hc₁ ha) (mul_le_mul_of_nonneg_left hc₂ hb)

private lemma mem_rcmSepSet_of_const {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (W_opt : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : a * Real.log a - a + 1 ≤ b)
    (hc : W_opt - a * ∫ e, rcmInnerSurplus T Z u e ∂F_e ≤ c) :
    (a, b, c) ∈ rcmSepSet T Z F_e u W_opt := by
  refine ⟨fun _ ↦ a, measurable_const, fun _ ↦ ha, integrable_const a, integrable_const _,
    (integrable_rcmInnerSurplus_of_norm hT Z F_e he_int u).const_mul a,
    by simp [integral_const], by simpa [integral_const] using hb, ?_⟩
  rw [integral_const_mul]; linarith

private lemma nonempty_interior_rcmSepSet {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (W_opt : ℝ) : (interior (rcmSepSet T Z F_e u W_opt)).Nonempty := by
  let B₀ : ℝ := max ((1 / 2 : ℝ) * Real.log (1 / 2) - (1 / 2) + 1)
    ((3 / 2 : ℝ) * Real.log (3 / 2) - (3 / 2) + 1) + 1
  let W₀ : ℝ := ∫ e, rcmInnerSurplus T Z u e ∂F_e
  let C₀ : ℝ := W_opt + 2 * |W₀| + 1
  let U : Set (ℝ × ℝ × ℝ) := Ioo (1 / 2) (3 / 2) ×ˢ (Ioi B₀ ×ˢ Ioi C₀)
  refine ⟨(1, B₀ + 1, C₀ + 1), mem_interior.mpr ⟨U,
    fun ⟨a, b, c⟩ ⟨ha_mem, hb_mem, hc_mem⟩ ↦ ?_,
    isOpen_Ioo.prod (isOpen_Ioi.prod isOpen_Ioi),
    ⟨⟨by norm_num, by norm_num⟩, by simp [B₀], by simp [C₀]⟩⟩⟩
  have ha1 : 1 / 2 < a := ha_mem.1
  have ha2 : a < 3 / 2 := ha_mem.2
  have ha_nn : 0 ≤ a := by linarith
  have hphi_le : a * Real.log a - a + 1 ≤ B₀ := by
    let t : ℝ := a - 1 / 2
    have ha_eq : a = (1 - t) * (1 / 2) + t * (3 / 2) := by
      change a = (1 - (a - 1 / 2)) * (1 / 2) + (a - 1 / 2) * (3 / 2); ring
    have ht0 : 0 ≤ 1 - t := by change 0 ≤ 1 - (a - 1 / 2); linarith
    have ht1 : 0 ≤ t := by change 0 ≤ a - 1 / 2; linarith
    have ht_sum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3 / 2)) ht0 ht1 ht_sum
    simp only [smul_eq_mul] at hconv; rw [← ha_eq] at hconv
    have hm1 : (1 / 2 : ℝ) * Real.log (1 / 2) - (1 / 2) + 1 ≤ B₀ - 1 := by
      dsimp [B₀]; linarith [le_max_left ((1 / 2 : ℝ) * Real.log (1 / 2) - (1 / 2) + 1)
        ((3 / 2 : ℝ) * Real.log (3 / 2) - (3 / 2) + 1)]
    have hm2 : (3 / 2 : ℝ) * Real.log (3 / 2) - (3 / 2) + 1 ≤ B₀ - 1 := by
      dsimp [B₀]; linarith [le_max_right ((1 / 2 : ℝ) * Real.log (1 / 2) - (1 / 2) + 1)
        ((3 / 2 : ℝ) * Real.log (3 / 2) - (3 / 2) + 1)]
    nlinarith
  have hc_ge : W_opt - a * W₀ ≤ c := by
    have h1 : |a * W₀| ≤ 2 * |W₀| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        (by rw [abs_of_nonneg ha_nn]; linarith) (abs_nonneg _)
    dsimp [C₀] at hc_mem; linarith [(abs_le.mp h1).1, mem_Ioi.mp hc_mem]
  exact mem_rcmSepSet_of_const hT Z F_e he_int u W_opt ha_nn
    (hphi_le.trans (mem_Ioi.mp hb_mem).le) hc_ge

private lemma point_notMem_interior_rcmSepSet {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ)
    (hW : rcmDroSurplus rcmKlPhi F_e T Z ρ u = (W_opt : EReal)) :
    (1, ρ, 0) ∉ interior (rcmSepSet T Z F_e u W_opt) := by
  intro hint
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
  have hmem : (1, ρ, -(δ / 2)) ∈ rcmSepSet T Z F_e u W_opt := by
    refine interior_subset (hδ_ball ?_); rw [Metric.mem_ball]
    simp [Prod.dist_eq, hδ_pos, abs_of_pos hδ_pos, half_lt_self hδ_pos]
  rcases hmem with ⟨L, hLm, hLnn, hLi, hφi, hHi, ha1, hbρ, hcδ⟩
  let gL : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := ENNReal.ofReal ∘ L
  let G_e : Measure (EuclideanSpace ℝ (Fin k)) := F_e.withDensity gL
  have hG_prob : IsProbabilityMeasure G_e := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; dsimp [gL, Function.comp]
    rw [← ofReal_integral_eq_lintegral_ofReal hLi (Filter.Eventually.of_forall hLnn), ha1,
      ENNReal.ofReal_one]⟩
  have hG_ac : G_e ≪ F_e := withDensity_absolutelyContinuous F_e gL
  have hrn : G_e.rnDeriv F_e =ᵐ[F_e] gL :=
    F_e.rnDeriv_withDensity (ENNReal.measurable_ofReal.comp hLm)
  have hG_div : phiDivergence rcmKlPhi G_e F_e ≤ ENNReal.ofReal ρ := by
    rw [phiDivergence_of_ac rcmKlPhi hG_ac]
    have hae_phi : (fun e ↦ erealToENNReal (rcmKlPhi (G_e.rnDeriv F_e e).toReal)) =ᵐ[F_e]
        fun e ↦ ENNReal.ofReal (L e * Real.log (L e) - L e + 1) := by
      filter_upwards [hrn] with e he; rw [he]; dsimp [gL, Function.comp]
      rw [ENNReal.toReal_ofReal (hLnn e), rcmKlPhi_of_nonneg (hLnn e), erealToENNReal_coe]
    rw [lintegral_congr_ae hae_phi, ← ofReal_integral_eq_lintegral_ofReal hφi
      (Filter.Eventually.of_forall fun e ↦ kl_real_nonneg (hLnn e))]
    exact ENNReal.ofReal_le_ofReal hbρ
  have hGu : Integrable (rcmInnerSurplus T Z u) G_e := by
    dsimp [G_e]; rw [integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hLm) (by simp)]
    refine hHi.abs.mono'
      ((continuous_rcmInnerSurplus T Z u).measurable.mul
        ((ENNReal.measurable_ofReal.comp hLm).ennreal_toReal)).aestronglyMeasurable ?_
    filter_upwards with e; dsimp [gL, Function.comp]
    rw [ENNReal.toReal_ofReal (hLnn e), abs_mul, abs_of_nonneg (hLnn e), mul_comm]
    exact le_of_eq (by rw [abs_mul, abs_of_nonneg (hLnn e)])
  have hG_int : ∫ e, rcmInnerSurplus T Z u e ∂G_e = ∫ e, L e * rcmInnerSurplus T Z u e ∂F_e := by
    dsimp [G_e]; rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hLm)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (rcmInnerSurplus T Z u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
    simp [ENNReal.toReal_ofReal (hLnn e), smul_eq_mul]
  have hle_dro : ((∫ e, rcmInnerSurplus T Z u e ∂G_e : ℝ) : EReal) ≤
      rcmDroSurplus rcmKlPhi F_e T Z ρ u := by
    rw [rcmDroSurplus_def]
    exact le_biSup (fun M : Measure (EuclideanSpace ℝ (Fin k)) ↦
      ((∫ e, rcmInnerSurplus T Z u e ∂M : ℝ) : EReal))
      ⟨hG_prob, hG_ac, hG_div, (integrable_rcmInnerSurplus_iff_zero hT Z G_e u).1 hGu⟩
  rw [hW, hG_int, EReal.coe_le_coe_iff] at hle_dro; linarith

private lemma rcm_simple_test_ineq {k J : ℕ} {T : ℝ} (hT : 0 < T)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt lam' mu' : ℝ)
    (hsep : ∀ q ∈ rcmSepSet T Z F_e u W_opt, mu' + lam' * ρ ≤ mu' * q.1 + lam' * q.2.1 + q.2.2)
    (N : ℕ) (t : ℕ → ℝ) (ht : ∀ n ∈ Finset.range (N + 1), 0 ≤ t n)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (hEm : ∀ n ∈ Finset.range (N + 1), MeasurableSet (E n))
    (hEd : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint E) :
    ∑ n ∈ Finset.range (N + 1),
        ∫ e in E n, ((t n - 1) * (rcmInnerSurplus T Z u e - mu') -
          lam' * (t n * Real.log (t n) - t n + 1)) ∂F_e ≤
      W_opt - (lam' * ρ + ∫ e, rcmInnerSurplus T Z u e ∂F_e) := by
  let H := rcmInnerSurplus T Z u
  have hH_int := integrable_rcmInnerSurplus_of_norm hT Z F_e he_int u
  let L : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun e ↦ 1 + ∑ n ∈ Finset.range (N + 1), (E n).indicator (fun _ ↦ t n - 1) e
  have hL_val : ∀ e, (∃ n ∈ Finset.range (N + 1), e ∈ E n) ∨
      ((∀ n ∈ Finset.range (N + 1), e ∉ E n) ∧ L e = 1) := fun e ↦ by
    by_cases hex : ∃ n ∈ Finset.range (N + 1), e ∈ E n
    · exact Or.inl hex
    · push Not at hex; refine Or.inr ⟨hex, ?_⟩; dsimp [L]
      rw [Finset.sum_eq_zero fun n hn ↦ indicator_of_notMem (hex n hn) _]; ring
  have hL_on : ∀ {n}, n ∈ Finset.range (N + 1) → ∀ {e}, e ∈ E n → L e = t n :=
    fun {n} hn {e} he ↦ by
      dsimp [L]; rw [Finset.sum_eq_single n (fun m hm hne ↦
        indicator_of_notMem (Set.disjoint_right.mp (hEd hm hn hne) he) _)
        (fun hnot ↦ absurd hn hnot)]; simp [indicator_of_mem he]
  have hφ_eq : (fun e ↦ L e * Real.log (L e) - L e + 1) =
      fun e ↦ ∑ n ∈ Finset.range (N + 1),
        (E n).indicator (fun _ ↦ t n * Real.log (t n) - t n + 1) e := funext fun e ↦ by
    rcases hL_val e with ⟨n, hn, he⟩ | ⟨hnot, h1⟩
    · rw [hL_on hn he, Finset.sum_eq_single n (fun m hm hne ↦
        indicator_of_notMem (Set.disjoint_right.mp (hEd hm hn hne) he) _)
        (fun hnot ↦ absurd hn hnot)]; simp [indicator_of_mem he]
    · rw [h1, Finset.sum_eq_zero fun n hn ↦ indicator_of_notMem (hnot n hn) _]; simp
  have hLH_eq : (fun e ↦ L e * H e) =
      fun e ↦ H e + ∑ n ∈ Finset.range (N + 1), (E n).indicator (fun e' ↦ (t n - 1) * H e') e :=
    funext fun e ↦ by
      dsimp [L]; rw [add_mul, one_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_; by_cases he : e ∈ E n <;> simp [he]
  have hLi : Integrable L F_e := (integrable_const 1).add
    (integrable_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn))
  have hφi : Integrable (fun e ↦ L e * Real.log (L e) - L e + 1) F_e := by
    rw [hφ_eq]; exact integrable_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)
  have hHi : Integrable (fun e ↦ L e * H e) F_e := by
    rw [hLH_eq]; exact hH_int.add
      (integrable_finsetSum _ fun n hn ↦ (hH_int.const_mul (t n - 1)).indicator (hEm n hn))
  set a := ∫ e, L e ∂F_e; set b := ∫ e, (L e * Real.log (L e) - L e + 1) ∂F_e
  set c := W_opt - ∫ e, L e * H e ∂F_e
  have hbound := hsep (a, b, c) ⟨L,
    measurable_const.add (Finset.measurable_sum _ fun n hn ↦ measurable_const.indicator (hEm n hn)),
    fun e ↦ by rcases hL_val e with ⟨n, hn, he⟩ | ⟨_, h1⟩; · rw [hL_on hn he]; exact ht n hn
               · rw [h1]; exact zero_le_one,
    hLi, hφi, hHi, rfl, le_rfl, by dsimp [c]; linarith⟩
  have ha_val : a = 1 + ∑ n ∈ Finset.range (N + 1), ∫ e in E n, (t n - 1) ∂F_e := by
    dsimp [a, L]; rw [integral_add (integrable_const 1)
      (integrable_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)),
      integral_const, integral_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; congr 1
    exact Finset.sum_congr rfl fun n hn ↦ integral_indicator (hEm n hn)
  have hb_val : b =
      ∑ n ∈ Finset.range (N + 1), ∫ e in E n, (t n * Real.log (t n) - t n + 1) ∂F_e := by
    dsimp [b]; rw [hφ_eq, integral_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)]
    exact Finset.sum_congr rfl fun n hn ↦ integral_indicator (hEm n hn)
  have hH_val : ∫ e, L e * H e ∂F_e =
      ∫ e, H e ∂F_e + ∑ n ∈ Finset.range (N + 1), ∫ e in E n, (t n - 1) * H e ∂F_e := by
    rw [hLH_eq, integral_add hH_int
      (integrable_finsetSum _ fun n hn ↦ (hH_int.const_mul (t n - 1)).indicator (hEm n hn)),
      integral_finsetSum _ fun n hn ↦ (hH_int.const_mul (t n - 1)).indicator (hEm n hn)]
    congr 1; exact Finset.sum_congr rfl fun n hn ↦ integral_indicator (hEm n hn)
  calc ∑ n ∈ Finset.range (N + 1),
        ∫ e in E n, ((t n - 1) * (H e - mu') - lam' * (t n * Real.log (t n) - t n + 1)) ∂F_e
      = ∑ n ∈ Finset.range (N + 1),
          (∫ e in E n, (t n - 1) * H e ∂F_e - mu' * ∫ e in E n, (t n - 1) ∂F_e -
            lam' * ∫ e in E n, (t n * Real.log (t n) - t n + 1) ∂F_e) :=
        Finset.sum_congr rfl fun n _ ↦ by
          have h1 : (fun e ↦ (t n - 1) * (H e - mu') - lam' * (t n * Real.log (t n) - t n + 1)) =
              fun e ↦ (t n - 1) * H e -
                (mu' * (t n - 1) + lam' * (t n * Real.log (t n) - t n + 1)) :=
            funext fun e ↦ by ring
          rw [h1, integral_sub (hH_int.const_mul (t n - 1)).integrableOn
            (integrable_const _).integrableOn, integral_const, integral_const, integral_const]
          simp only [smul_eq_mul]; ring
    _ = (∑ n ∈ Finset.range (N + 1), ∫ e in E n, (t n - 1) * H e ∂F_e) -
          mu' * (∑ n ∈ Finset.range (N + 1), ∫ e in E n, (t n - 1) ∂F_e) -
          lam' * (∑ n ∈ Finset.range (N + 1),
            ∫ e in E n, (t n * Real.log (t n) - t n + 1) ∂F_e) := by
        simp [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ W_opt - (lam' * ρ + ∫ e, H e ∂F_e) := by
        rw [ha_val, hb_val] at hbound; dsimp [c] at hbound; rw [hH_val] at hbound; linarith

private lemma kl_excess_eq_iSup_nonnegRat {lam' : ℝ} (hlam' : 0 < lam')
    {t : ℕ → ℝ} (ht_nn : ∀ n, 0 ≤ t n)
    (ht_pos_dense : ∀ x : ℝ, 0 < x → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, |t n - x| < δ) (y : ℝ) :
    ENNReal.ofReal (lam' * (Real.exp (y / lam') - 1) - y) =
      ⨆ n : ℕ, ENNReal.ofReal ((t n - 1) * y - lam' * (t n * Real.log (t n) - t n + 1)) := by
  let f : ℝ → ℝ := fun r ↦ (r - 1) * y - lam' * (r * Real.log r - r + 1)
  have hf_cont : Continuous f := ((continuous_id.sub continuous_const).mul continuous_const).sub
    (continuous_const.mul ((Real.continuous_mul_log.sub continuous_id).add continuous_const))
  have hf_le : ∀ r : ℝ, 0 ≤ r → f r ≤ lam' * (Real.exp (y / lam') - 1) - y := fun r hr ↦ by
    have hle := le_iSup (fun x : ℝ ↦ ((x * (y / lam') : ℝ) : EReal) - rcmKlPhi x) r
    rw [← phiConj_apply, phiConj_rcmKlPhi, rcmKlPhi_of_nonneg hr, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hlam'.le
    have hcancel : lam' * (r * (y / lam')) = r * y := by field_simp [hlam'.ne']
    dsimp [f]; linarith
  have hf_eq : f (Real.exp (y / lam')) = lam' * (Real.exp (y / lam') - 1) - y := by
    dsimp [f]; rw [Real.log_exp]
    have hcancel : Real.exp (y / lam') * y = lam' * (Real.exp (y / lam') * (y / lam')) := by
      field_simp [hlam'.ne']
    linarith
  have htop_sup : (⨆ k : ℕ, ENNReal.ofReal (f (t k))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hf_le (t k) (ht_nn k)))
  apply le_antisymm
  · rw [ENNReal.ofReal_le_iff_le_toReal htop_sup]; by_contra! hlt
    set R := (⨆ n : ℕ, ENNReal.ofReal (f (t n))).toReal
    set eps := lam' * (Real.exp (y / lam') - 1) - y - R
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (Metric.tendsto_nhds_nhds.mp hf_cont.continuousAt) eps (sub_pos.mpr hlt)
    obtain ⟨n, hn⟩ := ht_pos_dense (Real.exp (y / lam')) (Real.exp_pos _) δ hδ_pos
    have hdiff : |f (t n) - f (Real.exp (y / lam'))| < eps := hδ (by simpa [Real.dist_eq] using hn)
    have hfn_gt : R < f (t n) := by
      have h1 := (abs_lt.mp hdiff).1; rw [hf_eq] at h1; dsimp [eps] at h1; linarith
    have hle_R := (ENNReal.ofReal_le_iff_le_toReal htop_sup).mp
      (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (f (t k))) n)
    linarith
  · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hf_le (t n) (ht_nn n))

/-- **Strong duality for the KL-robust random coefficient surplus (`ρ > 0`, `T > 0`)**:
`rcmDroSurplus rcmKlPhi F_e T Z ρ u =`
`⨅ λ > 0, (λ ρ + λ log E_{F_e}[‖e^{u + Z e}‖_{T⁻¹}^{1/λ}] + T γ)`. -/
theorem rcmDroSurplus_kl_eq_iInf {k J : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hfin : rcmDroSurplus rcmKlPhi F_e T Z ρ u < ⊤)
    (hint : ∀ lam : ℝ, 0 < lam → Integrable (fun e ↦ (rcmExpNorm T Z u e) ^ (1 / lam)) F_e) :
    rcmDroSurplus rcmKlPhi F_e T Z ρ u =
      ⨅ (lam : ℝ) (_ : 0 < lam),
        ((lam * ρ + lam * Real.log (∫ e, (rcmExpNorm T Z u e) ^ (1 / lam) ∂F_e) +
          T * Real.eulerMascheroniConstant : ℝ) : EReal) := by
  let H := rcmInnerSurplus T Z u
  have hH_int := integrable_rcmInnerSurplus_of_norm hT Z F_e he_int u
  have hge_nom : ((∫ e, H e ∂F_e : ℝ) : EReal) ≤ rcmDroSurplus rcmKlPhi F_e T Z ρ u := by
    rw [rcmDroSurplus_def]
    exact le_biSup (fun M : Measure (EuclideanSpace ℝ (Fin k)) ↦
      ((∫ e, rcmInnerSurplus T Z u e ∂M : ℝ) : EReal))
      ⟨‹_›, Measure.AbsolutelyContinuous.rfl,
        by rw [phiDivergence_self rcmKlPhi_one F_e]; exact zero_le,
        integrable_rcmInnerSurplus_of_norm hT Z F_e he_int 0⟩
  set W_opt := (rcmDroSurplus rcmKlPhi F_e T Z ρ u).toReal
  have hW_eq : rcmDroSurplus rcmKlPhi F_e T Z ρ u = (W_opt : EReal) :=
    (EReal.coe_toReal (ne_of_lt hfin) (ne_of_gt ((EReal.bot_lt_coe _).trans_le hge_nom))).symm
  apply le_antisymm
  · exact le_iInf fun lam ↦ le_iInf fun hlam ↦
      rcm_weak_duality hT hρ.le hlam Z F_e u (hint lam hlam)
  · obtain ⟨f, hf_ne, hf_sep⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_rcmSepSet T Z F_e u W_opt)
      (point_notMem_interior_rcmSepSet hT Z F_e ρ u W_opt hW_eq)
      (nonempty_interior_rcmSepSet hT Z F_e he_int u W_opt)
    let mu : ℝ := -f (1, 0, 0); let lam : ℝ := -f (0, 1, 0); let tau : ℝ := -f (0, 0, 1)
    have hf_lin : ∀ a b c : ℝ, -f (a, b, c) = mu * a + lam * b + tau * c := fun a b c ↦ by
      have hdecomp : (a, b, c) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by ext <;> simp
      rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]; dsimp [mu, lam, tau]; ring
    have hsep0 : ∀ q ∈ rcmSepSet T Z F_e u W_opt,
        mu + lam * ρ ≤ mu * q.1 + lam * q.2.1 + tau * q.2.2 := fun q hq ↦ by
      have h2 := neg_le_neg (hf_sep q hq)
      have h2a := hf_lin 1 ρ 0; have h2b := hf_lin q.1 q.2.1 q.2.2; linarith
    have hlam_nn : 0 ≤ lam := by
      by_contra! hlt
      let b : ℝ := max 0 ((lam * ρ - tau * (W_opt - ∫ e, H e ∂F_e) - 1) / lam)
      have hmem : (1, b, W_opt - ∫ e, H e ∂F_e) ∈ rcmSepSet T Z F_e u W_opt :=
        mem_rcmSepSet_of_const hT Z F_e he_int u W_opt zero_le_one
          (by simp only [Real.log_one, mul_zero, zero_sub, neg_add_cancel]; exact le_max_left _ _)
          (by dsimp [H]; linarith)
      have hs := hsep0 _ hmem
      have hmul := (div_le_iff_of_neg hlt).mp (le_max_right 0
        ((lam * ρ - tau * (W_opt - ∫ e, H e ∂F_e) - 1) / lam))
      linarith
    have htau_nn : 0 ≤ tau := by
      by_contra! hlt
      let c : ℝ := max (W_opt - ∫ e, H e ∂F_e) ((lam * ρ - 1) / tau)
      have hmem : (1, 0, c) ∈ rcmSepSet T Z F_e u W_opt :=
        mem_rcmSepSet_of_const hT Z F_e he_int u W_opt zero_le_one (by simp)
          (by linarith [le_max_left (W_opt - ∫ e, H e ∂F_e) ((lam * ρ - 1) / tau)])
      have hs := hsep0 _ hmem
      have hmul := (div_le_iff_of_neg hlt).mp
        (le_max_right (W_opt - ∫ e, H e ∂F_e) ((lam * ρ - 1) / tau))
      linarith
    have htau_pos : 0 < tau := by
      refine lt_of_le_of_ne htau_nn fun htau0 ↦ ?_
      have htau0' : tau = 0 := htau0.symm
      have hmem1 : (1, 0, W_opt - ∫ e, H e ∂F_e) ∈ rcmSepSet T Z F_e u W_opt :=
        mem_rcmSepSet_of_const hT Z F_e he_int u W_opt zero_le_one (by simp)
          (by dsimp [H]; linarith)
      have hlam0 : lam = 0 := by have hs := hsep0 _ hmem1; rw [htau0'] at hs; nlinarith
      have hmem_p : (2, 2 * Real.log 2 - 2 + 1, W_opt - 2 * ∫ e, H e ∂F_e) ∈
          rcmSepSet T Z F_e u W_opt :=
        mem_rcmSepSet_of_const hT Z F_e he_int u W_opt (by norm_num) le_rfl (by dsimp [H]; linarith)
      have hmem_m : (1 / 2, (1 / 2) * Real.log (1 / 2) - (1 / 2) + 1,
          W_opt - (1 / 2) * ∫ e, H e ∂F_e) ∈ rcmSepSet T Z F_e u W_opt :=
        mem_rcmSepSet_of_const hT Z F_e he_int u W_opt (by norm_num) le_rfl (by dsimp [H]; linarith)
      have hsp := hsep0 _ hmem_p; have hsm := hsep0 _ hmem_m
      rw [htau0', hlam0] at hsp hsm
      have hmu0 : mu = 0 := by nlinarith
      refine hf_ne (ContinuousLinearMap.ext fun ⟨a, b, c⟩ ↦ ?_)
      have h0 := hf_lin a b c; rw [hmu0, hlam0, htau0'] at h0; simp only [zero_apply]; linarith
    let lam' : ℝ := lam / tau; let mu' : ℝ := mu / tau
    have hlam'_nn : 0 ≤ lam' := div_nonneg hlam_nn htau_pos.le
    have hsep' : ∀ q ∈ rcmSepSet T Z F_e u W_opt,
        mu' + lam' * ρ ≤ mu' * q.1 + lam' * q.2.1 + q.2.2 := fun q hq ↦ by
      have hs := hsep0 q hq
      have hlhs : mu' + lam' * ρ = (mu + lam * ρ) / tau := by
        dsimp [mu', lam']; field_simp [htau_pos.ne']
      have hrhs : mu' * q.1 + lam' * q.2.1 + q.2.2 =
          (mu * q.1 + lam * q.2.1 + tau * q.2.2) / tau := by
        dsimp [mu', lam']; field_simp [htau_pos.ne']
      rw [hlhs, hrhs, div_le_div_iff_of_pos_right htau_pos]; linarith
    have hW_ge : 0 ≤ W_opt - (lam' * ρ + ∫ e, H e ∂F_e) := by
      simpa [H] using rcm_simple_test_ineq hT Z F_e he_int ρ u W_opt lam' mu' hsep' 0 (fun _ ↦ 1)
        (fun _ _ ↦ zero_le_one) (fun _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
        (fun _ _ _ _ _ ↦ disjoint_empty _)
    rcases eq_or_lt_of_le hlam'_nn with hlam'_zero | hlam'_pos
    · have hlam'_eq : lam' = 0 := hlam'_zero.symm
      have hmu'_le : mu' ≤ W_opt := by
        have h0 := rcm_simple_test_ineq hT Z F_e he_int ρ u W_opt lam' mu' hsep' 0 (fun _ ↦ 0)
          (fun _ _ ↦ le_rfl) (fun _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
          (fun i hi j hj hij ↦ by simp at hi hj; omega)
        rw [Finset.range_one, Finset.sum_singleton] at h0
        simp only [zero_sub, neg_one_mul, zero_mul, Real.log_zero, mul_zero, sub_zero,
          sub_self, setIntegral_univ, integral_neg, integral_sub hH_int (integrable_const mu'),
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hlam'_eq] at h0
        linarith
      let E_gt : Set (EuclideanSpace ℝ (Fin k)) := { e | mu' < H e }
      have hE_meas : MeasurableSet E_gt :=
        measurableSet_lt measurable_const (continuous_rcmInnerSurplus T Z u).measurable
      have hE_int_zero : ∫ e in E_gt, (H e - mu') ∂F_e = 0 := by
        refine le_antisymm ?_ (setIntegral_nonneg hE_meas fun e he ↦ sub_nonneg.mpr (le_of_lt he))
        by_contra! hpos
        let t₀ : ℝ := 2 + |W_opt - ∫ e, H e ∂F_e| / ∫ e in E_gt, (H e - mu') ∂F_e
        have h0 := rcm_simple_test_ineq hT Z F_e he_int ρ u W_opt lam' mu' hsep' 0
          (fun _ ↦ t₀) (fun _ _ ↦ by dsimp [t₀]; positivity) (fun _ ↦ E_gt) (fun _ _ ↦ hE_meas)
          (fun i hi j hj hij ↦ by simp at hi hj; omega)
        rw [Finset.range_one, Finset.sum_singleton] at h0
        simp only [hlam'_eq, zero_mul, sub_zero, integral_const_mul] at h0
        have hdiv : (|W_opt - ∫ e, H e ∂F_e| / ∫ e in E_gt, (H e - mu') ∂F_e) *
            ∫ e in E_gt, (H e - mu') ∂F_e = |W_opt - ∫ e, H e ∂F_e| := div_mul_cancel₀ _ hpos.ne'
        dsimp [t₀] at h0; linarith [le_abs_self (W_opt - ∫ e, H e ∂F_e)]
      have hae_le_mu' : ∀ᵐ e ∂F_e, H e ≤ mu' := by
        have hiff := integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun e ↦ indicator_nonneg
            (fun e' he' ↦ sub_nonneg.mpr (le_of_lt he')) e)
          ((hH_int.sub (integrable_const mu')).indicator hE_meas)
        filter_upwards [hiff.mp ((integral_indicator hE_meas).trans hE_int_zero)] with e he
        by_contra! hgt
        have hmem : e ∈ E_gt := hgt
        simp only [indicator_of_mem hmem, Pi.zero_apply] at he; linarith
      have h_ub_all : ∀ l : ℝ, 0 < l →
          (⨅ (l' : ℝ) (_ : 0 < l'),
            ((l' * ρ + l' * Real.log (∫ e, (rcmExpNorm T Z u e) ^ (1 / l') ∂F_e) +
              T * Real.eulerMascheroniConstant : ℝ) : EReal)) ≤
          ((l * ρ + W_opt : ℝ) : EReal) := by
        intro l hl
        refine iInf₂_le_of_le l hl (EReal.coe_le_coe_iff.mpr ?_)
        have hpt_le : ∀ᵐ e ∂F_e, (rcmExpNorm T Z u e) ^ (1 / l) ≤
            Real.exp ((W_opt - T * Real.eulerMascheroniConstant) / l) := by
          filter_upwards [hae_le_mu'] with e he
          rw [Real.rpow_def_of_pos (rcmExpNorm_pos T Z u e)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (rcmExpNorm T Z u e) = H e - T * Real.eulerMascheroniConstant := by
            dsimp [H]; linarith [rcmInnerSurplus_eq_log_rcmExpNorm T Z u e]
          rw [hlog, mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hl.le
        have hint_le : ∫ e, (rcmExpNorm T Z u e) ^ (1 / l) ∂F_e ≤
            Real.exp ((W_opt - T * Real.eulerMascheroniConstant) / l) :=
          (integral_mono_ae (hint l hl) (integrable_const _) hpt_le).trans_eq
            (by simp [integral_const])
        have hint_pos : 0 < ∫ e, (rcmExpNorm T Z u e) ^ (1 / l) ∂F_e := by
          rw [integral_pos_iff_support_of_nonneg_ae
            (Filter.Eventually.of_forall fun e ↦
              (Real.rpow_pos_of_pos (rcmExpNorm_pos T Z u e) _).le) (hint l hl)]
          have hsupp : Function.support (fun e ↦ (rcmExpNorm T Z u e) ^ (1 / l)) = Set.univ := by
            ext e; simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
            exact (Real.rpow_pos_of_pos (rcmExpNorm_pos T Z u e) _).ne'
          rw [hsupp, measure_univ]; exact zero_lt_one
        have hlog_le := Real.log_le_log hint_pos hint_le
        rw [Real.log_exp] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le hl.le
        rw [mul_div_cancel₀ _ hl.ne'] at hmul; linarith
      rw [hW_eq]; by_contra! hlt
      set B := ⨅ (l' : ℝ) (_ : 0 < l'),
        ((l' * ρ + l' * Real.log (∫ e, (rcmExpNorm T Z u e) ^ (1 / l') ∂F_e) +
          T * Real.eulerMascheroniConstant : ℝ) : EReal)
      have hB_coe : B = (B.toReal : EReal) := (EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top _) (h_ub_all 1 zero_lt_one))
        (ne_of_gt ((EReal.bot_lt_coe W_opt).trans hlt))).symm
      rw [hB_coe, EReal.coe_lt_coe_iff] at hlt
      let l : ℝ := (B.toReal - W_opt) / (2 * ρ)
      have hl : 0 < l := div_pos (sub_pos.mpr hlt) (mul_pos (by norm_num) hρ)
      have hBl := h_ub_all l hl; rw [hB_coe, EReal.coe_le_coe_iff] at hBl
      have hmul : l * ρ = (B.toReal - W_opt) / 2 := by dsimp [l]; field_simp [hρ.ne']
      linarith
    · obtain ⟨qseq, hq_range⟩ :=
        (Set.countable_range ((↑) : ℚ → ℝ)).exists_eq_range (Set.range_nonempty _)
      let t : ℕ → ℝ := fun n ↦ max 0 (qseq n)
      have ht_nn : ∀ n, 0 ≤ t n := fun n ↦ le_max_left 0 _
      have ht_pos_dense : ∀ x : ℝ, 0 < x → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, |t n - x| < δ := by
        intro x hx δ hδ
        obtain ⟨q, hq_mem⟩ := Rat.denseRange_cast.exists_mem_open
          (isOpen_Ioo : IsOpen (Ioo (max 0 (x - δ)) (x + δ)))
          ⟨x, max_lt hx (sub_lt_self x hδ), lt_add_of_pos_right x hδ⟩
        have hq_nn : 0 ≤ (q : ℝ) := (le_max_left 0 (x - δ)).trans hq_mem.1.le
        obtain ⟨n, hn⟩ := (hq_range ▸ Set.mem_range_self q : (q : ℝ) ∈ Set.range qseq)
        refine ⟨n, ?_⟩; dsimp [t]; rw [hn, max_eq_right hq_nn, abs_lt]
        exact ⟨by linarith [(le_max_right 0 (x - δ)).trans_lt hq_mem.1], by linarith [hq_mem.2]⟩
      let g : ℕ → EuclideanSpace ℝ (Fin k) → ℝ :=
        fun n e ↦ (t n - 1) * (H e - mu') - lam' * (t n * Real.log (t n) - t n + 1)
      have hg_meas : ∀ n, Measurable (g n) := fun n ↦
        (measurable_const.mul ((continuous_rcmInnerSurplus T Z u).measurable.sub
          measurable_const)).sub measurable_const
      have hg_int : ∀ n, Integrable (g n) F_e := fun n ↦
        ((hH_int.sub (integrable_const mu')).const_mul (t n - 1)).sub (integrable_const _)
      let s : ℕ → EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
        fun N e ↦ Finset.sup (Finset.range (N + 1)) fun n ↦ ENNReal.ofReal (g n e)
      have hs_meas : ∀ N, Measurable (s N) := by
        intro N; dsimp [s]
        induction Finset.range (N + 1) using Finset.induction_on with
        | empty => simp
        | @insert a S _ ih =>
          rw [show (fun e ↦ (insert a S).sup fun n ↦ ENNReal.ofReal (g n e)) =
            fun e ↦ ENNReal.ofReal (g a e) ⊔ S.sup fun n ↦ ENNReal.ofReal (g n e) from
            funext fun _ ↦ Finset.sup_insert]
          exact (ENNReal.measurable_ofReal.comp (hg_meas a)).sup ih
      have hs_mono : Monotone s := fun M N hMN e ↦
        Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hMN 1))
      have hs_iSup : ∀ e, (⨆ N : ℕ, s N e) =
          ENNReal.ofReal (lam' * (Real.exp ((H e - mu') / lam') - 1) - (H e - mu')) := fun e ↦ by
        rw [kl_excess_eq_iSup_nonnegRat hlam'_pos ht_nn ht_pos_dense (H e - mu')]
        exact le_antisymm
          (iSup_le fun N ↦ Finset.sup_le fun n _ ↦ le_iSup (fun k : ℕ ↦ ENNReal.ofReal (g k e)) n)
          (iSup_le fun n ↦ le_iSup_of_le n
            (Finset.le_sup (f := fun k ↦ ENNReal.ofReal (g k e))
              (Finset.mem_range.mpr (Nat.lt_succ_self n))))
      have hs_bound : ∀ N,
          ∫⁻ e, s N e ∂F_e ≤ ENNReal.ofReal (W_opt - (lam' * ρ + ∫ e, H e ∂F_e)) := by
        intro N
        let E : ℕ → Set (EuclideanSpace ℝ (Fin k)) :=
          fun n ↦ { e | 0 < g n e ∧ (∀ m ∈ Finset.range n, g m e < g n e) ∧
            (∀ m ∈ Finset.range (N + 1), g m e ≤ g n e) }
        have hEm : ∀ n ∈ Finset.range (N + 1), MeasurableSet (E n) := fun n _ ↦ by
          rw [show E n = { e | 0 < g n e } ∩ ((⋂ m ∈ Finset.range n, { e | g m e < g n e }) ∩
            (⋂ m ∈ Finset.range (N + 1), { e | g m e ≤ g n e })) from by ext e; simp [E]]
          exact (measurableSet_lt measurable_const (hg_meas n)).inter
            ((Finset.measurableSet_biInter _ fun m _ ↦
                measurableSet_lt (hg_meas m) (hg_meas n)).inter
              (Finset.measurableSet_biInter _ fun m _ ↦
                measurableSet_le (hg_meas m) (hg_meas n)))
        have hEd : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint E := by
          intro i hi j hj hij; rw [Function.onFun, Set.disjoint_left]; intro e hei hej
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · linarith [hej.2.1 i (Finset.mem_range.mpr hlt), hei.2.2 j (Finset.mem_coe.mp hj)]
          · exact hij rfl
          · linarith [hei.2.1 j (Finset.mem_range.mpr hgt), hej.2.2 i (Finset.mem_coe.mp hi)]
        have hs_part : ∀ e, s N e = ∑ n ∈ Finset.range (N + 1),
            (E n).indicator (fun e' ↦ ENNReal.ofReal (g n e')) e := fun e ↦ by
          by_cases hex : ∃ n ∈ Finset.range (N + 1), e ∈ E n
          · obtain ⟨n, hn, he⟩ := hex
            rw [Finset.sum_eq_single n (fun m hm hne ↦
              indicator_of_notMem (Set.disjoint_right.mp (hEd hm hn hne) he) _)
              (fun hnot ↦ absurd hn hnot), indicator_of_mem he]
            exact le_antisymm (Finset.sup_le fun m hm ↦ ENNReal.ofReal_le_ofReal (he.2.2 m hm))
              (Finset.le_sup (f := fun m ↦ ENNReal.ofReal (g m e)) hn)
          · push Not at hex
            have hnonpos : ∀ m ∈ Finset.range (N + 1), g m e ≤ 0 := fun m hm ↦ by
              by_contra! hpos
              let M := (Finset.range (N + 1)).sup' ⟨m, hm⟩ (fun j ↦ g j e)
              obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨m, hm⟩ (fun j ↦ g j e)
              let S_max := (Finset.range (N + 1)).filter fun j ↦ g j e = M
              have hS_ne : S_max.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀_mem, hm₀_eq.symm⟩⟩
              let n := S_max.min' hS_ne
              have hn_mem := Finset.min'_mem S_max hS_ne
              have hn_range := (Finset.mem_filter.mp hn_mem).1
              have hn_val : g n e = M := (Finset.mem_filter.mp hn_mem).2
              refine hex n hn_range
                ⟨by linarith [hpos.trans_le (Finset.le_sup' (fun j ↦ g j e) hm)],
                fun j hj ↦ ?_, fun j hj ↦ ?_⟩
              · have hj_range : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr
                  ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hn_range))
                have hj_ne : g j e ≠ M := fun heq ↦ by
                  have hle := Finset.min'_le S_max j (Finset.mem_filter.mpr ⟨hj_range, heq⟩)
                  have hlt := Finset.mem_range.mp hj; omega
                linarith [lt_of_le_of_ne (Finset.le_sup' (fun i ↦ g i e) hj_range) hj_ne]
              · rw [hn_val]; exact Finset.le_sup' (fun i ↦ g i e) hj
            rw [Finset.sum_eq_zero fun n hn ↦ indicator_of_notMem (hex n hn) _]
            exact le_antisymm
              (Finset.sup_le fun m hm ↦ by rw [ENNReal.ofReal_of_nonpos (hnonpos m hm)]) zero_le
        have hsum_lint : ∀ S : Finset ℕ, (∀ n ∈ S, n ∈ Finset.range (N + 1)) →
            (∫⁻ e, ∑ n ∈ S, (E n).indicator (fun e' ↦ ENNReal.ofReal (g n e')) e ∂F_e) =
              ∑ n ∈ S, ∫⁻ e, (E n).indicator (fun e' ↦ ENNReal.ofReal (g n e')) e ∂F_e := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert a S' ha ih =>
            intro hsub; simp_rw [Finset.sum_insert ha]
            rw [lintegral_add_left
              (f := fun e ↦ (E a).indicator (fun e' ↦ ENNReal.ofReal (g a e')) e)
              (g := fun e ↦ ∑ n ∈ S', (E n).indicator (fun e' ↦ ENNReal.ofReal (g n e')) e)
              ((ENNReal.measurable_ofReal.comp (hg_meas a)).indicator
                (hEm a (hsub a (Finset.mem_insert_self a S')))),
              ih fun n hn ↦ hsub n (Finset.mem_insert_of_mem hn)]
        have hlint_eq : ∫⁻ e, s N e ∂F_e =
            ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal (∫ e in E n, g n e ∂F_e) := by
          simp_rw [hs_part]; rw [hsum_lint (Finset.range (N + 1)) (fun _ h ↦ h)]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [lintegral_indicator (hEm n hn), ← ofReal_integral_eq_lintegral_ofReal
            (hg_int n).integrableOn (ae_restrict_mem (hEm n hn) |>.mono fun e he ↦ he.1.le)]
        rw [hlint_eq, ← ENNReal.ofReal_sum_of_nonneg fun n hn ↦
          setIntegral_nonneg (hEm n hn) fun e he ↦ he.1.le]
        exact ENNReal.ofReal_le_ofReal (rcm_simple_test_ineq hT Z F_e he_int ρ u W_opt lam' mu'
          hsep' N t (fun n _ ↦ ht_nn n) E hEm hEd)
      have hlint_sup :
          ∫⁻ e, ENNReal.ofReal (lam' * (Real.exp ((H e - mu') / lam') - 1) - (H e - mu')) ∂F_e ≤
            ENNReal.ofReal (W_opt - (lam' * ρ + ∫ e, H e ∂F_e)) := by
        simp_rw [← hs_iSup]; rw [lintegral_iSup hs_meas hs_mono]; exact iSup_le hs_bound
      let I_lam : ℝ := ∫ e, (rcmExpNorm T Z u e) ^ (1 / lam') ∂F_e
      have hI_pos : 0 < I_lam := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (Filter.Eventually.of_forall fun e ↦
            (Real.rpow_pos_of_pos (rcmExpNorm_pos T Z u e) _).le) (hint lam' hlam'_pos)]
        have hsupp : Function.support (fun e ↦ (rcmExpNorm T Z u e) ^ (1 / lam')) = Set.univ := by
          ext e; simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
          exact (Real.rpow_pos_of_pos (rcmExpNorm_pos T Z u e) _).ne'
        rw [hsupp, measure_univ]; exact zero_lt_one
      have hexp_eq : ∀ e, Real.exp ((H e - mu') / lam') =
          Real.exp ((T * Real.eulerMascheroniConstant - mu') / lam') *
            (rcmExpNorm T Z u e) ^ (1 / lam') := fun e ↦ by
        dsimp [H]; rw [rcmInnerSurplus_eq_log_rcmExpNorm]
        have harg :
            (Real.log (rcmExpNorm T Z u e) + T * Real.eulerMascheroniConstant - mu') / lam' =
              (T * Real.eulerMascheroniConstant - mu') / lam' +
                Real.log (rcmExpNorm T Z u e) * (1 / lam') := by field_simp [hlam'_pos.ne']; ring
        rw [harg, Real.exp_add, Real.rpow_def_of_pos (rcmExpNorm_pos T Z u e)]
      have hexp_int : Integrable (fun e ↦ Real.exp ((H e - mu') / lam')) F_e := by
        simp_rw [hexp_eq]; exact (hint lam' hlam'_pos).const_mul _
      let exc : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun e ↦ lam' * (Real.exp ((H e - mu') / lam') - 1) - (H e - mu')
      have hexc_nn : ∀ e, 0 ≤ exc e := fun e ↦ by
        dsimp [exc]; linarith [Real.add_one_le_exp ((H e - mu') / lam'),
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((H e - mu') / lam')) hlam'_pos.le,
          show lam' * ((H e - mu') / lam') = H e - mu' from by field_simp [hlam'_pos.ne']]
      have hexc_le : ∫ e, exc e ∂F_e ≤ W_opt - (lam' * ρ + ∫ e, H e ∂F_e) := by
        have h := ofReal_integral_eq_lintegral_ofReal
          (((hexp_int.sub (integrable_const 1)).const_mul lam').sub
            (hH_int.sub (integrable_const mu'))) (Filter.Eventually.of_forall hexc_nn)
        exact (ENNReal.ofReal_le_ofReal_iff hW_ge).mp (h.symm ▸ hlint_sup)
      have hexc_val : ∫ e, exc e ∂F_e =
          mu' + lam' * (Real.exp ((T * Real.eulerMascheroniConstant - mu') / lam') * I_lam - 1) -
            ∫ e, H e ∂F_e := by
        dsimp [exc]
        rw [integral_sub (f := fun e ↦ lam' * (Real.exp ((H e - mu') / lam') - 1))
          (g := fun e ↦ H e - mu') ((hexp_int.sub (integrable_const 1)).const_mul lam')
          (hH_int.sub (integrable_const mu')), integral_const_mul,
          integral_sub hexp_int (integrable_const 1),
          integral_sub hH_int (integrable_const mu'), integral_const (1 : ℝ), integral_const mu']
        have hexp_int_val : ∫ e, Real.exp ((H e - mu') / lam') ∂F_e =
            Real.exp ((T * Real.eulerMascheroniConstant - mu') / lam') * I_lam := by
          simp_rw [hexp_eq]; rw [integral_const_mul]
        rw [hexp_int_val]; simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
          mul_one]; ring
      let z : ℝ := (lam' * Real.log I_lam + T * Real.eulerMascheroniConstant - mu') / lam'
      have hmin_mu : lam' * Real.log I_lam + T * Real.eulerMascheroniConstant ≤
          mu' + lam' * (Real.exp ((T * Real.eulerMascheroniConstant - mu') / lam') *
            I_lam - 1) := by
        have hexp_z : Real.exp z =
            Real.exp ((T * Real.eulerMascheroniConstant - mu') / lam') * I_lam := by
          have hz_eq : z = (T * Real.eulerMascheroniConstant - mu') / lam' + Real.log I_lam := by
            dsimp [z]; field_simp [hlam'_pos.ne']; ring
          rw [hz_eq, Real.exp_add, Real.exp_log hI_pos]
        have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hlam'_pos.le
        rw [hexp_z] at h1
        have hlz : lam' * z =
            lam' * Real.log I_lam + T * Real.eulerMascheroniConstant - mu' := by
          dsimp [z]; field_simp [hlam'_pos.ne']
        linarith
      rw [hexc_val] at hexc_le; rw [hW_eq]
      refine iInf₂_le_of_le lam' hlam'_pos (EReal.coe_le_coe_iff.mpr ?_)
      dsimp [I_lam] at hmin_mu; linarith

/-- **KL-robust random coefficient duality (Sec. 4.2, corrected Eq. (30))**:
for `0 < ρ`, `0 < T`, and `p : EuclideanSpace ℝ (Fin J)`,
`-W^{(DRO)*}(p) = inf_{v ∈ ℝ^J, λ > 0} { λ ρ + λ log E_{F_e}[‖e^{embedU(v) + Z e}‖_{T⁻¹}^{1/λ}]`
`+ T γ - ⟨v, p⟩ }`. -/
theorem robust_rcm_kl_dual {k J : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (Z : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (F_e : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure F_e]
    (he_int : Integrable (fun e ↦ ‖Z e‖) F_e)
    (hfin : ∀ v : EuclideanSpace ℝ (Fin J), rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v) < ⊤)
    (hint : ∀ (v : EuclideanSpace ℝ (Fin J)) (lam : ℝ), 0 < lam →
      Integrable (fun e ↦ (rcmExpNorm T Z (embedU J v) e) ^ (1 / lam)) F_e)
    (p : EuclideanSpace ℝ (Fin J)) :
    -rcmConj F_e T Z ρ p =
      ⨅ (v : EuclideanSpace ℝ (Fin J)) (lam : ℝ) (_ : 0 < lam),
        ((lam * ρ + lam * Real.log (∫ e, (rcmExpNorm T Z (embedU J v) e) ^ (1 / lam) ∂F_e) +
          T * Real.eulerMascheroniConstant - ⟪v, p⟫_ℝ : ℝ) : EReal) := by
  have hW_fin : ∀ v : EuclideanSpace ℝ (Fin J),
      ∃ w : ℝ, rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v) = (w : EReal) := fun v ↦ by
    have hge : ((∫ e, rcmInnerSurplus T Z (embedU J v) e ∂F_e : ℝ) : EReal) ≤
        rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v) := by
      rw [rcmDroSurplus_def]
      exact le_biSup (fun M : Measure (EuclideanSpace ℝ (Fin k)) ↦
        ((∫ e, rcmInnerSurplus T Z (embedU J v) e ∂M : ℝ) : EReal))
        ⟨‹_›, Measure.AbsolutelyContinuous.rfl,
          by rw [phiDivergence_self rcmKlPhi_one F_e]; exact zero_le,
          integrable_rcmInnerSurplus_of_norm hT Z F_e he_int 0⟩
    exact ⟨(rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v)).toReal,
      (EReal.coe_toReal (ne_of_lt (hfin v))
        (ne_of_gt ((EReal.bot_lt_coe _).trans_le hge))).symm⟩
  have hneg_conj : -rcmConj F_e T Z ρ p =
      ⨅ v : EuclideanSpace ℝ (Fin J),
        rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v) - ((⟪v, p⟫_ℝ : ℝ) : EReal) := by
    rw [rcmConj_def]; apply le_antisymm
    · refine le_iInf fun v ↦ ?_
      obtain ⟨w, hw⟩ := hW_fin v
      have hterm := le_iSup (fun u : EuclideanSpace ℝ (Fin J) ↦
        ((⟪u, p⟫_ℝ : ℝ) : EReal) - rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J u)) v
      rw [hw, ← EReal.coe_sub] at hterm ⊢
      have hneg := EReal.neg_le_neg_iff.mpr hterm
      rwa [← EReal.coe_neg, show -(⟪v, p⟫_ℝ - w) = w - ⟪v, p⟫_ℝ by ring] at hneg
    · have hsup_le : (⨆ v : EuclideanSpace ℝ (Fin J),
          ((⟪v, p⟫_ℝ : ℝ) : EReal) - rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J v)) ≤
          -(⨅ u : EuclideanSpace ℝ (Fin J),
            rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J u) - ((⟪u, p⟫_ℝ : ℝ) : EReal)) := by
        refine iSup_le fun v ↦ ?_
        obtain ⟨w, hw⟩ := hW_fin v
        have hle : (⨅ u : EuclideanSpace ℝ (Fin J),
              rcmDroSurplus rcmKlPhi F_e T Z ρ (embedU J u) - ((⟪u, p⟫_ℝ : ℝ) : EReal)) ≤
            ((w - ⟪v, p⟫_ℝ : ℝ) : EReal) :=
          (iInf_le _ v).trans_eq (by rw [hw, ← EReal.coe_sub])
        rw [hw, ← EReal.coe_sub]
        have hneg := EReal.neg_le_neg_iff.mpr hle
        rwa [← EReal.coe_neg, show -(w - ⟪v, p⟫_ℝ) = ⟪v, p⟫_ℝ - w by ring] at hneg
      have hneg := EReal.neg_le_neg_iff.mpr hsup_le; rwa [neg_neg] at hneg
  rw [hneg_conj]; refine iInf_congr fun v ↦ ?_
  rw [rcmDroSurplus_kl_eq_iInf hT hρ Z F_e he_int (embedU J v) (hfin v) (hint v)]
  let g_lam : ℝ → EReal := fun l ↦
    ((l * ρ + l * Real.log (∫ e, (rcmExpNorm T Z (embedU J v) e) ^ (1 / l) ∂F_e) +
      T * Real.eulerMascheroniConstant : ℝ) : EReal)
  let h_lam : ℝ → EReal := fun l ↦
    ((l * ρ + l * Real.log (∫ e, (rcmExpNorm T Z (embedU J v) e) ^ (1 / l) ∂F_e) +
      T * Real.eulerMascheroniConstant - ⟪v, p⟫_ℝ : ℝ) : EReal)
  change (⨅ (lam : ℝ) (_ : 0 < lam), g_lam lam) - ((⟪v, p⟫_ℝ : ℝ) : EReal) =
    ⨅ (lam : ℝ) (_ : 0 < lam), h_lam lam
  apply le_antisymm
  · refine le_iInf fun lam ↦ le_iInf fun hlam ↦ ?_
    exact EReal.sub_le_sub (iInf₂_le_of_le lam hlam le_rfl) le_rfl
  · obtain ⟨w, hw⟩ := hW_fin v
    have hw_eq : (⨅ (l : ℝ) (_ : 0 < l), g_lam l) = (w : EReal) :=
      (rcmDroSurplus_kl_eq_iInf hT hρ Z F_e he_int (embedU J v) (hfin v) (hint v)).symm.trans hw
    rw [hw_eq, ← EReal.coe_sub]; by_contra! hlt
    have htop : (⨅ (lam : ℝ) (_ : 0 < lam), h_lam lam) < ⊤ :=
      (iInf₂_le (f := fun (l : ℝ) (_ : 0 < l) ↦ h_lam l) 1 zero_lt_one).trans_lt
        (EReal.coe_lt_top _)
    set M := (⨅ (lam : ℝ) (_ : 0 < lam), h_lam lam).toReal
    have hM_eq : (⨅ (lam : ℝ) (_ : 0 < lam), h_lam lam) = (M : EReal) :=
      (EReal.coe_toReal (ne_of_lt htop) (ne_of_gt ((EReal.bot_lt_coe _).trans hlt))).symm
    rw [hM_eq, EReal.coe_lt_coe_iff] at hlt
    have hle_w : ((M + ⟪v, p⟫_ℝ : ℝ) : EReal) ≤ (w : EReal) := by
      rw [← hw_eq]; refine le_iInf fun lam ↦ le_iInf fun hlam ↦ ?_
      have h1 : (M : EReal) ≤ h_lam lam :=
        hM_eq ▸ iInf₂_le (f := fun (l : ℝ) (_ : 0 < l) ↦ h_lam l) lam hlam
      rw [EReal.coe_le_coe_iff] at h1
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    rw [EReal.coe_le_coe_iff] at hle_w; linarith

end RandomCoefficientKLDuality

/-! ### Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitnesses

private lemma gumbel_pos_of_open {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    0 < gumbelMeasure 0 1 U := by
  have hsupp : x ∈ (gumbelMeasure 0 1).support := by
    rw [support_gumbelMeasure zero_lt_one 0]; exact mem_univ _
  rw [Measure.mem_support_iff, Filter.frequently_smallSets] at hsupp
  obtain ⟨s, hs_sub, hs_pos⟩ := hsupp U (hU.mem_nhds hx)
  exact hs_pos.trans_le (measure_mono hs_sub)

private lemma pi_fin2_eq_map_prod (μ : Measure ℝ) [SigmaFinite μ] :
    (Measure.pi fun _ : Fin 2 ↦ μ) = (μ.prod μ).map (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : ((fun p : ℝ × ℝ ↦ ![p.1, p.2]) ⁻¹' Set.univ.pi s) = s 0 ×ˢ s 1 := by
    ext p; simp [Fin.forall_fin_two]
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

/-- **Non-vacuity witness 1**: the standard bivariate i.i.d. `Gumbel(0, 1)` MNL shock law
`F_mnl` on `EuclideanSpace ℝ (Fin 2)` satisfies Assumption 1 (`IsRumNominal F_mnl`). -/
theorem witness_isRumNominal_mnl :
    IsRumNominal ((Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)) where
  isProb := isProbabilityMeasure_gumbelPi 1
  ac_volume := by
    let _ : IsProbabilityMeasure (gumbelMeasure 0 1) :=
      isProbabilityMeasure_gumbelMeasure zero_lt_one 0
    have h1 : gumbelMeasure 0 1 ≪ (volume : Measure ℝ) := by
      rw [gumbelMeasure_eq_withDensity 0 1]; exact withDensity_absolutelyContinuous _ _
    have hm : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
    have hpi : (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) ≪
        (volume : Measure (Fin 2 → ℝ)) := by
      rw [pi_fin2_eq_map_prod, volume_pi, pi_fin2_eq_map_prod]; exact (h1.prod h1).map hm
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).map_eq]
    exact hpi.map (continuous_toLp_fin 2).measurable
  integrable_coord j := integrable_coord_gumbelPi 1 j
  support_eq_univ := by
    ext ε; simp only [mem_univ, iff_true]
    rw [Measure.mem_support_iff, Filter.frequently_smallSets]; intro U hU
    obtain ⟨W, hW_sub, hW_open, hεW⟩ := mem_nhds_iff.mp hU
    have hW' : IsOpen ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' W) :=
      hW_open.preimage (continuous_toLp_fin 2)
    obtain ⟨I, t, hIt, hIsub⟩ := isOpen_pi_iff.mp hW' ε.ofLp hεW
    let t' : Fin 2 → Set ℝ := fun i ↦ if i ∈ I then t i else Set.univ
    have hIsub' : Set.univ.pi t' ⊆
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' W := fun x hx ↦
      hIsub fun i hi ↦ by
        have hxi := hx i (mem_univ i); simp only [t', Finset.mem_coe.mp hi, ↓reduceIte] at hxi
        exact hxi
    refine ⟨W, hW_sub, ?_⟩
    let _ : IsProbabilityMeasure (gumbelMeasure 0 1) :=
      isProbabilityMeasure_gumbelMeasure zero_lt_one 0
    rw [Measure.map_apply (continuous_toLp_fin 2).measurable hW_open.measurableSet]
    have hpos : 0 < (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) (Set.univ.pi t') := by
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]; intro i _
      by_cases hi : i ∈ I
      · simp only [t', hi, ↓reduceIte]; exact (gumbel_pos_of_open (hIt i hi).1 (hIt i hi).2).ne'
      · simp [t', hi]
    exact hpos.trans_le (measure_mono hIsub')

/-- **Non-vacuity witness 2**: under the bivariate i.i.d. `Gumbel(0, 1)` MNL shock law `F_mnl`,
the KL moment-generating integrand `ε ↦ exp(H(u, ε) / λ)` is `F_mnl`-integrable for every
`u : EuclideanSpace ℝ (Fin 2)` and every `λ > 1`. -/
theorem witness_kl_mgf_finite_above_one (u : EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 1 < lam) :
    let F_mnl : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)
    Integrable (fun ε ↦ Real.exp (surplusKernel u ε / lam)) F_mnl := by
  intro F_mnl
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hcoord_mgf : ∀ j : Fin 2, Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (ε j / lam)) F_mnl := by
    intro j; have hemp := measurePreserving_eval_gumbel 2 j
    have hgumbel : Integrable (fun x : ℝ ↦ Real.exp (x / lam)) (gumbelMeasure 0 1) := by
      rw [gumbelMeasure_of_pos zero_lt_one 0]
      refine (integrable_map_measure (by fun_prop)
        (measurable_const.sub (measurable_const.mul Real.measurable_log)).aemeasurable).2 ?_
      have hq : -1 < -1 / lam := by
        rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hlam_pos).mpr hlam
      refine ((integrable_rpow_expMeasure_iff zero_lt_one (-1 / lam)).2 hq).congr ?_
      filter_upwards [ae_pos_expMeasure 1] with e he
      simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
      rw [Real.rpow_def_of_pos he]; congr 1; ring_nf
    have hcont_j : Continuous (fun ε : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (ε j / lam)) :=
      Real.continuous_exp.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).div_const lam)
    exact (integrable_map_measure hcont_j.aestronglyMeasurable
      (continuous_toLp_fin 2).aemeasurable).2
      ((hemp.integrable_comp hgumbel.aestronglyMeasurable).2 hgumbel)
  refine (((hcoord_mgf 0).const_mul (Real.exp (u 0 / lam))).add
      ((hcoord_mgf 1).const_mul (Real.exp (u 1 / lam)))).mono'
    (Real.continuous_exp.comp
      ((continuous_surplusKernel_right u).div_const lam)).aestronglyMeasurable ?_
  filter_upwards with ε; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  obtain ⟨j, hj⟩ := exists_eq_surplusKernel u ε; rw [← hj, add_div, Real.exp_add]; fin_cases j
  · exact le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  · exact le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

/-- **Non-vacuity witness 3**: for `F_mnl` on `EuclideanSpace ℝ (Fin 2)`, KL generator `rcmKlPhi`,
and robustness radius `ρ = 1`, `droSurplus rcmKlPhi F_mnl 1 u` is strictly finite (`⊥ < · < ⊤`)
and explicitly bracketed between `rumSurplus F_mnl u` and the `λ = 2` dual bound. -/
theorem witness_droSurplus_finite_and_bounded (u : EuclideanSpace ℝ (Fin 2)) :
    let F_mnl : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)
    ⊥ < droSurplus rcmKlPhi F_mnl 1 u ∧
      (rumSurplus F_mnl u : EReal) ≤ droSurplus rcmKlPhi F_mnl 1 u ∧
      droSurplus rcmKlPhi F_mnl 1 u ≤
        ((2 * 1 + 2 * Real.log (∫ ε, Real.exp (surplusKernel u ε / 2) ∂F_mnl) : ℝ) : EReal) ∧
      droSurplus rcmKlPhi F_mnl 1 u < ⊤ := by
  intro F_mnl; have hF : IsRumNominal F_mnl := witness_isRumNominal_mnl
  have _ : IsProbabilityMeasure F_mnl := hF.isProb
  have hlb : (rumSurplus F_mnl u : EReal) ≤ droSurplus rcmKlPhi F_mnl 1 u :=
    rumSurplus_le_droSurplus rcmKlPhi_one hF 1 u
  have hmgf : Integrable (fun ε ↦ Real.exp (surplusKernel u ε / 2)) F_mnl :=
    witness_kl_mgf_finite_above_one u (by norm_num : (1 : ℝ) < 2)
  let M : ℝ := ∫ ε, Real.exp (surplusKernel u ε / 2) ∂F_mnl
  have hM_pos : 0 < M := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hmgf]
    have hsupp : Function.support (fun ε ↦ Real.exp (surplusKernel u ε / 2)) = Set.univ := by
      ext ε; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  let mu : ℝ := 2 * Real.log M
  have heq : (fun ε ↦ Real.exp ((surplusKernel u ε - mu) / 2) - 1) =
      fun ε ↦ Real.exp (-mu / 2) * Real.exp (surplusKernel u ε / 2) - 1 := funext fun ε ↦ by
    rw [sub_div, ← Real.exp_add]; congr 2; ring
  have hint_phiStar : Integrable (fun ε ↦ Real.exp ((surplusKernel u ε - mu) / 2) - 1) F_mnl := by
    rw [heq]; exact (hmgf.const_mul _).sub (integrable_const 1)
  have hdual_le := droSurplus_le_dualObj isPhiDivGen_rcmKlPhi hF zero_le_one u
    (by norm_num : (0 : ℝ) ≤ 2) mu
  rw [dualObj_eq_coe_realDualObj isPhiDivGen_rcmKlPhi hF phiConj_rcmKlPhi 1 u
    (by norm_num : (0 : ℝ) < 2) mu hint_phiStar, realDualObj_def] at hdual_le
  have hval : 2 * 1 + mu + 2 * ∫ ε, (Real.exp ((surplusKernel u ε - mu) / 2) - 1) ∂F_mnl =
      2 * 1 + 2 * Real.log M := by
    rw [heq, integral_sub (hmgf.const_mul _) (integrable_const 1),
      integral_const_mul, integral_const]
    have hexp_mu : Real.exp (-mu / 2) = M⁻¹ := by
      have harg : -mu / 2 = -Real.log M := by dsimp [mu]; ring
      rw [harg, Real.exp_neg, Real.exp_log hM_pos]
    rw [hexp_mu]; simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp [M, mu]; rw [inv_mul_cancel₀ hM_pos.ne']; ring
  rw [hval] at hdual_le; exact ⟨(EReal.bot_lt_coe (rumSurplus F_mnl u)).trans_le hlb, hlb,
    hdual_le, hdual_le.trans_lt (EReal.coe_lt_top _)⟩

end NonVacuityWitnesses
attribute [nolint defsWithUnderscore] rcmInnerSurplus rcmExpNorm rcmKlPhi rcmDroSurplus
  rcmConj
end Papers.arxiv_2303_05888
end
end
