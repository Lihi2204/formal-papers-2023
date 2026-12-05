module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2311_16088.Model
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Limiting Spatial Scaling Constants for Long-Range First-Passage Percolation on the Torus

This module formalizes in Lean with standard Lean axioms the core Appendix (`sec:app`) definition,
Riemann-sum convergence, `p = ∞` evaluation, and incomplete-gamma integral representation of the
limiting spatial scaling constant `R(d, p, α)` from Remco van der Hofstad and Bas Lodewijks,
*Long-range first-passage percolation on the torus*, `arXiv:2311.16088`.
Special-function evaluations (`d = 2` Gauss hypergeometric closed form, `q → ∞` limit,
Gamma-maximum moment representation, and repaired Gamma-comparison identity) are formalized in
`Papers.«arxiv-2311.16088».LimitingConstantsSpecial`.

## Main declarations

* `Papers.«arxiv-2311.16088».limitingConstant`, `limitingConstant_zero_alpha`,
  `limitingConstant_pos`, `tendsto_torusRateSum_div_rpow`
* `Papers.«arxiv-2311.16088».integral_orderedSimplex_exp_neg_mul`, `limitingConstant_top`
* `Papers.«arxiv-2311.16088».limitingConstant_ofReal_eq_incompleteGamma_integral`,
  `integrableOn_rpow_mul_lowerIncompleteGamma_pow`, `integral_Ioi_rpow_mul_lowerIncompleteGamma_pow`

## Source correspondence

* Appendix A (`sec:app`, `eq:rn-b`, `eq:Rint`): `limitingConstant`, `limitingConstant_zero_alpha`,
  `limitingConstant_pos`, `tendsto_torusRateSum_div_rpow`.
* Appendix A (`eq:Iinfty`, `eq:Rinfty`): `integral_orderedSimplex_exp_neg_mul`,
  `limitingConstant_top`.
* Appendix A (`eq:finint`, `eq:intpart`): `limitingConstant_ofReal_eq_incompleteGamma_integral`,
  `integral_Ioi_rpow_mul_lowerIncompleteGamma_pow`.
-/

public section

open scoped ENNReal NNReal Topology
open Filter Function MeasureTheory

namespace Papers.arxiv_2311_16088

/-! ### 1. Limiting Constant `R(d, p, α)` and Riemann-Sum Convergence -/

/-- The limiting spatial scaling constant `R(d, p, α) = 2 ^ α * ∫ y in [0, 1]^d, ‖y‖_p ^ (-α)`. -/
noncomputable def limitingConstant (d : ℕ) (p : ℝ≥0∞) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ α * ∫ y in Set.Icc (0 : Fin d → ℝ) 1, ‖WithLp.toLp p y‖ ^ (-α)

theorem limitingConstant_def (d : ℕ) (p : ℝ≥0∞) (α : ℝ) : limitingConstant d p α =
    (2 : ℝ) ^ α * ∫ y in Set.Icc (0 : Fin d → ℝ) 1, ‖WithLp.toLp p y‖ ^ (-α) := by rfl

private theorem univ_pi_Ioo_ae_eq_Icc_fin {d : ℕ} (a b : Fin d → ℝ) :
    (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b :=
  Measure.univ_pi_Ioo_ae_eq_Icc

private theorem norm_eq_norm_toLp_top {d : ℕ} (hd : 1 ≤ d) (y : Fin d → ℝ) :
    ‖WithLp.toLp ⊤ y‖ = ‖y‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; rw [PiLp.norm_eq_ciSup, Pi.norm_def]
  exact le_antisymm (ciSup_le fun i ↦ norm_le_pi_norm y i)
    ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i ↦ norm_nonneg (y i))).mpr fun i ↦
      le_ciSup (f := fun j : Fin d ↦ ‖y j‖) (Finite.bddAbove_range _) i)

private theorem norm_le_norm_toLp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (y : Fin d → ℝ) :
    ‖y‖ ≤ ‖WithLp.toLp p y‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩; exact (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp p y))).mpr
    fun i ↦ PiLp.norm_apply_le (WithLp.toLp p y) i

private theorem norm_toLp_le_dim_mul_norm {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (y : Fin d → ℝ) : ‖WithLp.toLp p y‖ ≤ (d : ℝ) * ‖y‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hlip := (PiLp.lipschitzWith_toLp p (fun _ : Fin d ↦ ℝ)).dist_le_mul y 0
  simp only [WithLp.toLp_zero, dist_zero_right, Fintype.card_fin, NNReal.coe_rpow,
    NNReal.coe_natCast] at hlip
  have hexp : (1 / p).toReal ≤ 1 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]; rcases eq_or_ne p ⊤ with rfl | hp_top
    exacts [by simp, div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
      ENNReal.toReal_nonneg]
  exact hlip.trans (mul_le_mul_of_nonneg_right
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hexp)
    (norm_nonneg y))

private theorem norm_toLp_rpow_neg_le_norm_rpow_neg {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ}
    (hα₀ : 0 ≤ α) (y : Fin d → ℝ) : ‖WithLp.toLp p y‖ ^ (-α) ≤ ‖y‖ ^ (-α) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; by_cases hy : y = 0
  exacts [by subst hy; simp, Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy)
    (norm_le_norm_toLp hp y) (neg_nonpos.mpr hα₀)]

private theorem measurable_norm_toLp_rpow {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : ℝ) :
    Measurable fun y : Fin d → ℝ ↦ ‖WithLp.toLp p y‖ ^ s := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact (PiLp.continuous_toLp p (fun _ : Fin d ↦ ℝ)).norm.measurable.pow_const s

private theorem integrableOn_norm_rpow_neg_ball {d : ℕ} {α : ℝ} (hαd : α < (d : ℝ)) (R : ℝ) :
    IntegrableOn (fun y : Fin d → ℝ ↦ ‖y‖ ^ (-α)) (Metric.ball 0 R) volume :=
  TauCeti.integrableOn_norm_rpow_ball (E := Fin d → ℝ) (mu := volume)
    (by simpa [Module.finrank_fin_fun] using neg_lt_neg hαd)

private theorem integrableOn_norm_toLp_rpow_neg_Icc {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ}
    (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) (a b : Fin d → ℝ) :
    IntegrableOn (fun y : Fin d → ℝ ↦ ‖WithLp.toLp p y‖ ^ (-α)) (Set.Icc a b) volume := by
  have : Fact (1 ≤ p) := ⟨hp⟩; obtain ⟨R, hR⟩ := isCompact_Icc.isBounded.subset_ball (0 : Fin d → ℝ)
  refine ((integrableOn_norm_rpow_neg_ball hαd R).mono_set hR).mono'
    (measurable_norm_toLp_rpow hp (-α)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact norm_toLp_rpow_neg_le_norm_rpow_neg hp hα₀ y
/-- At `α = 0`, the limiting constant equals `1` in every dimension `d` and for every `p ≥ 1`. -/
theorem limitingConstant_zero_alpha (d : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    limitingConstant d p 0 = 1 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hterm : ∀ y : Fin d → ℝ, ‖WithLp.toLp p y‖ ^ (-(0 : ℝ)) = 1 := fun y ↦ by
    rw [neg_zero, ← Real.norm_of_nonneg (norm_nonneg (WithLp.toLp p y)), Real.rpow_zero]
  rw [limitingConstant_def, Real.rpow_zero, one_mul]; simp_rw [hterm]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc_pi_toReal (show (0
    : Fin d → ℝ) ≤ 1 from fun _ ↦ zero_le_one)]; simp
/-- For `1 ≤ d`, `1 ≤ p`, and `0 ≤ α < d`, `limitingConstant d p α` is strictly positive. -/
theorem limitingConstant_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα₀ : 0 ≤ α)
    (hαd : α < (d : ℝ)) : 0 < limitingConstant d p α := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [limitingConstant_def]; refine mul_pos (Real.rpow_pos_of_pos zero_lt_two α) ?_
  let a : Fin d → ℝ := fun _ ↦ 1 / 2
  have ha_le : a ≤ 1 := fun _ ↦ by norm_num [a]
  have hsub : Set.Icc a 1 ⊆ Set.Icc (0 : Fin d → ℝ) 1 :=
    Set.Icc_subset_Icc (fun _ ↦ by norm_num [a]) le_rfl
  have hint := integrableOn_norm_toLp_rpow_neg_Icc hp hα₀ hαd 0 1
  have hle_int : ∫ _y in Set.Icc a 1, ((d : ℝ) ^ (-α)) ≤ ∫ y in Set.Icc (0 : Fin d → ℝ) 1,
      ‖WithLp.toLp p y‖ ^ (-α) := by
    refine (setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc fun y hy ↦ ?_).trans (setIntegral_mono_set hint
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset)
    have hy0 : (1 / 2 : ℝ) ≤ ‖y ⟨0, hd⟩‖ := by
      rw [Real.norm_of_nonneg (le_trans (by norm_num [a]) (hy.1 ⟨0, hd⟩))]; exact hy.1 ⟨0, hd⟩
    have hy_pos : 0 < ‖WithLp.toLp p y‖ := lt_of_lt_of_le (by norm_num) (hy0.trans
      (PiLp.norm_apply_le (WithLp.toLp p y) ⟨0, hd⟩))
    have h1 : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_of_nonneg (le_trans (by norm_num [a]) (hy.1 i))]; exact hy.2 i
    exact Real.rpow_le_rpow_of_nonpos hy_pos ((norm_toLp_le_dim_mul_norm hd hp y).trans (by
      nlinarith [Nat.cast_nonneg (α := ℝ) d])) (neg_nonpos.mpr hα₀)
  refine lt_of_lt_of_le ?_ hle_int
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc_pi_toReal ha_le, show (∏ i :
    Fin d, ((1 : Fin d → ℝ) i - a i)) = (1 / 2 : ℝ) ^ d from
      (Finset.prod_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun _ _ ↦ by norm_num [a]).trans
        (by simp [one_div])]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by exact_mod_cast hd : (0 : ℝ) < d) (-α))
private def flipSign {d : ℕ} (ε : Fin d → Bool) (y : Fin d → ℝ) : Fin d → ℝ := fun i ↦ if ε i then
  -y i else y i
private theorem flipSign_involutive {d : ℕ} (ε : Fin d → Bool) :
    Function.Involutive (flipSign ε) := fun y ↦ by ext i; simp only [flipSign]; cases ε i <;> simp
private theorem measurable_flipSign {d : ℕ} (ε : Fin d → Bool) : Measurable (flipSign ε) :=
    Measurable.of_eval fun i ↦ by
    dsimp only [flipSign]; cases ε i; exacts [measurable_pi_apply i, (measurable_pi_apply i).neg]
private theorem measurePreserving_flipSign {d : ℕ} (ε : Fin d → Bool) : MeasurePreserving (flipSign
    ε) (volume : Measure (Fin d → ℝ)) volume := measurePreserving_pi (f := fun i (r : ℝ) ↦ if ε i
    then -r else r) _ _ fun i ↦ by
    cases ε i <;> [exact MeasurePreserving.id (volume : Measure ℝ);
      exact Measure.measurePreserving_neg (volume : Measure ℝ)]
private theorem norm_toLp_flipSign {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ε : Fin d → Bool) (y : Fin d →
    ℝ) : ‖WithLp.toLp p (flipSign ε y)‖ = ‖WithLp.toLp p y‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [PiLp.norm_eq_ciSup, flipSign]; congr 1; ext i; cases ε i <;> simp
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    simp only [PiLp.norm_eq_sum hpos, flipSign]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases ε i <;> simp
private theorem volume_coord_eq_zero {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) (c : ℝ) :
    volume ({y : Fin d → ℝ | y ∈ Set.Icc a b ∧ y i = c}) = 0 := by
  let s : Fin d → Set ℝ := fun j ↦ if j = i then {c} else Set.Icc (a j) (b j)
  refine measure_mono_null (t := Set.univ.pi s) (fun y ⟨hy, hyi⟩ j _ ↦ ?_) ?_
  · dsimp only [s]; split_ifs with hji; exacts [hji ▸ hyi, ⟨hy.1 j, hy.2 j⟩]
  · change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.univ.pi s) = 0
    rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [s])
private theorem integral_Icc_neg_eq_two_pow_mul_integral_Icc {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {α :
    ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {R : ℝ} (hR : 0 < R) : ∫ w in Set.Icc (fun _ : Fin d ↦ -R)
    (fun _ : Fin d ↦ R), ‖WithLp.toLp p w‖ ^ (-α) = (2 : ℝ) ^ d * ∫ y in Set.Icc (0 : Fin d → ℝ)
    (fun _ : Fin d ↦ R), ‖WithLp.toLp p y‖ ^ (-α) := by
  let _ := hR; let f : (Fin d → ℝ) → ℝ := fun w ↦ ‖WithLp.toLp p w‖ ^ (-α)
  let U : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo 0 R
  let V : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-R) R
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hV_meas : MeasurableSet V := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hU_int : Integrable (U.indicator f) volume := (integrable_indicator_iff hU_meas).mpr
    ((integrableOn_norm_toLp_rpow_neg_Icc hp hα₀ hαd 0 (fun _ ↦ R)).mono_set fun _ hy ↦ ⟨fun i ↦
    (hy i trivial).1.le, fun i ↦ (hy i trivial).2.le⟩)
  have h0_null : volume {w : Fin d → ℝ | w ∈ V ∧ ∃ i, w i = 0} = 0 := measure_mono_null (t := ⋃ i :
    Fin d, {w ∈ Set.Icc (fun _ : Fin d ↦ -R) (fun _ ↦ R) | w i = 0}) (fun w ⟨hwV, i, hi⟩ ↦
    Set.mem_iUnion.mpr ⟨i, ⟨⟨fun j ↦ (hwV j trivial).1.le, fun j ↦ (hwV j trivial).2.le⟩, hi⟩⟩)
    (measure_iUnion_null fun i ↦ volume_coord_eq_zero _ _ i 0)
  have hae : (fun w ↦ V.indicator f w) =ᵐ[volume] fun w ↦ ∑ ε : Fin d → Bool, (U.indicator f)
      (flipSign ε w) := by
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with w hw0
    by_cases hwV : w ∈ V
    · have hne0 : ∀ i, w i ≠ 0 := fun i hi ↦ hw0 ⟨hwV, i, hi⟩
      let ε₀ : Fin d → Bool := fun i ↦ decide (w i < 0)
      have hw_ε₀ : flipSign ε₀ w ∈ U := fun i _ ↦ by
        have hwi := hwV i trivial; dsimp [flipSign, ε₀]; by_cases hlt : w i < 0
        exacts [by simp [hlt, neg_pos.mpr hlt, neg_lt.mp hwi.1],
          by simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) (hne0 i).symm, hwi.2]]
      rw [Set.indicator_of_mem hwV, Finset.sum_eq_single ε₀]
      · rw [Set.indicator_of_mem hw_ε₀]; dsimp [f]; rw [norm_toLp_flipSign hp]
      · intro ε _ hε; refine Set.indicator_of_notMem (fun hU ↦ hε (funext fun i ↦ ?_)) _
        have hui := (hU i trivial).1; dsimp [flipSign, ε₀] at hui ⊢
        by_cases hlt : w i < 0 <;> cases hεi : ε i <;> simp_all; linarith
      · intro hnot; exact absurd (Finset.mem_univ ε₀) hnot
    · rw [Set.indicator_of_notMem hwV, eq_comm]
      refine Finset.sum_eq_zero fun ε _ ↦ Set.indicator_of_notMem (fun hU ↦ hwV fun i _ ↦ ?_) _
      have hui := hU i trivial; dsimp [flipSign] at hui
      cases hεi : ε i <;> simp only [hεi, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hui
      exacts [⟨by linarith, hui.2⟩, ⟨by linarith, by linarith⟩]
  let eFlip (ε : Fin d → Bool) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := ⟨(flipSign_involutive ε).toPerm,
    measurable_flipSign ε, measurable_flipSign ε⟩
  rw [← setIntegral_congr_set (univ_pi_Ioo_ae_eq_Icc_fin _ _), ← integral_indicator hV_meas,
    integral_congr_ae hae,
    integral_finsetSum Finset.univ (f := fun ε w ↦ (U.indicator f) (flipSign ε w)) fun ε _ ↦
      ((measurePreserving_flipSign ε).integrable_comp_emb (eFlip ε).measurableEmbedding).mpr hU_int]
  have horth : ∀ ε : Fin d → Bool, ∫ w, (U.indicator f) (flipSign ε w) = ∫ y in Set.Icc (0 : Fin d
      → ℝ) (fun _ ↦ R), f y := fun ε ↦ by
    rw [(measurePreserving_flipSign ε).integral_comp (eFlip ε).measurableEmbedding (U.indicator f),
      integral_indicator hU_meas]
    exact setIntegral_congr_set (univ_pi_Ioo_ae_eq_Icc_fin 0 (fun _ ↦ R))
  simp_rw [horth, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; rfl
private theorem integral_Icc_half_eq {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) : ∫ w in Set.Icc (0 :
    Fin d → ℝ) (fun _ : Fin d ↦ 1 / 2), ‖WithLp.toLp p w‖ ^ (-α) = (2 : ℝ) ^ (α - (d : ℝ)) * ∫ y in
    Set.Icc (0 : Fin d → ℝ) 1, ‖WithLp.toLp p y‖ ^ (-α) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let g : (Fin d → ℝ) → ℝ := (Set.Icc (0 : Fin d → ℝ) 1).indicator fun y ↦ ‖WithLp.toLp p y‖ ^ (-α)
  have hsmul := Measure.integral_comp_smul (μ := (volume : Measure (Fin d → ℝ))) g (2 : ℝ)
  rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul] at hsmul
  have hcomp : ∀ w : Fin d → ℝ, g ((2 : ℝ) • w) = (2 : ℝ) ^ (-α) * (Set.Icc (0 : Fin d → ℝ) (fun _
      ↦ 1 / 2)).indicator (fun z ↦ ‖WithLp.toLp p z‖ ^ (-α)) w := fun w ↦ by
    have hmem : (2 : ℝ) • w ∈ Set.Icc (0 : Fin d → ℝ) 1 ↔ w ∈ Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1 /
        2) := by
      simp only [Set.mem_Icc, Pi.le_def, Pi.smul_apply, Pi.zero_apply, Pi.one_apply, smul_eq_mul]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i]⟩⟩
    dsimp [g]; by_cases hw : w ∈ Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1 / 2)
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw,
        show WithLp.toLp p ((2 : ℝ) • w) = (2 : ℝ) • WithLp.toLp p w from rfl,
        norm_smul, Real.norm_of_nonneg zero_le_two, Real.mul_rpow zero_le_two (norm_nonneg _)]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw, mul_zero]
  simp_rw [hcomp] at hsmul
  rw [integral_const_mul, integral_indicator measurableSet_Icc, show ∫ y, g y = ∫ y in Set.Icc (0 :
    Fin d → ℝ) 1, ‖WithLp.toLp p y‖ ^ (-α) from integral_indicator measurableSet_Icc] at hsmul
  rw [(eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos zero_lt_two (-α)).ne').mpr hsmul, ← mul_assoc,
    ← Real.rpow_neg zero_le_two, neg_neg, ← Real.rpow_natCast 2 d, ← Real.rpow_neg zero_le_two, ←
    Real.rpow_add zero_lt_two, sub_eq_add_neg]
private theorem integral_Icc_neg_half_eq_limitingConstant {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ}
    (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) : ∫ w in Set.Icc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) (fun _ : Fin
    d ↦ (1 / 2 : ℝ)), ‖WithLp.toLp p w‖ ^ (-α) = limitingConstant d p α := by
  rw [show (fun _ : Fin d ↦ (-1 / 2 : ℝ)) = fun _ : Fin d ↦ -(1 / 2 : ℝ) by norm_num,
    integral_Icc_neg_eq_two_pow_mul_integral_Icc hp hα₀ hαd (by norm_num : (0 : ℝ) < 1 / 2),
    integral_Icc_half_eq hp α, ← mul_assoc, ← Real.rpow_natCast 2 d,
    ← Real.rpow_add zero_lt_two, add_sub_cancel, limitingConstant_def]
private noncomputable def latticeCube {d : ℕ} (m : ℕ) (x : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (((x i : ℝ) - 1 / 2) / (m : ℝ)) (((x i : ℝ) + 1 / 2) / (m : ℝ))
private theorem measurableSet_latticeCube {d : ℕ} (m : ℕ) (x : Fin d → ℤ) : MeasurableSet
  (latticeCube m x) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
private theorem mem_latticeCube_iff_floor {d m : ℕ} (hm : 0 < m) {x : Fin d → ℤ} {w : Fin d → ℝ} :
    w ∈ latticeCube m x ↔ ∀ i, ⌊(m : ℝ) * w i + 1 / 2⌋ = x i := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [latticeCube, Set.mem_univ_pi]; refine forall_congr' fun i ↦ ?_
  rw [Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hm_pos, lt_div_iff₀ hm_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private theorem pairwiseDisjoint_latticeCube {d m : ℕ} (hm : 0 < m) : Pairwise fun x y : Fin d → ℤ
    ↦ Disjoint (latticeCube m x) (latticeCube m y) := by
  intro x y hxy; refine Set.disjoint_left.mpr fun w hwx hwy ↦ hxy (funext fun i ↦ ?_)
  rw [← (mem_latticeCube_iff_floor hm).mp hwx i, (mem_latticeCube_iff_floor hm).mp hwy i]
private theorem volume_latticeCube_lt_top {d m : ℕ} (x : Fin d → ℤ) : volume (latticeCube m x) < ⊤
  := lt_of_le_of_lt (measure_mono (t := Set.Icc (fun i : Fin d ↦ ((x i : ℝ) - 1 / 2) / (m : ℝ))
  (fun i ↦ ((x i : ℝ) + 1 / 2) / (m : ℝ))) fun _ hw ↦ ⟨fun i ↦ (hw i trivial).1, fun i ↦ (hw i
  trivial).2.le⟩) isCompact_Icc.measure_lt_top
private theorem volume_real_latticeCube {d m : ℕ} (hm : 0 < m) (x : Fin d → ℤ) : volume.real
    (latticeCube m x) = ((m : ℝ) ^ d)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [latticeCube, measureReal_def, Real.volume_pi_Ico_toReal (fun _ ↦ div_le_div_of_nonneg_right
    (by linarith) hm_pos.le)]
  exact (Finset.prod_congr rfl (g := fun _ ↦ (m : ℝ)⁻¹) fun _ _ ↦ by field_simp; ring).trans
    (by simp)
private theorem abs_torusMinLift_le_half_real {d m : ℕ} [NeZero m] (u : DiscreteTorus d m) (i : Fin
    d) : |(torusMinLift u i : ℝ)| ≤ (m : ℝ) / 2 := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : ((torusMinLift u i).natAbs : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_le.mpr
    (natAbs_torusMinLift_le_half u i)
  have h2 : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
  linarith
/-- **Riemann-sum convergence of `torusRateSum`**: for `1 ≤ d`, `1 ≤ p`, and `0 ≤ α < d`,
`torusRateSum d m p α / (m^d)^{1 - α/d} → limitingConstant d p α` as `m → ∞`. -/
theorem tendsto_torusRateSum_div_rpow {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα₀ : 0
    ≤ α) (hαd : α < (d : ℝ)) : Filter.Tendsto (fun m : ℕ ↦ torusRateSum d m p α / ((m ^ d : ℝ) ^ (1
    - α / (d : ℝ)))) Filter.atTop (nhds (limitingConstant d p α)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rcases hα₀.eq_or_lt with rfl | hα_pos
  · rw [limitingConstant_zero_alpha d hp]
    have hcongr : (fun m : ℕ ↦ torusRateSum d m p 0 / ((m ^ d : ℝ) ^ (1 - (0 : ℝ) / (d : ℝ))))
        =ᶠ[Filter.atTop] fun m : ℕ ↦ 1 - ((m : ℝ) ^ d)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with m hm; have : NeZero m := ⟨by omega⟩
      have hm_pow_ne : ((m : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      rw [torusRateSum_zero_alpha hp, zero_div, sub_zero, Real.rpow_one]; field_simp
    refine Filter.Tendsto.congr' hcongr.symm ?_
    simpa using tendsto_const_nhds.sub (((tendsto_pow_atTop (by omega : d ≠ 0) : Tendsto (fun x : ℝ
      ↦ x ^ d) atTop atTop).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  · let stepFn : ℕ → (Fin d → ℝ) → ℝ := fun m w ↦ if hm : m = 0 then 0 else
      let _ : NeZero m := ⟨hm⟩
      ∑ u ∈ Finset.univ.erase (0 : DiscreteTorus d m), (latticeCube m (torusMinLift u)).indicator
        (fun _ ↦ ‖WithLp.toLp p (fun i ↦ (torusMinLift u i : ℝ) / (m : ℝ))‖ ^ (-α)) w
    let limFn : (Fin d → ℝ) → ℝ := (Set.Icc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 / 2 :
      ℝ))).indicator fun w ↦ ‖WithLp.toLp p w‖ ^ (-α)
    let domFn : (Fin d → ℝ) → ℝ := (Metric.ball (0 : Fin d → ℝ) 2).indicator fun w ↦ (3 / 2 : ℝ) ^
      α * ‖w‖ ^ (-α)
    have hdom_int : Integrable domFn volume := (integrable_indicator_iff measurableSet_ball).mpr
      ((integrableOn_norm_rpow_neg_ball hαd 2).const_mul _)
    have hstep_meas : ∀ m : ℕ, AEStronglyMeasurable (stepFn m) volume := fun m ↦ by
      by_cases hm : m = 0
      · simp [stepFn, hm, aestronglyMeasurable_const]
      · simp only [stepFn, hm, ↓reduceDIte]; have : NeZero m := ⟨hm⟩
        exact Finset.aestronglyMeasurable_fun_sum _ fun u _ ↦ aestronglyMeasurable_const.indicator
          (measurableSet_latticeCube m (torusMinLift u))
    have hstep_bound : ∀ m : ℕ, ∀ w : Fin d → ℝ, ‖stepFn m w‖ ≤ domFn w := fun m w ↦ by
      by_cases hm : m = 0
      · simp only [stepFn, hm, ↓reduceDIte, norm_zero, domFn]
        by_cases hw : w ∈ Metric.ball (0 : Fin d → ℝ) 2
        exacts [by rw [Set.indicator_of_mem hw]; positivity, by rw [Set.indicator_of_notMem hw]]
      · have : NeZero m := ⟨hm⟩; have hm_pos_nat : 0 < m := Nat.pos_of_ne_zero hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
        simp only [stepFn, hm, ↓reduceDIte]
        by_cases hex : ∃ u ∈ Finset.univ.erase (0 : DiscreteTorus d m), w ∈ latticeCube m
          (torusMinLift u)
        · rcases hex with ⟨u, hu, hwu⟩
          have hsum_eq : (∑ v ∈ Finset.univ.erase (0 : DiscreteTorus d m), (latticeCube m
              (torusMinLift v)).indicator (fun _ ↦ ‖WithLp.toLp p (fun i ↦ (torusMinLift v i : ℝ) /
              (m : ℝ))‖ ^ (-α)) w) = ‖WithLp.toLp p (fun i ↦ (torusMinLift u i : ℝ) / (m : ℝ))‖ ^
              (-α) := by
            rw [Finset.sum_eq_single u]
            · exact Set.indicator_of_mem hwu _
            · intro v _ hvu; exact Set.indicator_of_notMem (fun hwv ↦ Set.disjoint_left.mp
                (pairwiseDisjoint_latticeCube hm_pos_nat (torusMinLift_injective.ne hvu)) hwv hwu) _
            · intro hnot; exact absurd hu hnot
          rw [hsum_eq, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have hw_ball : w ∈ Metric.ball (0 : Fin d → ℝ) 2 := by
            rw [Metric.mem_ball, dist_zero_right]
            refine (pi_norm_lt_iff zero_lt_two).mpr fun i ↦ ?_
            have hwi := hwu i trivial; rw [Set.mem_Ico] at hwi
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos_nat
            have hlo := (div_le_iff₀ hm_pos).mp hwi.1; have hhi := (lt_div_iff₀ hm_pos).mp hwi.2
            have habs := abs_le.mp (abs_torusMinLift_le_half_real u i)
            rw [Real.norm_eq_abs, abs_lt]; constructor <;> nlinarith
          have hw_ne_zero : w ≠ 0 := fun hw0 ↦ by
            subst hw0; refine (Finset.mem_erase.mp hu).1 (torusMinLift_injective ?_)
            ext i; have hi := (mem_latticeCube_iff_floor hm_pos_nat).mp hwu i
            simp only [Pi.zero_apply, mul_zero, zero_add] at hi
            rw [← hi, torusMinLift_apply, Pi.zero_apply, ZMod.valMinAbs_zero]
            exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
          obtain ⟨i₀, hi₀⟩ : ∃ i₀, torusMinLift u i₀ ≠ 0 := by
            by_contra hall; push Not at hall
            exact (Finset.mem_erase.mp hu).1 (torusMinLift_injective (by
              ext i; rw [hall i, torusMinLift_apply, Pi.zero_apply, ZMod.valMinAbs_zero]))
          have h1_le_lift : (1 : ℝ) ≤ ‖fun i : Fin d ↦ (torusMinLift u i : ℝ)‖ :=
            (show (1 : ℝ) ≤ ‖(torusMinLift u i₀ : ℝ)‖ by
              rw [Real.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi₀).trans
              (norm_le_pi_norm (fun i : Fin d ↦ (torusMinLift u i : ℝ)) i₀)
          have hw_le : ‖w‖ ≤ (3 / 2 : ℝ) * ‖WithLp.toLp p (fun i ↦ (torusMinLift u i : ℝ) / (m :
              ℝ))‖ := by
            refine ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_).trans
              (mul_le_mul_of_nonneg_left (norm_le_norm_toLp hp _) (by positivity))
            have hwi := hwu i trivial; rw [Set.mem_Ico] at hwi
            have hlo := (div_le_iff₀ hm_pos).mp hwi.1; have hhi := (lt_div_iff₀ hm_pos).mp hwi.2
            have hcoord := abs_le.mp (show |(torusMinLift u i : ℝ)| ≤
                ‖fun j : Fin d ↦ (torusMinLift u j : ℝ)‖ by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin d ↦ (torusMinLift u j :
                ℝ)) i)
            have habs_w : |w i| * (m : ℝ) ≤ (3 / 2 : ℝ) * ‖fun j : Fin d ↦ (torusMinLift u j : ℝ)‖
                := by
              rcases le_or_gt 0 (w i) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;>
                linarith
            have hnorm_div : ‖fun j : Fin d ↦ (torusMinLift u j : ℝ) / (m : ℝ)‖ = ‖fun j : Fin d ↦
                (torusMinLift u j : ℝ)‖ / (m : ℝ) := by
              rw [show (fun j : Fin d ↦ (torusMinLift u j : ℝ) / (m : ℝ)) =
                (m : ℝ)⁻¹ • fun j : Fin d ↦ (torusMinLift u j : ℝ) by ext j; simp [div_eq_inv_mul],
                norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
            rwa [Real.norm_eq_abs, hnorm_div, mul_div_assoc', le_div_iff₀ hm_pos]
          dsimp [domFn]; rw [Set.indicator_of_mem hw_ball, mul_comm]
          have hpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hw_ne_zero) hw_le
            (neg_nonpos.mpr hα_pos.le)
          rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_neg (by positivity)] at hpow
          exact (inv_mul_le_iff₀' (Real.rpow_pos_of_pos (by positivity) α)).mp hpow
        · push Not at hex
          rw [Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem (hex v hv) _, norm_zero]
          dsimp [domFn]; by_cases hw : w ∈ Metric.ball (0 : Fin d → ℝ) 2
          exacts [by rw [Set.indicator_of_mem hw]; positivity, by rw [Set.indicator_of_notMem hw]]
    have hae_tendsto : ∀ᵐ w : Fin d → ℝ ∂volume, Filter.Tendsto (fun m ↦ stepFn m w) Filter.atTop
        (nhds (limFn w)) := by
      let B := Set.Icc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) (fun _ : Fin d ↦ (1 / 2 : ℝ))
      let U := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
      have hBU_null : volume (B \ U) = 0 := (ae_eq_set.mp (univ_pi_Ioo_ae_eq_Icc_fin (fun _ : Fin d
        ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))).symm).1
      have h0_null : volume ({0} : Set (Fin d → ℝ)) = 0 := measure_mono_null (s := {0}) (t := {w :
        Fin d → ℝ | w ∈ Set.Icc 0 1 ∧ w ⟨0, hd⟩ = 0}) (by rintro w rfl; exact ⟨⟨le_rfl, fun _ ↦
        zero_le_one⟩, rfl⟩) (volume_coord_eq_zero 0 1 ⟨0, hd⟩ 0)
      filter_upwards [compl_mem_ae_iff.mpr (measure_union_null hBU_null h0_null)] with w hwE
      by_cases hwB : w ∈ B
      · have hwU : w ∈ U := by by_contra hnot; exact hwE (Or.inl ⟨hwB, hnot⟩)
        have hw0 : w ≠ 0 := fun h0 ↦ hwE (Or.inr h0); dsimp [limFn]; rw [Set.indicator_of_mem hwB]
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 := Function.ne_iff.mp hw0
        let δ : ℝ := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i ↦ 1 / 2 - |w i|
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by
          have hi := hwU i trivial; rw [Set.mem_Ioo] at hi
          linarith [abs_lt.mpr ⟨(by linarith : -(1 / 2 : ℝ) < w i), hi.2⟩]
        have hstep_eq : (fun m ↦ stepFn m w) =ᶠ[Filter.atTop] fun m : ℕ ↦ ‖WithLp.toLp p (fun i ↦
            (⌊(m : ℝ) * w i + 1 / 2⌋ : ℝ) / (m : ℝ))‖ ^ (-α) := by
          filter_upwards [(eventually_ge_atTop 1).and
            ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / δ)).and
            (tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / |w i₀|)))] with m ⟨hm1, hmδ, hmw⟩
          have hm0 : m ≠ 0 := by omega
          have : NeZero m := ⟨hm0⟩; have hm_pos : 0 < m := by omega
          let x : Fin d → ℤ := fun i ↦ ⌊(m : ℝ) * w i + 1 / 2⌋
          let u : DiscreteTorus d m := fun i ↦ (x i : ZMod m)
          have hlift_eq : torusMinLift u = x := by
            ext i; rw [torusMinLift_apply]
            have hδi : δ ≤ 1 / 2 - |w i| := Finset.inf'_le _ (Finset.mem_univ i)
            have h1 : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hmδ
            have habs_wi := abs_le.mp (le_refl |w i|)
            have hfl_lo : (m : ℝ) * w i - 1 / 2 < (x i : ℝ) := by
              have := Int.lt_floor_add_one ((m : ℝ) * w i + 1 / 2); dsimp [x]; linarith
            have hfl_hi : (x i : ℝ) ≤ (m : ℝ) * w i + 1 / 2 := Int.floor_le _
            exact (ZMod.valMinAbs_spec (u i) (x i)).mpr ⟨rfl,
              by exact_mod_cast (show -(m : ℝ) < (x i : ℝ) * 2 by nlinarith),
              by exact_mod_cast (show (x i : ℝ) * 2 ≤ (m : ℝ) by nlinarith)⟩
          have hu_ne : u ≠ 0 := fun hu0 ↦ by
            have hx0 : x i₀ = 0 := by
              have := congr_fun hlift_eq i₀
              rw [hu0, torusMinLift_apply, Pi.zero_apply, ZMod.valMinAbs_zero] at this
              exact this.symm
            have h1 : 1 < (m : ℝ) * |w i₀| := (div_lt_iff₀ (abs_pos.mpr hi₀)).mp hmw
            have hfl1 : (x i₀ : ℝ) ≤ (m : ℝ) * w i₀ + 1 / 2 := Int.floor_le _
            have hfl2 : (m : ℝ) * w i₀ - 1 / 2 < (x i₀ : ℝ) := by
              have := Int.lt_floor_add_one ((m : ℝ) * w i₀ + 1 / 2); dsimp [x]; linarith
            rw [hx0, Int.cast_zero] at hfl1 hfl2
            rcases lt_or_gt_of_ne hi₀ with hneg | hpos <;> [rw [abs_of_neg hneg] at h1; rw
              [abs_of_pos hpos] at h1] <;> linarith
          have hwu : w ∈ latticeCube m (torusMinLift u) := by
            rw [hlift_eq, mem_latticeCube_iff_floor hm_pos]; intro _; rfl
          simp only [stepFn, hm0, ↓reduceDIte]; rw [Finset.sum_eq_single u]
          · rw [Set.indicator_of_mem hwu, hlift_eq]
          · intro v _ hvu; exact Set.indicator_of_notMem (fun hwv ↦ Set.disjoint_left.mp
              (pairwiseDisjoint_latticeCube hm_pos (torusMinLift_injective.ne hvu)) hwv hwu) _
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩) hnot
        refine Filter.Tendsto.congr' hstep_eq.symm ?_
        have hvec_tendsto : Filter.Tendsto (fun m : ℕ ↦ fun i : Fin d ↦ (⌊(m : ℝ) * w i + 1 / 2⌋ :
            ℝ) / (m : ℝ)) Filter.atTop (nhds w) := by
          rw [tendsto_pi_nhds]; intro i
          have hinv0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (by simpa using (tendsto_const_nhds (x := w i)).sub hinv0)
            (by simpa using (tendsto_const_nhds (x := w i)).add hinv0) ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with m hm1
            have hm_pos : (0 : ℝ) < m := by positivity
            have hfl := Int.lt_floor_add_one ((m : ℝ) * w i + 1 / 2)
            rw [le_div_iff₀ hm_pos, sub_mul, inv_mul_cancel₀ hm_pos.ne']; linarith
          · filter_upwards [eventually_ge_atTop 1] with m hm1
            have hm_pos : (0 : ℝ) < m := by positivity
            have hfl : (⌊(m : ℝ) * w i + 1 / 2⌋ : ℝ) ≤ (m : ℝ) * w i + 1 / 2 := Int.floor_le _
            rw [div_le_iff₀ hm_pos, add_mul, inv_mul_cancel₀ hm_pos.ne']; linarith
        have hnorm_pos : 0 < ‖WithLp.toLp p w‖ := lt_of_lt_of_le (norm_pos_iff.mpr hw0)
          (norm_le_norm_toLp hp w)
        exact (Real.continuousAt_rpow_const _ (-α) (Or.inl hnorm_pos.ne')).tendsto.comp
          ((PiLp.continuous_toLp p (fun _ : Fin d ↦ ℝ)).norm.tendsto w |>.comp hvec_tendsto)
      · dsimp [limFn]; rw [Set.indicator_of_notMem hwB]
        have hnot_all : ¬ ∀ i : Fin d, -1 / 2 ≤ w i ∧ w i ≤ 1 / 2 := fun hall ↦ hwB ⟨fun i ↦ (hall
          i).1, fun i ↦ (hall i).2⟩
        push Not at hnot_all; obtain ⟨i₀, hi₀⟩ := hnot_all
        have habs_gt : 1 / 2 < |w i₀| := by
          rw [lt_abs]; by_cases h1 : -1 / 2 ≤ w i₀; exacts [Or.inl (hi₀ h1), Or.inr (by linarith)]
        have hzero_ev : (fun m ↦ stepFn m w) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_gt_atTop (1
            / (|w i₀| - 1 / 2))] with m hm1 hmgap
          have hm0 : m ≠ 0 := by omega
          have : NeZero m := ⟨hm0⟩; have hm_pos : (0 : ℝ) < m := by positivity
          simp only [stepFn, hm0, ↓reduceDIte]
          refine Finset.sum_eq_zero fun u _ ↦ Set.indicator_of_notMem (fun hwu ↦ ?_) _
          have hwi := hwu i₀ trivial; rw [Set.mem_Ico] at hwi
          have hlo := (div_le_iff₀ hm_pos).mp hwi.1; have hhi := (lt_div_iff₀ hm_pos).mp hwi.2
          have hlift_le := abs_le.mp (abs_torusMinLift_le_half_real u i₀)
          have h1 := (div_lt_iff₀ (sub_pos.mpr habs_gt)).mp hmgap
          rcases le_or_gt 0 (w i₀) with hw_pos | hw_neg <;> [rw [abs_of_nonneg hw_pos] at h1; rw
            [abs_of_neg hw_neg] at h1] <;> linarith
        exact Filter.Tendsto.congr' hzero_ev.symm tendsto_const_nhds
    have hint_tendsto := MeasureTheory.tendsto_integral_of_dominated_convergence domFn hstep_meas
      hdom_int (fun m ↦ ae_of_all _ (hstep_bound m)) hae_tendsto
    rw [show ∫ w, limFn w = limitingConstant d p α by
      dsimp [limFn]; rw [integral_indicator measurableSet_Icc,
        integral_Icc_neg_half_eq_limitingConstant hp hα_pos.le hαd]] at hint_tendsto
    refine hint_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm0 : m ≠ 0 := by omega
    have : NeZero m := ⟨hm0⟩; have hm_pos : 0 < m := by omega
    have hm_rpos : (0 : ℝ) < m := by positivity
    simp only [stepFn, hm0, ↓reduceDIte]
    rw [integral_finsetSum _ fun u _ ↦ (integrable_indicator_iff (measurableSet_latticeCube m
      (torusMinLift u))).mpr (integrableOn_const (hs := (volume_latticeCube_lt_top _).ne)),
      torusRateSum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_indicator (measurableSet_latticeCube m (torusMinLift u)), setIntegral_const,
      smul_eq_mul, volume_real_latticeCube hm_pos, torusNorm_eq_minLift hp u, show WithLp.toLp p
      (fun i : Fin d ↦ (torusMinLift u i : ℝ) / (m : ℝ)) =
        (m : ℝ)⁻¹ • WithLp.toLp p (fun i : Fin d ↦ ((u i).valMinAbs : ℝ)) by
        ext i; simp [torusMinLift_apply, div_eq_inv_mul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_rpos.le),
      Real.mul_rpow (inv_nonneg.mpr hm_rpos.le) (norm_nonneg _), Real.inv_rpow hm_rpos.le,
      Real.rpow_neg hm_rpos.le, inv_inv,
      show ((m ^ d : ℝ) ^ (1 - α / (d : ℝ))) = ((m : ℝ) ^ d) * (m : ℝ) ^ (-α) by
        rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm_rpos.le, ← Real.rpow_add hm_rpos]
        congr 1; field_simp; ring,
      Real.rpow_neg hm_rpos.le]
    field_simp [hm_rpos.ne', (Real.rpow_pos_of_pos hm_rpos α).ne']
/-! ### 2. Supremum-Norm (`p = ∞`) Closed Form and Ordered-Simplex Integral -/
private theorem strictMono_perm_eq_refl {d : ℕ} {τ : Equiv.Perm (Fin d)} (hτ : StrictMono τ) (hτs :
    StrictMono τ.symm) : τ = Equiv.refl (Fin d) := by
  have hle : ∀ (π : Equiv.Perm (Fin d)), StrictMono π → ∀ (n : ℕ) (hn : n < d), n ≤ (π ⟨n, hn⟩).1
      := fun π hπ n ↦ by
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn; have := ih (Nat.lt_of_succ_lt hn)
      have : (π ⟨n, Nat.lt_of_succ_lt hn⟩).1 < (π ⟨n + 1, hn⟩).1 := hπ (Nat.lt_succ_self n); omega
  ext i; exact le_antisymm (by simpa using hle τ.symm hτs (τ i).1 (τ i).2) (hle τ hτ i.1 i.2)
/-- Exact evaluation of the ordered-simplex exponential integral: for `1 ≤ d` and `0 < t`, `∫_{1 ≥
y_0 ≥ ⋯ ≥ y_{d-1} ≥ 0} exp(-t y_0) dy = t^{-d} (1 - ∑_{j=0}^{d-1} e^{-t} t^j / j!)`. -/
theorem integral_orderedSimplex_exp_neg_mul {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) : ∫ y in {y :
  Fin d → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Antitone y},
        Real.exp (-t * y ⟨0, by omega⟩) =
      t ^ (-(d : ℝ)) * (1 - ∑ j ∈ Finset.range d, Real.exp (-t) * t ^ j / (j.factorial : ℝ)) := by
  let S : Set (Fin d → ℝ) := {y : Fin d → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Antitone y}
  let Q : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1
  let Inj : Set (Fin d → ℝ) := {y : Fin d → ℝ | Function.Injective y}
  let S' : Set (Fin d → ℝ) := S ∩ Inj; let Q' : Set (Fin d → ℝ) := Q ∩ Inj
  let A' : Equiv.Perm (Fin d) → Set (Fin d → ℝ) := fun σ ↦ {y ∈ Q' | Antitone (y ∘ σ)}
  have hInj_meas : MeasurableSet Inj := by
    rw [show Inj = (⋃ (i : Fin d) (j : Fin d) (_ : i ≠ j), {y : Fin d → ℝ | y i = y j})ᶜ by
      ext y; simp only [Inj, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      exact ⟨fun hinj i j hij h ↦ hij (hinj h),
        fun h i j hij ↦ by by_contra hne; exact h i j hne hij⟩]
    exact (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  have hS_meas : MeasurableSet S := by
    rw [show S = Q ∩ ⋂ (i : Fin d) (j : Fin d) (_ : i ≤ j), {y : Fin d → ℝ | y j ≤ y i} by
      ext y; simp [S, Q, Set.mem_Icc, Pi.le_def, forall_and, Antitone]]
    exact measurableSet_Icc.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply j) (measurable_pi_apply
      i))
  have hS'_meas : MeasurableSet S' := hS_meas.inter hInj_meas
  let permEquiv (σ : Equiv.Perm (Fin d)) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ).symm
  have hperm_apply : ∀ (σ : Equiv.Perm (Fin d)) (y : Fin d → ℝ) (i : Fin d), permEquiv σ y i = y (σ
    i) := fun _ _ _ ↦ rfl
  have hpre : ∀ σ : Equiv.Perm (Fin d), permEquiv σ ⁻¹' S' = A' σ := fun σ ↦ by
    ext y; simp only [Set.mem_preimage, S', A', Q', S, Q, Inj, Set.mem_inter_iff, Set.mem_Icc,
      Pi.le_def, Pi.zero_apply, Pi.one_apply, Set.mem_ofPred_eq, hperm_apply]
    refine ⟨fun ⟨⟨h01, ha⟩, hinj⟩ ↦ ⟨⟨⟨fun i ↦ by simpa using (h01 (σ.symm i)).1,
      fun i ↦ by simpa using (h01 (σ.symm i)).2⟩, fun i j hij ↦ ?_⟩, ha⟩,
      fun ⟨⟨⟨h0, h1⟩, hinj⟩, ha⟩ ↦ ⟨⟨fun i ↦ ⟨h0 (σ i), h1 (σ i)⟩, ha⟩, hinj.comp σ.injective⟩⟩
    exact σ.symm.injective (hinj (by simpa [hperm_apply] using hij))
  have hA'_meas : ∀ σ : Equiv.Perm (Fin d), MeasurableSet (A' σ) := fun σ ↦ by
    rw [← hpre σ]; exact hS'_meas.preimage (permEquiv σ).measurable
  have hdiag_null : ∀ {i j : Fin d}, i ≠ j → volume {y ∈ Q | y i = y j} = 0 := fun {i j} hij ↦ by
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hprob : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
    have hpi : Measure.pi (fun _ : Fin d ↦ μ₁) = volume.restrict Q := by
      rw [show Q = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 by
        ext y; simp [Q, Set.mem_Icc, Pi.le_def], ← Measure.restrict_pi_pi]; rfl
    have hev : MeasurableSet {y : Fin d → ℝ | y i = y j} := measurableSet_eq_fun
      (measurable_pi_apply i) (measurable_pi_apply j)
    have h1 : (Measure.pi fun _ : Fin d ↦ μ₁) {y : Fin d → ℝ | y i = y j} = 0 := by
      rw [← lintegral_indicator_one hev, ← TauCeti.lintegral_pi_update (fun _ : Fin d ↦ μ₁)
        (measurable_one.indicator hev) i]
      have hinner : ∀ x : Fin d → ℝ, (∫⁻ a, ({y : Fin d → ℝ | y i = y j}.indicator (1 : (Fin d → ℝ)
          → ℝ≥0∞)) (Function.update x i a) ∂μ₁) = 0 := fun x ↦ by
        rw [show (fun a : ℝ ↦ ({y : Fin d → ℝ | y i = y j}.indicator
            (1 : (Fin d → ℝ) → ℝ≥0∞)) (Function.update x i a)) = ({x j} : Set ℝ).indicator 1 by
          ext a; by_cases ha : a = x j <;> [subst ha; skip] <;> simp [*, Function.update_self,
            Function.update_of_ne hij.symm],
          lintegral_indicator_one (measurableSet_singleton _)]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x j}).trans_eq (by simp))
      simp [hinner]
    rwa [hpi, Measure.restrict_apply hev, Set.inter_comm] at h1
  have hQ_diff_null : volume (Q \ Inj) = 0 := measure_mono_null (t := ⋃ (i : Fin d) (j : Fin d) (_
      : i ≠ j), {y ∈ Q | y i = y j}) (fun y ⟨hyQ, hnot⟩ ↦ by
        dsimp only [Inj] at hnot; rw [Set.mem_ofPred_eq, Function.Injective] at hnot
        push Not at hnot; rcases hnot with ⟨i, j, hij_eq, hij_ne⟩
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij_ne, hyQ,
          hij_eq⟩⟩⟩)
      (measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hij ↦
        hdiag_null hij)
  have hQ'_ae : Q' =ᵐ[volume] Q := ae_eq_set.mpr ⟨by simp [Q', Set.sdiff_eq_empty.mpr
    Set.inter_subset_left], measure_mono_null (t := Q \ Inj) (fun _ h ↦ ⟨h.1, fun hi ↦ h.2 ⟨h.1,
    hi⟩⟩) hQ_diff_null⟩
  have hS'_ae : S' =ᵐ[volume] S := ae_eq_set.mpr ⟨by simp [S', Set.sdiff_eq_empty.mpr
    Set.inter_subset_left], measure_mono_null (t := Q \ Inj) (fun _ h ↦ ⟨⟨fun i ↦ (h.1.1 i).1, fun
    i ↦ (h.1.1 i).2⟩, fun hi ↦ h.2 ⟨h.1, hi⟩⟩) hQ_diff_null⟩
  have hdisj : Pairwise (Disjoint on A') := fun σ₁ σ₂ hne ↦ Set.disjoint_left.mpr fun y h1 h2 ↦
    hne <| by
      have hs1 : StrictAnti (y ∘ σ₁) := h1.2.strictAnti_of_injective (h1.1.2.comp σ₁.injective)
      have hs2 : StrictAnti (y ∘ σ₂) := h2.2.strictAnti_of_injective (h1.1.2.comp σ₂.injective)
      let τ : Equiv.Perm (Fin d) := σ₁.trans σ₂.symm
      have hτ : StrictMono τ := fun a b hab ↦ by
        by_contra hle; have hge := h2.2 (not_lt.mp hle)
        simp only [Function.comp_apply, τ, Equiv.coe_trans, Equiv.apply_symm_apply] at hge
        exact not_lt.mpr hge (hs1 hab)
      have hτs : StrictMono τ.symm := fun a b hab ↦ by
        by_contra hle; have hge := h1.2 (not_lt.mp hle)
        simp only [Function.comp_apply, τ, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply] at hge; exact not_lt.mpr hge (hs2 hab)
      have hid := strictMono_perm_eq_refl hτ hτs
      exact Equiv.ext fun i ↦ by simpa [τ] using congr_arg σ₂ (Equiv.congr_fun hid i)
  have hU_eq : (⋃ σ : Equiv.Perm (Fin d), A' σ) = Q' := by
    ext y; simp only [Set.mem_iUnion, A', Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.1, fun hyQ' ↦ ⟨Tuple.sort (fun i ↦ -y i), hyQ', fun i j hij ↦ by
      simpa only [Function.comp_apply, neg_le_neg_iff] using Tuple.monotone_sort (fun k ↦ -y k)
        hij⟩⟩
  let F : (Fin d → ℝ) → ℝ := fun y ↦ Real.exp (-t * ‖y‖)
  have hF_int : IntegrableOn F Q volume := (Real.continuous_exp.comp (continuous_const.mul
    continuous_norm)).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hsum_A : ∫ y in Q, F y = ∑ σ : Equiv.Perm (Fin d), ∫ y in A' σ, F y := by
    rw [← setIntegral_congr_set hQ'_ae, ← hU_eq, integral_iUnion_fintype hA'_meas hdisj fun σ ↦
      hF_int.mono_set fun y hy ↦ hy.1.1]
  have hperm_int : ∀ σ : Equiv.Perm (Fin d),
      ∫ y in A' σ, F y = ∫ y in S, Real.exp (-t * y ⟨0, by omega⟩) := fun σ ↦ by
    have hmp : MeasurePreserving (permEquiv σ) volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) σ).symm
    have hFe : ∀ y ∈ S, F y = Real.exp (-t * y ⟨0, by omega⟩) := fun y hy ↦ by
      dsimp [F]; congr 2; exact le_antisymm
        ((pi_norm_le_iff_of_nonneg (hy.1 ⟨0, by omega⟩).1).mpr fun i ↦ by
          rw [Real.norm_of_nonneg (hy.1 i).1]
          exact hy.2 (show (⟨0, by omega⟩ : Fin d) ≤ i from Nat.zero_le i.1))
        (by rw [← Real.norm_of_nonneg (hy.1 ⟨0, by omega⟩).1]; exact norm_le_pi_norm y _)
    have hF_perm : ∀ y : Fin d → ℝ, F (permEquiv σ y) = F y := fun y ↦ by
      dsimp [F]; congr 2; exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i ↦
        norm_le_pi_norm y (σ i))
        ((pi_norm_le_iff_of_nonneg (norm_nonneg (permEquiv σ y))).mpr fun i ↦ by
          simpa [hperm_apply] using norm_le_pi_norm (permEquiv σ y) (σ.symm i))
    rw [← setIntegral_congr_fun hS_meas hFe, ← setIntegral_congr_set hS'_ae, ←
      hmp.setIntegral_preimage_emb (permEquiv σ).measurableEmbedding F S', hpre σ]
    exact setIntegral_congr_fun (hA'_meas σ) fun y _ ↦ (hF_perm y).symm
  simp_rw [hperm_int, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hsum_A
  have hQ_eval : ∫ y in Q, F y = (d.factorial : ℝ) * (t ^ (-(d : ℝ)) * (1 - ∑ j ∈ Finset.range d,
      Real.exp (-t) * t ^ j / (j.factorial : ℝ))) := by
    have hpoint : ∀ y ∈ Q, F y = Real.exp (-t) + ∫ r in Set.Icc (0 : ℝ) 1, (Set.Icc (‖y‖)
        1).indicator (fun r ↦ t * Real.exp (-t * r)) r := fun y hy ↦ by
      have hy1 : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        rw [Real.norm_of_nonneg (hy.1 i)]; exact hy.2 i
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc
        (norm_nonneg y) le_rfl), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        hy1, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ -Real.exp (-t * r)) (f'
        := fun r ↦ t * Real.exp (-t * r)) (fun r _ ↦ (((hasDerivAt_id r).const_mul
        (-t)).exp.neg).congr_deriv (by dsimp; ring)) ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
        mul_one]; dsimp [F]; ring
    have hQ_fin : Fact (volume Q < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hI_fin : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    let K : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ if ‖p.1‖ ≤ p.2 then t * Real.exp (-t * p.2) else 0
    have hK_meas : Measurable K := Measurable.ite (measurableSet_le (continuous_norm.comp
      continuous_fst).measurable measurable_snd) (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_snd))) measurable_const
    have hK_int : Integrable K ((volume.restrict Q).prod (volume.restrict (Set.Icc 0 1))) := by
      refine (integrable_const t).mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      simp only [K, Real.norm_eq_abs]; split_ifs with hle_p
      · have hp2 : 0 ≤ p.2 := (norm_nonneg p.1).trans hle_p; rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr (by nlinarith))
      · simp [ht.le]
    have hK_ind : ∀ y : Fin d → ℝ, ∫ r in Set.Icc (0 : ℝ) 1, (Set.Icc (‖y‖) 1).indicator (fun r ↦ t
        * Real.exp (-t * r)) r = ∫ r in Set.Icc (0 : ℝ) 1, K (y, r) := fun y ↦
        setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
        dsimp [K]; by_cases hyr : ‖y‖ ≤ r
        exacts [by rw [Set.indicator_of_mem (s := Set.Icc (‖y‖) 1) ⟨hyr, (Set.mem_Icc.mp hr).2⟩,
          ite_eq_left hyr], by
          rw [Set.indicator_of_notMem (s := Set.Icc (‖y‖) 1) (fun h ↦ hyr h.1), ite_eq_right hyr]]
    rw [setIntegral_congr_fun measurableSet_Icc hpoint, integral_add (integrableOn_const (hs :=
      isCompact_Icc.measure_lt_top.ne)) (hK_int.integral_prod_left.congr (ae_of_all _ fun y ↦
      (hK_ind y).symm))]
    have hconst_Q : ∫ _y in Q, Real.exp (-t) = Real.exp (-t) := by
      dsimp only [Q]; rw [setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Icc_pi_toReal (show (0 : Fin d → ℝ) ≤ 1 from fun _ ↦ zero_le_one)]; simp
    have hswap : ∫ y in Q, ∫ r in Set.Icc (0 : ℝ) 1, (Set.Icc (‖y‖) 1).indicator (fun r ↦ t *
        Real.exp (-t * r)) r = ∫ r in Set.Icc (0 : ℝ) 1, ∫ y in Q, K (y, r) := by
      simp_rw [hK_ind]; exact integral_integral_swap hK_int
    have hslice : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∫ y in Q, K (y, r) = r ^ d * (t * Real.exp (-t * r)) :=
        fun r hr ↦ by
      have hind_Q : ∀ y ∈ Q, K (y, r) = (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ r)).indicator (fun _ ↦ t
          * Real.exp (-t * r)) y := fun y hy ↦ by
        have hiff : ‖y‖ ≤ r ↔ y ∈ Set.Icc (0 : Fin d → ℝ) (fun _ ↦ r) := by
          rw [pi_norm_le_iff_of_nonneg (Set.mem_Icc.mp hr).1, Set.mem_Icc, Pi.le_def, Pi.le_def]
          exact ⟨fun h ↦ ⟨hy.1, fun i ↦ by simpa [Real.norm_of_nonneg (hy.1 i)] using h i⟩,
            fun ⟨_, h⟩ i ↦ by rw [Real.norm_of_nonneg (hy.1 i)]; exact h i⟩
        dsimp [K]; by_cases hyr : ‖y‖ ≤ r
        exacts [by rw [ite_eq_left hyr, Set.indicator_of_mem (hiff.mp hyr)],
          by rw [ite_eq_right hyr, Set.indicator_of_notMem (mt hiff.mpr hyr)]]
      rw [setIntegral_congr_fun measurableSet_Icc hind_Q, setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc le_rfl fun _ ↦ (Set.mem_Icc.mp hr).2),
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc_pi_toReal (show (0 : Fin d
        → ℝ) ≤ fun _ ↦ r from fun _ ↦ (Set.mem_Icc.mp hr).1)]; simp
    have h1d : ∫ r in Set.Icc (0 : ℝ) 1, r ^ d * (t * Real.exp (-t * r)) = t ^ (-(d : ℝ)) *
        TauCeti.lowerIncompleteGamma (d + 1 : ℕ) t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hfactor : ∀ r : ℝ, r ^ d * (t * Real.exp (-t * r)) = t ^ (1 - (d : ℝ)) * ((t * r) ^ d *
          Real.exp (-(t * r))) := fun r ↦ by
        rw [mul_pow, neg_mul]
        have ht_pow : t ^ (1 - (d : ℝ)) * t ^ d = t := by
          rw [← Real.rpow_natCast t d, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
        calc r ^ d * (t * Real.exp (-(t * r)))
            = (t ^ (1 - (d : ℝ)) * t ^ d) * r ^ d * Real.exp (-(t * r)) := by rw [ht_pow]; ring
          _ = _ := by ring
      simp_rw [hfactor]; rw [intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ u ^ d * Real.exp (-u)) (a
        := (0 : ℝ)) (b := 1) ht.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [hcomp, TauCeti.lowerIncompleteGamma_eq_integral ht.le, show (∫ x in (0 : ℝ)..t, x ^ d *
        Real.exp (-x)) = ∫ x in (0 : ℝ)..t, x ^ (((d + 1 : ℕ) : ℝ) - 1) * Real.exp (-x) from
            intervalIntegral.integral_congr fun _ _ ↦ by
              rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast], ← mul_assoc]; congr 1
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
    have herlang : Real.exp (-t) + t ^ (-(d : ℝ)) * TauCeti.lowerIncompleteGamma (d + 1 : ℕ) t =
        (d.factorial : ℝ) * (t ^ (-(d : ℝ)) * (1 - ∑ j ∈ Finset.range d, Real.exp (-t) * t ^ j /
        (j.factorial : ℝ))) := by
      have hGamma_pos : (0 : ℝ) < Real.Gamma (d + 1 : ℕ) := Real.Gamma_pos_of_pos (by positivity)
      rw [show TauCeti.lowerIncompleteGamma (d + 1 : ℕ) t =
            Real.Gamma (d + 1 : ℕ) * TauCeti.regularizedGamma (d + 1 : ℕ) t by
          rw [TauCeti.regularizedGamma_eq_div, mul_div_cancel₀ _ hGamma_pos.ne'],
        show Real.Gamma (d + 1 : ℕ) = (d.factorial : ℝ) by
          rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial],
        TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero d) ht.le, Finset.sum_range_succ]
      have ht_cancel : t ^ (-(d : ℝ)) * t ^ d = 1 := by
        rw [← Real.rpow_natCast t d, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
      have hsum_eq : Real.exp (-t) * ∑ x ∈ Finset.range d, t ^ x / (x.factorial : ℝ) = ∑ j ∈
          Finset.range d, Real.exp (-t) * t ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
      calc Real.exp (-t) + t ^ (-(d : ℝ)) * ((d.factorial : ℝ) *
            (1 - Real.exp (-t) * ((∑ x ∈ Finset.range d, t ^ x / (x.factorial : ℝ)) + t ^ d /
              (d.factorial : ℝ))))
          = Real.exp (-t) + (d.factorial : ℝ) * t ^ (-(d : ℝ)) * (1 - Real.exp (-t) * ∑ x ∈
            Finset.range d, t ^ x / (x.factorial : ℝ)) - Real.exp (-t) * ((d.factorial : ℝ) /
            (d.factorial : ℝ)) * (t ^ (-(d : ℝ)) * t ^ d) := by ring
        _ = _ := by rw [div_self hfac_ne, ht_cancel, hsum_eq]; ring
    rw [hconst_Q, hswap, setIntegral_congr_fun measurableSet_Icc hslice, h1d, herlang]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero) (hsum_A.symm.trans hQ_eval)
/-- Exact closed form of the limiting constant for `p = ∞` (`1 ≤ d`, `0 ≤ α < d`):
`R(d, ∞, α) = (d / (d - α)) 2^α`. -/
theorem limitingConstant_top {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    limitingConstant d ⊤ α = ((d : ℝ) / ((d : ℝ) - α)) * (2 : ℝ) ^ α := by
  have hball_eq : Metric.ball (0 : Fin d → ℝ) 1 = Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) 1 :=
    by ext w; simp [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one, abs_lt]
  have hvol_ball : (volume : Measure (Fin d → ℝ)).real (Metric.ball 0 1) = (2 : ℝ) ^ d := by
    rw [hball_eq, measureReal_def, Real.volume_pi_Ioo_toReal (fun _ : Fin d ↦ (by norm_num : (-1 :
      ℝ) ≤ 1))]; norm_num
  have hball_int : ∫ w in Metric.ball (0 : Fin d → ℝ) 1, ‖w‖ ^ (-α) = (d : ℝ) * (2 : ℝ) ^ d * (1 /
      ((d : ℝ) - α)) := by
    have h := TauCeti.integral_norm_rpow_ball (E := Fin d → ℝ) (mu := volume) (s := -α)
      (by simpa [Module.finrank_fin_fun] using neg_lt_neg hαd) (R := 1) zero_le_one
    rw [Module.finrank_fin_fun, hvol_ball, Real.one_rpow] at h; simpa [sub_eq_add_neg] using h
  have hIcc_ball : ∫ w in Set.Icc (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)), ‖WithLp.toLp ⊤ w‖ ^
      (-α) = ∫ w in Metric.ball (0 : Fin d → ℝ) 1, ‖w‖ ^ (-α) := by
    simp_rw [norm_eq_norm_toLp_top hd]; rw [hball_eq]
    exact (setIntegral_congr_set (univ_pi_Ioo_ae_eq_Icc_fin (fun _ : Fin d ↦ (-1 : ℝ))
      (fun _ ↦ (1 : ℝ)))).symm
  have horth := integral_Icc_neg_eq_two_pow_mul_integral_Icc (d := d) (p := ⊤) le_top hα₀ hαd
    zero_lt_one
  have hunit : ∫ y in Set.Icc (0 : Fin d → ℝ) 1, ‖WithLp.toLp ⊤ y‖ ^ (-α) =
      (d : ℝ) / ((d : ℝ) - α) := mul_left_cancel₀ (by positivity : ((2 : ℝ) ^ d) ≠ 0) <| by
    change (2 : ℝ) ^ d * ∫ y in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 1), ‖WithLp.toLp ⊤ y‖ ^ (-α) = _
    rw [← horth, hIcc_ball, hball_int]; ring
  rw [limitingConstant_def, hunit, mul_comm]
/-! ### 3. Incomplete-Gamma Integral Representation (`p ∈ [1, ∞)`) -/
private theorem integral_Icc_exp_neg_mul_rpow {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : ∫ s in Set.Icc
    (0 : ℝ) 1, Real.exp (-(t * |s| ^ q)) = q⁻¹ * t ^ (-(1 / q)) * TauCeti.lowerIncompleteGamma (1 /
    q) t := by
  have hcongr : ∫ s in Set.Icc (0 : ℝ) 1, Real.exp (-(t * |s| ^ q)) = ∫ s in (0 : ℝ)..1, Real.exp
      (-(t * s ^ q)) := by
    rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [abs_of_nonneg (Set.mem_Icc.mp hs).1],
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  let G : ℝ → ℝ := fun s ↦ q⁻¹ * t ^ (-(1 / q)) * TauCeti.lowerIncompleteGamma (1 / q) (t * s ^ q)
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := continuousOn_const.mul
    ((TauCeti.continuous_lowerIncompleteGamma (1 / q)).comp_continuousOn (continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le)))
  have hG_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (Real.exp (-(t * s ^ q))) s := fun s hs ↦ by
    have hs_pos : 0 < s := (Set.mem_Ioo.mp hs).1
    have hts_pos : 0 < t * s ^ q := mul_pos ht (Real.rpow_pos_of_pos hs_pos q)
    have hd_outer := (TauCeti.hasDerivAt_lowerIncompleteGamma (div_pos zero_lt_one hq)
      hts_pos).comp s ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hs_pos.ne')).const_mul t)
    refine (hd_outer.const_mul (q⁻¹ * t ^ (-(1 / q)))).congr_deriv ?_
    rw [Real.mul_rpow ht.le (Real.rpow_nonneg hs_pos.le q), ← Real.rpow_mul hs_pos.le]
    have hs_cancel : s ^ (q * (1 / q - 1)) * s ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hs_pos, (by field_simp; ring : q * (1 / q - 1) + (q - 1) = 0),
        Real.rpow_zero]
    have ht_cancel : t ^ (-(1 / q)) * (t ^ (1 / q - 1) * t) = 1 := by
      nth_rw 3 [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, (by ring : -(1 / q) + (1 / q - 1 + 1) = 0),
        Real.rpow_zero]
    calc q⁻¹ * t ^ (-(1 / q)) * ((t ^ (1 / q - 1) * s ^ (q * (1 / q - 1)) *
            Real.exp (-(t * s ^ q))) * (t * (q * s ^ (q - 1))))
        = (q⁻¹ * q) * (t ^ (-(1 / q)) * (t ^ (1 / q - 1) * t)) *
            (s ^ (q * (1 / q - 1)) * s ^ (q - 1)) * Real.exp (-(t * s ^ q)) := by ring
      _ = Real.exp (-(t * s ^ q)) := by rw [inv_mul_cancel₀ hq.ne', ht_cancel, hs_cancel]; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv
    ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (continuousOn_id.rpow_const
    fun _ _ ↦ Or.inr hq.le)).neg)).intervalIntegrable_of_Icc zero_le_one)]
  simp only [G, Real.one_rpow, mul_one, Real.zero_rpow hq.ne',
    TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right (1 / q) le_rfl, mul_zero, sub_zero]
private theorem integrableOn_and_eq_incompleteGamma {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {α :
    ℝ} (hα₀ : 0 < α) (hαd : α < (d : ℝ)) : IntegrableOn (fun t : ℝ ↦ t ^ ((α - (d : ℝ)) / q - 1) *
    (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d) (Set.Ioi 0) volume ∧ limitingConstant d
    (ENNReal.ofReal q) α = ((2 : ℝ) ^ α * q ^ (-(d : ℝ)) / Real.Gamma (α / q)) * ∫ t in Set.Ioi (0
    : ℝ), t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hp_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  let Q : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1
  let Φ : (Fin d → ℝ) × ℝ → ℝ := fun z ↦ z.2 ^ (α / q - 1) * Real.exp (-(z.2 * ∑ i : Fin d, |z.1 i|
    ^ q))
  have hΦ_meas : Measurable Φ := (measurable_snd.pow_const _).mul (Real.measurable_exp.comp
    ((measurable_snd.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).pow_const
    q)).neg))
  have h0_null : (volume.restrict Q) ({0} : Set (Fin d → ℝ)) = 0 := nonpos_iff_eq_zero.mp
    ((Measure.restrict_apply_le Q {0}).trans (measure_mono_null (t := {w : Fin d → ℝ | w ∈ Q ∧ w
    ⟨0, hd⟩ = 0})
        (fun w hw ↦ by subst hw; exact ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩)
        (volume_coord_eq_zero 0 1 ⟨0, hd⟩ 0)).le)
  have hSy_ae : ∀ᵐ y : Fin d → ℝ ∂(volume.restrict Q), 0 < ∑ i : Fin d, |y i| ^ q ∧ (∑ i : Fin d,
      |y i| ^ q) ^ (-(α / q)) = ‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α) := by
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with y hy0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Set.mem_compl_singleton_iff.mp hy0)
    have hpos : 0 < ∑ i : Fin d, |y i| ^ q := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr
      hi₀) q) (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (y i)) q)
      (Finset.mem_univ i₀))
    refine ⟨hpos, ?_⟩; rw [PiLp.norm_eq_sum (by rw [hp_toReal]; exact hq_pos), hp_toReal]
    simp only [Real.norm_eq_abs]; rw [← Real.rpow_mul hpos.le, one_div_mul_eq_div, neg_div]
  have hSy_int : ∀ y : Fin d → ℝ, 0 < ∑ i : Fin d, |y i| ^ q → (∑ i : Fin d, |y i| ^ q) ^ (-(α /
      q)) = ‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α) → ∫ t in Set.Ioi (0 : ℝ), Φ (y, t) =
      Real.Gamma (α / q) * ‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α) := fun y hSy hnorm_eq ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ t ^ (α / q - 1) * Real.exp (-((∑ i,
      |y i| ^ q) * t)))
        (fun t _ ↦ by dsimp [Φ]; rw [mul_comm t]),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (div_pos hα₀ hq_pos) hSy,
      one_div, Real.inv_rpow hSy.le, ← Real.rpow_neg hSy.le, hnorm_eq, mul_comm]
  have hΦ_int : Integrable Φ ((volume.restrict Q).prod (volume.restrict (Set.Ioi 0))) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [hSy_ae] with y ⟨hSy, _⟩
      exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (div_pos hα₀ hq_pos) hSy).congr_fun
        (fun t _ ↦ by dsimp [Φ]; rw [mul_comm t]) measurableSet_Ioi
    · refine ((integrableOn_norm_toLp_rpow_neg_Icc hp1 hα₀.le hαd 0 1).const_mul
        (Real.Gamma (α / q))).congr ?_
      filter_upwards [hSy_ae] with y ⟨hSy, hnorm_eq⟩
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ Φ (y, t)) fun t (ht : 0 < t) ↦ by
        dsimp [Φ]; exact Real.norm_of_nonneg (by positivity), hSy_int y hSy hnorm_eq]
  have hslice_t : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ y in Q, Φ (y, t) = q ^ (-(d : ℝ)) * (t ^ ((α - (d : ℝ))
      / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d) := by
    intro t (ht : 0 < t)
    have hQ_pi : volume.restrict Q = Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ)
        1)) := by
      rw [show Q = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 by
        ext y; simp [Q, Set.mem_Icc, Pi.le_def], ← Measure.restrict_pi_pi]; rfl
    have hprod_y : ∀ y : Fin d → ℝ, Φ (y, t) = t ^ (α / q - 1) * ∏ i : Fin d, Real.exp (-(t * |y i|
        ^ q)) := fun y ↦ by
      dsimp [Φ]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp_rw [hprod_y]; rw [integral_const_mul, hQ_pi, integral_fintype_prod_eq_prod (f := fun _ s ↦
      Real.exp (-(t * |s| ^ q))), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      integral_Icc_exp_neg_mul_rpow hq_pos ht, mul_pow, mul_pow, inv_pow, ← Real.rpow_natCast q d,
      ← Real.rpow_neg hq_pos.le]
    have ht_pow : t ^ (α / q - 1) * (t ^ (-(1 / q))) ^ d = t ^ ((α - (d : ℝ)) / q - 1) := by
      rw [← Real.rpow_natCast (t ^ (-(1 / q))) d, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; field_simp; ring
    calc t ^ (α / q - 1) * (q ^ (-(d : ℝ)) * (t ^ (-(1 / q))) ^ d *
          TauCeti.lowerIncompleteGamma (1 / q) t ^ d)
        = q ^ (-(d : ℝ)) * ((t ^ (α / q - 1) * (t ^ (-(1 / q))) ^ d) *
            TauCeti.lowerIncompleteGamma (1 / q) t ^ d) := by ring
      _ = _ := by rw [ht_pow]
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ ((α - (d : ℝ)) / q - 1) *
      (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d) (Set.Ioi 0) volume := by
    refine ((hΦ_int.integral_prod_right).const_mul (q ^ (d : ℝ))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hslice_t t ht, ← mul_assoc, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  refine ⟨hint_t, ?_⟩
  have hGamma_pos : 0 < Real.Gamma (α / q) := Real.Gamma_pos_of_pos (div_pos hα₀ hq_pos)
  have hswap := integral_integral_swap (f := fun y t ↦ Φ (y, t)) hΦ_int
  have hLHS : ∫ y in Q, ∫ t in Set.Ioi (0 : ℝ), Φ (y, t) = Real.Gamma (α / q) * ∫ y in Q,
      ‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hSy_ae] with y ⟨hSy, hnorm_eq⟩; exact hSy_int y hSy hnorm_eq
  rw [hLHS, setIntegral_congr_fun measurableSet_Ioi hslice_t, integral_const_mul] at hswap
  rw [limitingConstant_def, (eq_inv_mul_iff_mul_eq₀ hGamma_pos.ne').mpr hswap]; ring
/-- Integrability of `t ↦ t^{(α - d)/q - 1} γ(1/q, t)^d` on `(0, ∞)` for `1 ≤ d`, `1 ≤ q`, and
`0 < α < d`. -/
theorem integrableOn_rpow_mul_lowerIncompleteGamma_pow {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {α : ℝ} (hα₀ : 0 < α) (hαd : α < (d : ℝ)) :
    IntegrableOn
      (fun t : ℝ ↦ t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d)
      (Set.Ioi 0) volume :=
  (integrableOn_and_eq_incompleteGamma hd hq hα₀ hαd).1

/-- **Lower incomplete gamma integral representation** (`1 ≤ d`, `1 ≤ q`, `0 < α < d`):
`R(d, q, α) = (2^α q^{-d} / Γ(α/q)) ∫_0^∞ t^{(α - d)/q - 1} γ(1/q, t)^d dt`. -/
theorem limitingConstant_ofReal_eq_incompleteGamma_integral {d : ℕ} (hd : 1 ≤ d) {q : ℝ}
    (hq : 1 ≤ q) {α : ℝ} (hα₀ : 0 < α) (hαd : α < (d : ℝ)) :
    limitingConstant d (ENNReal.ofReal q) α = ((2 : ℝ) ^ α * q ^ (-(d : ℝ)) / Real.Gamma (α / q)) *
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d :=
  (integrableOn_and_eq_incompleteGamma hd hq hα₀ hαd).2

/-- Layer-cake Fubini identity on `(0, ∞) × X` turning `∫_{t > 0} t^{-β - 1} F(t) dt` into
`β⁻¹ ∫_X g(x) m(x)^{-β} dν(x)` when `F(t) = ∫_{m(x) ≤ t} g(x) dν(x)`. -/
theorem integral_Ioi_rpow_sub_one_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SigmaFinite ν] {m : X → ℝ} (hm : Measurable m) (hm_pos : ∀ᵐ x ∂ν, 0 < m x) {g : X → ℝ}
    (hg : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {F : ℝ → ℝ}
    (hF : ∀ t > 0, Integrable ((m ⁻¹' Set.Iic t).indicator g) ν ∧
      ∫ x, ((m ⁻¹' Set.Iic t).indicator g) x ∂ν = F t)
    {β : ℝ} (hβ : 0 < β)
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-β - 1) * F t) (Set.Ioi 0) volume) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-β - 1) * F t = β⁻¹ * ∫ x, g x * (m x) ^ (-β) ∂ν := by
  let K : ℝ × X → ℝ := fun p ↦ if m p.2 ≤ p.1 then p.1 ^ (-β - 1) * g p.2 else 0
  have hK_meas : Measurable K := Measurable.ite (measurableSet_le (hm.comp measurable_snd)
    measurable_fst) ((measurable_fst.pow_const _).mul (hg.comp measurable_snd)) measurable_const
  have hK_slice_t : ∀ t : ℝ, (fun x : X ↦ K (t, x)) = fun x ↦ t ^ (-β - 1) * ((m ⁻¹' Set.Iic
      t).indicator g) x := fun t ↦ funext fun x ↦ by
    dsimp [K]; by_cases hx : m x ≤ t
    exacts [by rw [ite_eq_left hx, Set.indicator_of_mem hx],
      by rw [ite_eq_right hx, Set.indicator_of_notMem hx, mul_zero]]
  have hK_int : Integrable K ((volume.restrict (Set.Ioi 0)).prod ν) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]; refine ⟨?_, hint.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hK_slice_t t]; exact (hF t ht).1.const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hnorm : (fun x : X ↦ ‖K (t, x)‖) = fun x ↦ K (t, x) := funext fun x ↦ by
        dsimp [K]; split_ifs
        exacts [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (hg_nn x)),
          norm_zero (E := ℝ)]
      simp_rw [hnorm, hK_slice_t t]; rw [integral_const_mul, (hF t ht).2]
  have hLHS : ∫ t in Set.Ioi (0 : ℝ), ∫ x, K (t, x) ∂ν = ∫ t in Set.Ioi (0 : ℝ), t ^ (-β - 1) * F t
      := setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp_rw [hK_slice_t t]; rw [integral_const_mul, (hF t ht).2]
  have hRHS : ∫ x, (∫ t in Set.Ioi (0 : ℝ), K (t, x)) ∂ν = β⁻¹ * ∫ x, g x * (m x) ^ (-β) ∂ν := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hm_pos] with x (hx : 0 < m x)
    have hslice_x : (fun t : ℝ ↦ K (t, x)) = (Set.Ici (m x)).indicator (fun t ↦ g x * t ^ (-β - 1))
        := funext fun t ↦ by
      dsimp [K]; by_cases hxt : m x ≤ t
      exacts [by rw [ite_eq_left hxt, Set.indicator_of_mem hxt, mul_comm],
        by rw [ite_eq_right hxt, Set.indicator_of_notMem hxt]]
    simp_rw [hslice_x]; rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr
      (Set.Ici_subset_Ioi.mpr hx), integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hx, sub_add_cancel]
    have := hβ.ne'; field_simp
  rw [← hLHS, integral_integral_swap (f := fun t x ↦ K (t, x)) hK_int, hRHS]

/-- Integration-by-parts identity on `(0, ∞)` turning `∫_0^∞ t^{(α - d)/q - 1} γ(1/q, t)^d dt` into
`(q d / (d - α)) ∫_0^∞ x^{(α - (d - 1))/q - 1} γ(1/q, x)^{d - 1} e^{-x} dx`. -/
theorem integral_Ioi_rpow_mul_lowerIncompleteGamma_pow {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {α : ℝ} (hα₀ : 0 < α) (hαd : α < (d : ℝ)) :
    ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d =
      (q * (d : ℝ) / ((d : ℝ) - α)) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ ((α - ((d : ℝ) - 1)) / q - 1) *
          (TauCeti.lowerIncompleteGamma (1 / q) x) ^ (d - 1) * Real.exp (-x) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have ha_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  let g : ℝ → ℝ := fun x ↦ if 0 < x then (d : ℝ) * (TauCeti.lowerIncompleteGamma (1 / q) x) ^ (d -
    1) * (x ^ (1 / q - 1) * Real.exp (-x)) else 0
  have hg_meas : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.mul ((TauCeti.continuous_lowerIncompleteGamma (1 / q)).measurable.pow_const
    (d - 1))).mul ((measurable_id.pow_const _).mul (Real.measurable_exp.comp measurable_id.neg)))
    measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]; split_ifs with hx
    · have := TauCeti.lowerIncompleteGamma_nonneg (1 / q) x
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
    · exact le_rfl
  have hg_ftc : ∀ t > 0, Integrable ((Set.Iic t).indicator g) (volume.restrict (Set.Ioi 0)) ∧ (∫ x
      in Set.Ioi (0 : ℝ), ((Set.Iic t).indicator g) x) = (TauCeti.lowerIncompleteGamma (1 / q) t) ^
      d := fun t ht ↦ by
    have hbase : IntegrableOn (fun x : ℝ ↦ x ^ (1 / q - 1) * Real.exp (-x)) (Set.Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < 1 / q - 1) 0 t)
    have hg_Ioc : IntegrableOn g (Set.Ioc 0 t) volume := by
      refine (hbase.const_mul ((d : ℝ) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ (d - 1))).mono'
        hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (hg_nn x)]; dsimp [g]; rw [ite_eq_left hx.1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (TauCeti.lowerIncompleteGamma_nonneg _ x) (TauCeti.lowerIncompleteGamma_monotone _ hx.2) _)
        (by positivity)) (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)
    refine ⟨(integrable_indicator_iff measurableSet_Iic).mpr (by rwa [IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]), ?_⟩
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
    let g0 : ℝ → ℝ := fun x ↦ (d : ℝ) * (TauCeti.lowerIncompleteGamma (1 / q) x) ^ (d - 1) * (x ^
      (1 / q - 1) * Real.exp (-x))
    rw [setIntegral_congr_fun measurableSet_Ioc (g := g0)
        (fun x hx ↦ by dsimp [g, g0]; rw [ite_eq_left hx.1]),
      ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u : ℝ ↦
        (TauCeti.lowerIncompleteGamma (1 / q) u) ^ d) (f' := g0) ht.le
        (((TauCeti.continuous_lowerIncompleteGamma (1 / q)).pow d).continuousOn) (fun _ hx ↦
        (TauCeti.hasDerivAt_lowerIncompleteGamma ha_pos hx.1).pow d)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
          (hg_Ioc.congr_fun (fun x hx ↦ by dsimp [g, g0]; rw [ite_eq_left hx.1])
            measurableSet_Ioc)),
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right (1 / q) le_rfl,
      zero_pow (by omega), sub_zero]
  have hβ_eq : -(((d : ℝ) - α) / q) = (α - (d : ℝ)) / q := by ring
  have hmain := integral_Ioi_rpow_sub_one_mul (ν := volume.restrict (Set.Ioi 0)) measurable_id
    (ae_restrict_mem measurableSet_Ioi) hg_meas hg_nn hg_ftc (div_pos (sub_pos.mpr hαd) hq_pos)
    (by simpa only [hβ_eq] using integrableOn_rpow_mul_lowerIncompleteGamma_pow hd hq hα₀ hαd)
  simp only [hβ_eq, id_eq, inv_div] at hmain
  rw [hmain, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  dsimp [g]; rw [ite_eq_left hx]
  have hx_pow : x ^ (1 / q - 1) * x ^ ((α - (d : ℝ)) / q) = x ^ ((α - ((d : ℝ) - 1)) / q - 1) := by
    rw [← Real.rpow_add hx]; congr 1; field_simp; ring
  calc q / ((d : ℝ) - α) * ((d : ℝ) * TauCeti.lowerIncompleteGamma (1 / q) x ^ (d - 1) *
        (x ^ (1 / q - 1) * Real.exp (-x)) * x ^ ((α - (d : ℝ)) / q))
      = q * (d : ℝ) / ((d : ℝ) - α) * ((x ^ (1 / q - 1) * x ^ ((α - (d : ℝ)) / q)) *
          TauCeti.lowerIncompleteGamma (1 / q) x ^ (d - 1) * Real.exp (-x)) := by ring
    _ = _ := by rw [hx_pow]

end Papers.arxiv_2311_16088
