module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.InnerConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Deterministic Last-Iterate Counterexamples (`w_m^{(s)}` vs. Uniform Average)

Two explicit deterministic (`n = 2`, `b = 2`, `m = 2`, constant step size `η_k ≡ 1 / 2`, `γ = 1`,
`L = 1`, nonsmooth composite regularizer `φ(w) = 2 |w|`) trajectory counterexamples verifying all
hypotheses of `theorem1_alg2` and `theorem1_alg1` while showing that the last-iterate squared
gradient mapping `‖G_{1/2}(w₂)‖²` strictly exceeds the uniform inner-iterate average
`(m + 1)⁻¹ ∑ k ∈ Finset.range 3, ‖G_{1/2}(w_k)‖²`, contrasting `SCG.tex` lines 350, 380, 526,
540, 573, 586, 789, 799 with Appendix C's uniform output `\widetilde{w}_s \sim U(\{w_k^{(s)}\})`
(line 1427).

## Main declarations

* `Papers.arxiv_2310_13251.deterministic_last_iterate_gt_uniform_avg_alg2`:
  deterministic-restart (`Algorithm 2`, `d₀ = -v₀`) trajectory with `41 / 75 < 16 / 25`.
* `Papers.arxiv_2310_13251.deterministic_last_iterate_gt_uniform_avg_alg1_const_eta`:
  non-restarted (`Algorithm 1`, `d₀ = 4 ≠ 11 / 4 = -v₀`, `σ = 5 / 4`, `τ = 27 / 5`) trajectory
  with `2369 / 4800 < 1369 / 1600`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Shared private helpers for `φ(w) = 2 |w|`, `η = 1 / 2`, and unit-curvature quadratics -/

section SharedHelpers

private lemma convex_epigraph_two_mul_abs :
    Convex ℝ {p : ℝ × ℝ | ((2 * |p.1| : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  calc 2 * |a * p.1 + b * q.1|
      ≤ 2 * (|a * p.1| + |b * q.1|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two
    _ = a * (2 * |p.1|) + b * (2 * |q.1|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
    _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

private lemma isProper_two_mul_abs :
    TauCeti.IsProper (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) :=
  TauCeti.isProper_coe (fun t : ℝ ↦ 2 * |t|)

private lemma lsc_two_mul_abs :
    LowerSemicontinuous (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) :=
  (EReal.continuous_coe_iff.2 (continuous_const.mul continuous_abs)).lowerSemicontinuous

private lemma proximalMap_two_mul_abs_one_half (x : ℝ) :
    TauCeti.proximalMap (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) (1 / 2 : ℝ≥0) x =
      if 1 < x then x - 1 else if x < -1 then x + 1 else 0 := by
  set φ : ℝ → EReal := fun t ↦ ((2 * |t| : ℝ) : EReal)
  set η : ℝ≥0 := (1 / 2 : ℝ≥0)
  have hη : 0 < η := by change (0 : ℝ) < 1 / 2; norm_num
  have hprox_eq : ∀ z : ℝ,
      TauCeti.proximalMap φ η x = z ↔
        ∀ y : ℝ, (z - x) ^ 2 + 2 * |z| ≤ (y - x) ^ 2 + 2 * |y| := fun z ↦ by
    rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent isProper_two_mul_abs
        convex_epigraph_two_mul_abs lsc_two_mul_abs hη,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    have hpen : ∀ y : ℝ,
        φ y + (edist x y ^ 2 / (2 * η) : ℝ≥0∞) = ((2 * |y| + (y - x) ^ 2 : ℝ) : EReal) :=
      fun y ↦ by
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη, dist_eq_norm, norm_sub_rev,
          Real.norm_eq_abs, sq_abs, ← EReal.coe_add]
        have hcoe : (2 * (η : ℝ)) = 1 := by change 2 * (1 / 2 : ℝ) = 1; norm_num
        rw [hcoe, div_one]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have hy := h y
      rw [hpen z, hpen y, EReal.coe_le_coe_iff] at hy
      linarith
    · rw [hpen z, hpen y, EReal.coe_le_coe_iff]
      linarith [h y]
  split_ifs with hx1 hx2
  · exact (hprox_eq (x - 1)).2 fun y ↦ by
      have h1 : (y - x) ^ 2 + 2 * |y| - ((x - 1 - x) ^ 2 + 2 * |x - 1|) =
          (y - (x - 1)) ^ 2 + 2 * (|y| - y) := by
        rw [abs_of_pos (sub_pos.2 hx1)]; ring
      nlinarith [sq_nonneg (y - (x - 1)), le_abs_self y]
  · exact (hprox_eq (x + 1)).2 fun y ↦ by
      have h1 : (y - x) ^ 2 + 2 * |y| - ((x + 1 - x) ^ 2 + 2 * |x + 1|) =
          (y - (x + 1)) ^ 2 + 2 * (|y| + y) := by
        rw [abs_of_neg (by linarith : x + 1 < 0)]; ring
      nlinarith [sq_nonneg (y - (x + 1)), neg_le_abs y]
  · exact (hprox_eq 0).2 fun y ↦ by
      have hax : |x| ≤ 1 := abs_le.2 ⟨by linarith [not_lt.1 hx2], not_lt.1 hx1⟩
      have habs : 2 * x * y ≤ 2 * |y| := by
        calc 2 * x * y ≤ 2 * |x * y| := by linarith [le_abs_self (x * y)]
          _ = 2 * |x| * |y| := by rw [abs_mul, mul_assoc]
          _ ≤ 2 * 1 * |y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax zero_le_two) (abs_nonneg y)
          _ = 2 * |y| := by ring
      rw [abs_zero, mul_zero, add_zero, zero_sub, neg_sq]
      nlinarith [sq_nonneg y]

private lemma gradMapping_two_mul_abs_one_half (g : ℝ → ℝ) (w : ℝ) :
    TauCeti.gradMapping g (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) (1 / 2 : ℝ≥0) w =
      2 * (w - if 1 < w - 1 / 2 * g w then w - 1 / 2 * g w - 1
        else if w - 1 / 2 * g w < -1 then w - 1 / 2 * g w + 1 else 0) := by
  have hη : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by change (0 : ℝ) < 1 / 2; norm_num
  rw [TauCeti.gradMapping_of_pos _ _ hη, TauCeti.proxGradStep_def,
    show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, smul_eq_mul,
    proximalMap_two_mul_abs_one_half]
  norm_num

private lemma hasAvgSmoothGrad_unit_quad (c : ℝ) :
    HasAvgSmoothGrad 1 (fun (_ : Fin 2) (w : ℝ) ↦ (1 / 2) * w ^ 2 - c * w)
      (fun (_ : Fin 2) (w : ℝ) ↦ w - c) := by
  refine ⟨one_pos, fun _ w ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) (w - c) w := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) w w := by
        simpa [pow_one] using ((hasDerivAt_pow 2 w).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact h1.sub ((hasDerivAt_id w).const_mul c |>.congr_deriv (by ring))
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp [innerSL_apply_apply]
  · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y)]

private lemma finiteSumObj_unit_quad (c w : ℝ) :
    TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - c * t) w =
      (1 / 2) * w ^ 2 - c * w := by
  simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; ring

private lemma finiteSumGrad_unit_quad (c w : ℝ) :
    TauCeti.finiteSumGrad (fun (_ : Fin 2) (t : ℝ) ↦ t - c) w = w - c := by
  simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, smul_eq_mul]; ring

private lemma fullBatch_unif_given :
    IsUniformMiniBatchGiven (ProbabilityTheory.uniformFinMeasure 2 (by omega))
      (⊥ : MeasurableSpace (Fin 2)) 2 (fun (_ : Fin 2) ↦ (Finset.univ : Finset (Fin 2))) := by
  refine isUniformMiniBatchGiven_of_indep bot_le
    (measurable_const : Measurable[⊤] (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 2))))
    (fun _ ↦ by simp [Finset.mem_powersetCard]) (ProbabilityTheory.indep_bot_right _)
    fun S hS ↦ ?_
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (Finset.mem_powersetCard.1 hS).2
  subst hSu
  have hset : {ω : Fin 2 | (Finset.univ : Finset (Fin 2)) = Finset.univ} = Set.univ := by
    ext ω; simp
  rw [hset]; simp

private lemma integral_const_fin2 (c : ℝ) :
    ∫ (_ : Fin 2), c ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) = c := by
  simp

private lemma compositeObj_unit_quad (c w : ℝ) :
    TauCeti.compositeObj
        (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - c * t))
        (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) w =
      (1 / 2) * w ^ 2 - c * w + 2 * |w| := by
  rw [TauCeti.compositeObj_def, finiteSumObj_unit_quad]; rfl

private lemma isMinOn_unit_quad_zero :
    IsMinOn
      (TauCeti.compositeObj
        (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - (7 / 4) * t))
        (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)))
      {x | ((2 * |x| : ℝ) : EReal) ≠ ⊤} 0 := by
  intro x _
  change TauCeti.compositeObj
      (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - (7 / 4) * t))
      (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) 0 ≤
    TauCeti.compositeObj
      (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - (7 / 4) * t))
      (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) x
  rw [compositeObj_unit_quad, compositeObj_unit_quad]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_zero]; nlinarith [sq_nonneg x]
  · rw [abs_of_nonpos hx, abs_zero]; nlinarith [sq_nonneg x]

private lemma isMinOn_unit_quad_one :
    IsMinOn
      (TauCeti.compositeObj
        (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - 3 * t))
        (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)))
      {x | ((2 * |x| : ℝ) : EReal) ≠ ⊤} 1 := by
  intro x _
  change TauCeti.compositeObj
      (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - 3 * t))
      (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) 1 ≤
    TauCeti.compositeObj
      (TauCeti.finiteSumObj (fun (_ : Fin 2) (t : ℝ) ↦ (1 / 2) * t ^ 2 - 3 * t))
      (fun t : ℝ ↦ ((2 * |t| : ℝ) : EReal)) x
  rw [compositeObj_unit_quad, compositeObj_unit_quad]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_one]; nlinarith [sq_nonneg (x - 1)]
  · rw [abs_of_nonpos hx, abs_one]; nlinarith [sq_nonneg x]

private lemma strict_last_iterate_of_vals {w : ℕ → Fin 2 → ℝ} {g : Fin 2 → ℝ → ℝ}
    {φ : ℝ → EReal} (h0 : ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w 0 0)‖ ^ 2 +
      ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w 1 0)‖ ^ 2 <
      2 * ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w 2 0)‖ ^ 2)
    (hw : ∀ k, ∀ ω : Fin 2, w k ω = w k 0) :
    ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k ω)‖ ^ 2
          ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) <
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w 2 ω)‖ ^ 2
        ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) := by
  have hint : ∀ k,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k ω)‖ ^ 2
        ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) =
      ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k 0)‖ ^ 2 := fun k ↦ by
    simp_rw [hw k, integral_const_fin2]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hint 0, hint 1, hint 2]
  linarith

end SharedHelpers

/-! ### Deterministic last-iterate counterexamples (`Alg 2` and `Alg 1`) -/

section Counterexamples

private abbrev alg2Obj : Fin 2 → ℝ → ℝ := fun _ w ↦ (1 / 2) * w ^ 2 - (7 / 4) * w
private abbrev alg2Grad : Fin 2 → ℝ → ℝ := fun _ w ↦ w - 7 / 4
private abbrev twoMulAbs : ℝ → EReal := fun w ↦ ((2 * |w| : ℝ) : EReal)
private abbrev constHalf : ℕ → Fin 2 → ℝ≥0 := fun _ _ ↦ (1 / 2 : ℝ≥0)
private def alg2W : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => -1 / 2 | 1 => 0 | 2 => 11 / 20 | _ + 3 => 3 / 20
private def alg2Y : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => 0 | 1 => 11 / 20 | _ + 2 => 3 / 20
private def alg2V : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => -9 / 4 | 1 => -7 / 4 | _ + 2 => -6 / 5
private def alg2D : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => 9 / 4 | 1 => 31 / 10 | _ + 2 => 6 / 5
private def alg2Beta : ℕ → Fin 2 → ℝ := fun k _ ↦ if k = 1 then 3 / 5 else 0

private lemma alg2_thm1_bound :
    ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad alg2Grad) twoMulAbs (1 / 2)
          (alg2W k ω)‖ ^ 2 ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) ≤
      (scgXi 2 8 (5 / 8) (1 / 2) (1 / 2) * (1 - 5 / 8) ^ 2 * (1 + 5 / 8)) /
          ((1 : ℝ) * 8 * (1 + 2 * (1 / 2 : ℝ) ^ 2) * (5 / 8) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj alg2Obj) twoMulAbs (alg2W 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj alg2Obj) twoMulAbs 0)
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) +
        scgXi 2 8 (5 / 8) (1 / 2) (1 / 2) *
          ∫ ω, ‖TauCeti.finiteSumGrad alg2Grad (alg2W 0 ω)‖ ^ 2
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) := by
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    Filtration.const ℕ (⊥ : MeasurableSpace (Fin 2)) bot_le
  have hSmooth : HasAvgSmoothGrad 1 alg2Obj alg2Grad := hasAvgSmoothGrad_unit_quad (7 / 4)
  have hParam : Thm1ParamCond 2 2 2 1 1 (1 / 2) := by rw [thm1ParamCond_iff]; norm_num
  simpa only [Nat.cast_ofNat] using theorem1_alg2 (Ω := Fin 2) (H := ℝ) (ℱ := ℱ₀)
    (n := 2) (b := 2) (m := 2) (L := 1) (γ := 1) (η₁ := 1 / 2) (βHat := 5 / 8)
    (f := alg2Obj) (g := alg2Grad) (φ := twoMulAbs) (w := alg2W) (y := alg2Y) (d := alg2D)
    (v := alg2V) (η := constHalf) (B := fun _ _ ↦ Finset.univ) (β := alg2Beta) (η₂ := 1 / 2)
    (c₂ := 7 / 9) (α := 8) (wStar := 0) (by omega) le_rfl le_rfl hSmooth
    isProper_two_mul_abs lsc_two_mul_abs convex_epigraph_two_mul_abs (by norm_num) (by norm_num)
    (fun _ ↦ EReal.coe_ne_top _) (fun _ _ _ ↦ by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      rw [scgProxStep_def, show constHalf k ω = (1 / 2 : ℝ≥0) from rfl,
        proximalMap_two_mul_abs_one_half, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, smul_eq_mul]
      interval_cases k <;> simp only [alg2W, alg2Y, alg2D] <;> norm_num)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      interval_cases k <;> simp [alg2W, alg2Y, scgMomentumStep_def])
    (fun k hk ω ↦ by
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      interval_cases k <;> simp [alg2D, alg2V, alg2Beta] <;> norm_num)
    (fun ω ↦ by simp only [alg2V, alg2W, finiteSumGrad_unit_quad]; norm_num)
    (fun j hj ω ↦ by
      interval_cases j <;>
        simp only [alg2V, alg2W, sarahGradUpdate_univ_eq, finiteSumGrad_unit_quad] <;> norm_num)
    (fun _ _ ↦ fullBatch_unif_given)
    (fun k hk ω ↦ by
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      interval_cases k <;> simp [alg2Beta, alg2V, betaFR_def] <;> norm_num)
    (fun k hk ω ↦ by
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      interval_cases k <;> simp [alg2V] <;> norm_num)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    MemLp.of_discrete (fun _ _ ↦ MemLp.of_discrete) Integrable.of_finite Integrable.of_finite
    (fun _ _ ↦ Integrable.of_finite) (by norm_num) (by norm_num) (by rw [phiAux_def]; norm_num)
    (by norm_num) ⟨zero_lt_one, le_rfl⟩ hParam
    (fun _ _ _ ↦ by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl)
    (fun ω ↦ by simp only [alg2D, alg2W, finiteSumGrad_unit_quad]; norm_num)
    (fun k hk ω ↦ by interval_cases k <;> simp [alg2V, alg2D] <;> norm_num)
    (fun _ _ ↦ Integrable.of_finite) ⟨EReal.coe_ne_top _, isMinOn_unit_quad_zero⟩

/-- Deterministic-restart (`Algorithm 2`, `d₀ = -v₀`) trajectory counterexample on `H = ℝ` with
`n = 2`, `b = 2`, `m = 2`, constant step size `η_k ≡ 1 / 2`, `γ = 1`, `L = 1`,
`fᵢ(w) = (1 / 2) w² - (7 / 4) w`, `φ(w) = 2 |w|`, `c₂ = 7 / 9`, `α = 8`, `βHat = 5 / 8`, and
`β = [3 / 5, 0]`: all hypotheses of `theorem1_alg2` hold (with `wStar = 0` minimizing `P`),
`theorem1_alg2` is instantiated, and the deterministic last-iterate squared gradient mapping
strictly exceeds the uniform inner-iterate average (`41 / 75 < 16 / 25`). -/
theorem deterministic_last_iterate_gt_uniform_avg_alg2 :
    let f : Fin 2 → ℝ → ℝ := fun _ w ↦ (1 / 2) * w ^ 2 - (7 / 4) * w
    let g : Fin 2 → ℝ → ℝ := fun _ w ↦ w - 7 / 4
    let φ : ℝ → EReal := fun w ↦ ((2 * |w| : ℝ) : EReal)
    let μ := ProbabilityTheory.uniformFinMeasure 2 (by omega)
    let w : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
      | 0 => -1 / 2 | 1 => 0 | 2 => 11 / 20 | _ + 3 => 3 / 20
    let v : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
      | 0 => -9 / 4 | 1 => -7 / 4 | _ + 2 => -6 / 5
    let d : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
      | 0 => 9 / 4 | 1 => 31 / 10 | _ + 2 => 6 / 5
    let β : ℕ → Fin 2 → ℝ := fun k _ ↦ if k = 1 then 3 / 5 else 0
    HasAvgSmoothGrad 1 f g ∧
      Thm1ParamCond 2 2 2 1 1 (1 / 2) ∧
      φ ≠ 0 ∧
      (0 < β 1 0 ∧ ∀ k ∈ Finset.Icc 1 2, ∀ ω, |β k ω| ≤ betaFR (v (k - 1) ω) (v k ω)) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ ω, ‖v k ω‖ ^ 2 ≤ (5 / 8 : ℝ) * ‖v (k - 1) ω‖ ^ 2) ∧
      (∀ k < 2, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -(7 / 9 : ℝ) * ⟪v k ω, d k ω⟫_ℝ) ∧
      (φ 0 ≠ ⊤ ∧ IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} 0) ∧
      ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k ω)‖ ^ 2 ∂μ ≤
        (scgXi 2 8 (5 / 8) (1 / 2) (1 / 2) * (1 - 5 / 8) ^ 2 * (1 + 5 / 8)) /
            ((1 : ℝ) * 8 * (1 + 2 * (1 / 2 : ℝ) ^ 2) * (5 / 8) ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ 0) ∂μ +
          scgXi 2 8 (5 / 8) (1 / 2) (1 / 2) *
            ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ ∧
      ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k ω)‖ ^ 2 ∂μ <
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w 2 ω)‖ ^ 2 ∂μ := by
  dsimp only
  refine ⟨hasAvgSmoothGrad_unit_quad (7 / 4), by rw [thm1ParamCond_iff]; norm_num, ?_,
    ⟨by norm_num, fun k hk ω ↦ ?_⟩, fun k hk ω ↦ ?_, fun k hk ω ↦ ?_,
    ⟨EReal.coe_ne_top _, isMinOn_unit_quad_zero⟩, alg2_thm1_bound, ?_⟩
  · intro h; have h1 := congrFun h 1
    simp only [abs_one, mul_one, Pi.zero_apply] at h1; norm_num at h1
  · rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
    interval_cases k <;> simp [betaFR_def] <;> norm_num
  · rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩; interval_cases k <;> norm_num
  · interval_cases k <;> norm_num
  · refine strict_last_iterate_of_vals ?_ (fun k _ ↦ rfl)
    have hfg : TauCeti.finiteSumGrad (fun (_ : Fin 2) (w : ℝ) ↦ w - 7 / 4) =
        fun t ↦ t - 7 / 4 := funext (finiteSumGrad_unit_quad (7 / 4))
    rw [hfg, gradMapping_two_mul_abs_one_half, gradMapping_two_mul_abs_one_half,
      gradMapping_two_mul_abs_one_half]
    norm_num

private abbrev alg1Obj : Fin 2 → ℝ → ℝ := fun _ w ↦ (1 / 2) * w ^ 2 - 3 * w
private abbrev alg1Grad : Fin 2 → ℝ → ℝ := fun _ w ↦ w - 3
private abbrev alg1H : Fin 2 → ℝ := fun _ ↦ -4
private def alg1W : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => 1 / 4 | 1 => 5 / 4 | 2 => 77 / 40 | _ + 3 => 117 / 80
private def alg1Y : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => 5 / 4 | 1 => 77 / 40 | _ + 2 => 117 / 80
private def alg1V : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => -11 / 4 | 1 => -7 / 4 | _ + 2 => -43 / 40
private def alg1D : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
  | 0 => 4 | 1 => 67 / 20 | _ + 2 => 43 / 40
private def alg1Beta : ℕ → Fin 2 → ℝ := fun k _ ↦ if k = 1 then 2 / 5 else 0

private lemma alg1_thm1_bound :
    ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad alg1Grad) twoMulAbs (1 / 2)
          (alg1W k ω)‖ ^ 2 ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) ≤
      (scgXi 2 5 (1 / 2) (1 / 2) (1 / 2) * (1 - 1 / 2) ^ 2 * (1 + 1 / 2)) /
          ((1 : ℝ) * 5 * (1 + 2 * (1 / 2 : ℝ) ^ 2) * (1 / 2) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj alg1Obj) twoMulAbs (alg1W 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj alg1Obj) twoMulAbs 1)
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) +
        scgXi 2 5 (1 / 2) (1 / 2) (1 / 2) *
          ∫ ω, ‖TauCeti.finiteSumGrad alg1Grad (alg1W 0 ω)‖ ^ 2
            ∂(ProbabilityTheory.uniformFinMeasure 2 (by omega)) +
        scgC 5 (1 / 2) (27 / 5) (5 / 4) * scgXi 2 5 (1 / 2) (1 / 2) (1 / 2) := by
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    Filtration.const ℕ (⊥ : MeasurableSpace (Fin 2)) bot_le
  have hSmooth : HasAvgSmoothGrad 1 alg1Obj alg1Grad := hasAvgSmoothGrad_unit_quad 3
  have hParam : Thm1ParamCond 2 2 2 1 1 (1 / 2) := by rw [thm1ParamCond_iff]; norm_num
  simpa only [Nat.cast_ofNat] using theorem1_alg1 (Ω := Fin 2) (H := ℝ) (ℱ := ℱ₀)
    (n := 2) (b := 2) (m := 2) (L := 1) (γ := 1) (η₁ := 1 / 2) (βHat := 1 / 2)
    (f := alg1Obj) (g := alg1Grad) (φ := twoMulAbs) (w := alg1W) (y := alg1Y) (d := alg1D)
    (v := alg1V) (η := constHalf) (B := fun _ _ ↦ Finset.univ) (β := alg1Beta) (η₂ := 1 / 2)
    (c₂ := 2 / 3) (α := 5) (τ := 27 / 5) (σ := 5 / 4) (h := alg1H) (wStar := 1)
    (by omega) le_rfl le_rfl hSmooth isProper_two_mul_abs lsc_two_mul_abs
    convex_epigraph_two_mul_abs (by norm_num) (by norm_num) (fun _ ↦ EReal.coe_ne_top _)
    (fun _ _ _ ↦ by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      rw [scgProxStep_def, show constHalf k ω = (1 / 2 : ℝ≥0) from rfl,
        proximalMap_two_mul_abs_one_half, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, smul_eq_mul]
      interval_cases k <;> simp only [alg1W, alg1Y, alg1D] <;> norm_num)
    (fun k hk ω ↦ by
      simp only [Finset.mem_range] at hk
      interval_cases k <;> simp [alg1W, alg1Y, scgMomentumStep_def])
    (fun k hk ω ↦ by
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      interval_cases k <;> simp [alg1D, alg1V, alg1Beta] <;> norm_num)
    (fun ω ↦ by simp only [alg1V, alg1W, finiteSumGrad_unit_quad]; norm_num)
    (fun j hj ω ↦ by
      interval_cases j <;>
        simp only [alg1V, alg1W, sarahGradUpdate_univ_eq, finiteSumGrad_unit_quad] <;> norm_num)
    (fun _ _ ↦ fullBatch_unif_given)
    (fun k hk ω ↦ by
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      interval_cases k <;> simp [alg1Beta, alg1V, betaFR_def] <;> norm_num)
    (fun k hk ω ↦ by
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      interval_cases k <;> simp [alg1V] <;> norm_num)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    MemLp.of_discrete (fun _ _ ↦ MemLp.of_discrete) Integrable.of_finite Integrable.of_finite
    (fun _ _ ↦ Integrable.of_finite) (by norm_num) (by norm_num) (by rw [phiAux_def]; norm_num)
    (by norm_num) ⟨zero_lt_one, le_rfl⟩ hParam
    (fun _ _ _ ↦ by change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl)
    (fun ω ↦ by simp [alg1D])
    (fun k hk ω ↦ by interval_cases k <;> simp [alg1V, alg1D] <;> norm_num)
    (fun ω ↦ by simp [alg1V, alg1D]; norm_num)
    (by simp only [alg1D, alg1V, Real.norm_eq_abs, sq_abs, integral_const_fin2]; norm_num)
    (by
      simp only [finiteSumGrad_unit_quad, alg1W, alg1H, Real.norm_eq_abs, sq_abs]
      rw [integral_const_fin2]; norm_num)
    (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite
    ⟨EReal.coe_ne_top _, isMinOn_unit_quad_one⟩

/-- Non-restarted (`Algorithm 1`, `d₀ = 4 ≠ 11 / 4 = -v₀`, `h₀ = -4`, `σ = 5 / 4`, `τ = 27 / 5`)
trajectory counterexample on `H = ℝ` with `n = 2`, `b = 2`, `m = 2`, constant step size
`η_k ≡ 1 / 2`, `γ = 1`, `L = 1`, `fᵢ(w) = (1 / 2) w² - 3 w`, `φ(w) = 2 |w|`, `c₂ = 2 / 3`,
`α = 5`, `βHat = 1 / 2`, and `β = [2 / 5, 0]`: all hypotheses of `theorem1_alg1` hold (with
`wStar = 1` minimizing `P`), `theorem1_alg1` is instantiated, and the deterministic last-iterate
squared gradient mapping strictly exceeds the uniform inner-iterate average
(`2369 / 4800 < 1369 / 1600`). -/
theorem deterministic_last_iterate_gt_uniform_avg_alg1_const_eta :
    let f : Fin 2 → ℝ → ℝ := fun _ w ↦ (1 / 2) * w ^ 2 - 3 * w
    let g : Fin 2 → ℝ → ℝ := fun _ w ↦ w - 3
    let φ : ℝ → EReal := fun w ↦ ((2 * |w| : ℝ) : EReal)
    let μ := ProbabilityTheory.uniformFinMeasure 2 (by omega)
    let w : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
      | 0 => 1 / 4 | 1 => 5 / 4 | 2 => 77 / 40 | _ + 3 => 117 / 80
    let v : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
      | 0 => -11 / 4 | 1 => -7 / 4 | _ + 2 => -43 / 40
    let d : ℕ → Fin 2 → ℝ := fun k _ ↦ match k with
      | 0 => 4 | 1 => 67 / 20 | _ + 2 => 43 / 40
    let h : Fin 2 → ℝ := fun _ ↦ -4
    let β : ℕ → Fin 2 → ℝ := fun k _ ↦ if k = 1 then 2 / 5 else 0
    HasAvgSmoothGrad 1 f g ∧
      Thm1ParamCond 2 2 2 1 1 (1 / 2) ∧
      φ ≠ 0 ∧
      d 0 ≠ -v 0 ∧
      (∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - (2 / 3 : ℝ))) * ‖v 0 ω‖ ^ 2) ∧
      (∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ (27 / 5 : ℝ) * (5 / 4 : ℝ) ^ 2) ∧
      (∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ (5 / 4 : ℝ) ^ 2) ∧
      (0 < β 1 0 ∧ ∀ k ∈ Finset.Icc 1 2, ∀ ω, |β k ω| ≤ betaFR (v (k - 1) ω) (v k ω)) ∧
      (∀ k ∈ Finset.Icc 1 2, ∀ ω, ‖v k ω‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v (k - 1) ω‖ ^ 2) ∧
      (∀ k < 2, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -(2 / 3 : ℝ) * ⟪v k ω, d k ω⟫_ℝ) ∧
      (φ 1 ≠ ⊤ ∧ IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} 1) ∧
      ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k ω)‖ ^ 2 ∂μ ≤
        (scgXi 2 5 (1 / 2) (1 / 2) (1 / 2) * (1 - 1 / 2) ^ 2 * (1 + 1 / 2)) /
            ((1 : ℝ) * 5 * (1 + 2 * (1 / 2 : ℝ) ^ 2) * (1 / 2) ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ 1) ∂μ +
          scgXi 2 5 (1 / 2) (1 / 2) (1 / 2) *
            ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
          scgC 5 (1 / 2) (27 / 5) (5 / 4) * scgXi 2 5 (1 / 2) (1 / 2) (1 / 2) ∧
      ((2 : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range 3,
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w k ω)‖ ^ 2 ∂μ <
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (1 / 2) (w 2 ω)‖ ^ 2 ∂μ := by
  dsimp only
  refine ⟨hasAvgSmoothGrad_unit_quad 3, by rw [thm1ParamCond_iff]; norm_num, ?_, ?_,
    fun _ ↦ by norm_num, ?_, ?_, ⟨by norm_num, fun k hk ω ↦ ?_⟩, fun k hk ω ↦ ?_,
    fun k hk ω ↦ ?_, ⟨EReal.coe_ne_top _, isMinOn_unit_quad_one⟩, alg1_thm1_bound, ?_⟩
  · intro h0; have h1 := congrFun h0 1
    simp only [abs_one, mul_one, Pi.zero_apply] at h1; norm_num at h1
  · intro h0; have h1 := congrFun h0 0
    simp only [Pi.neg_apply] at h1; norm_num at h1
  · simp only [Real.norm_eq_abs, sq_abs, integral_const_fin2]; norm_num
  · rw [finiteSumGrad_unit_quad]; simp only [Real.norm_eq_abs, sq_abs, integral_const_fin2]
    norm_num
  · rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
    interval_cases k <;> simp [betaFR_def] <;> norm_num
  · rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩; interval_cases k <;> norm_num
  · interval_cases k <;> norm_num
  · refine strict_last_iterate_of_vals ?_ (fun k _ ↦ rfl)
    have hfg : TauCeti.finiteSumGrad (fun (_ : Fin 2) (w : ℝ) ↦ w - 3) = fun t ↦ t - 3 :=
      funext (finiteSumGrad_unit_quad 3)
    rw [hfg, gradMapping_two_mul_abs_one_half, gradMapping_two_mul_abs_one_half,
      gradMapping_two_mul_abs_one_half]
    norm_num

end Counterexamples

end Papers.arxiv_2310_13251

end

end
