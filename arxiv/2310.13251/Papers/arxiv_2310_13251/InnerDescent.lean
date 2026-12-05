module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.Defs

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Proximal-Momentum Single-Step and Inner-Loop Descent Inequalities

Single-step deterministic proximal-momentum descent inequalities, step-size monotonicity of the
composite gradient mapping, and pathwise and integrated inner-loop telescoping descent bounds on
complete real inner product spaces for Wang and Peng, *Stochastic Conjugate Frameworks for
Nonconvex and Nonsmooth Optimization* (`arXiv:2310.13251`), from
`SCG.tex`.

## Main declarations

* `Papers.arxiv_2310_13251.apply_scgProxStep_ne_top`,
  `Papers.arxiv_2310_13251.apply_scgMomentumStep_ne_top_of_ne_top`,
  `Papers.arxiv_2310_13251.apply_scgMomentumStep_ne_top`,
  `Papers.arxiv_2310_13251.apply_iterate_scgMomentumStep_ne_top`: effective-domain preservation
  along proximal and momentum updates.
* `Papers.arxiv_2310_13251.apply_scgMomentumStep_le`,
  `Papers.arxiv_2310_13251.sub_smul_sub_mem_subdifferential_scgProxStep`,
  `Papers.arxiv_2310_13251.toReal_scgMomentumStep_le`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_aux`: smooth quadratic descent,
  subdifferential optimality of the proximal step, regularizer momentum inequality, and
  intermediate composite descent bound.
* `Papers.arxiv_2310_13251.mul_norm_gradMapping_le_scgProxStep`,
  `Papers.arxiv_2310_13251.norm_gradMapping_sq_le_scgProxStep`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_drop_residual`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_sharp`: gradient-mapping
  nonexpansiveness bounds, full single-step composite descent inequality, and `2x`
  firm-nonexpansiveness sharpening for `η ≤ 1`.
* `Papers.arxiv_2310_13251.norm_gradMapping_anti`,
  `Papers.arxiv_2310_13251.mul_norm_gradMapping_mono`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_of_Icc`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_of_Icc_sharp`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_of_Icc_gradMapping_upper`,
  `Papers.arxiv_2310_13251.compositeObj_scgMomentumStep_le_of_Icc_gradMapping_upper_sharp`:
  step-size monotonicity of the composite gradient mapping and uniform step-size range descent
  bounds (and sharpened `η₂ ≤ 1` forms) for arbitrary `η ∈ [η₁, η₂]`.
* `Papers.arxiv_2310_13251.compositeObj_inner_loop_switching_le`,
  `Papers.arxiv_2310_13251.compositeObj_inner_loop_switching_le_sharp`,
  `Papers.arxiv_2310_13251.compositeObj_inner_loop_le_alg1`,
  `Papers.arxiv_2310_13251.compositeObj_inner_loop_le`: pathwise telescoping inner-loop descent
  bounds for the switching (standard and sharpened `η₂ ≤ 1`), general-epoch, and
  deterministic-restart schemes.
* `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_switching_le`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_switching_le_sharp`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_le_alg1`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_le`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_switching_le_gradMapping_upper`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_switching_le_gradMapping_upper_sharp`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_le_alg1_gradMapping_upper`,
  `Papers.arxiv_2310_13251.integral_compositeObj_inner_loop_le_gradMapping_upper`: expectation
  telescoping inner-loop descent bounds (for both random step sizes `η k ω` and fixed upper
  threshold `η₂`, including the sharpened `η₂ ≤ 1` switching variants).
* `Papers.arxiv_2310_13251.hasLipschitzGrad_finiteSumObj_of_avgSmooth`,
  `Papers.arxiv_2310_13251.compositeObj_finiteSumObj_scgMomentumStep_le`,
  `Papers.arxiv_2310_13251.integral_compositeObj_finiteSumObj_inner_loop_le`,
  `Papers.arxiv_2310_13251.integral_compositeObj_finiteSumObj_inner_loop_le_alg1`,
  `Papers.arxiv_2310_13251.integral_compositeObj_finiteSumObj_inner_loop_switching_le`,
  `Papers.arxiv_2310_13251.integral_compositeObj_finiteSumObj_inner_loop_switching_le_sharp`:
  finite-sum specializations under `HasAvgSmoothGrad`.

## Source correspondence

Read against `SCG.tex`:
* Appendix B, `\label{Lemma3_1}` (lines 1246–1251): `apply_scgMomentumStep_le`.
* Appendix B, `\label{Lemma3_2}`–`\label{Lemma3_5}` (lines 1253–1267):
  `sub_smul_sub_mem_subdifferential_scgProxStep`, `toReal_scgMomentumStep_le`.
* Appendix B, `\label{Lemma3_6}` (lines 1269–1277): `compositeObj_scgMomentumStep_le_aux`.
* Appendix B, `\label{Lemma3_7}`–`\label{Lemma3_8}` (lines 1280–1297):
  `mul_norm_gradMapping_le_scgProxStep`, `norm_gradMapping_sq_le_scgProxStep`.
* Appendix B, lines 1299–1313: `compositeObj_scgMomentumStep_le`,
  `compositeObj_scgMomentumStep_le_drop_residual`, `compositeObj_scgMomentumStep_le_of_Icc`;
  firm-nonexpansiveness `2x` sharpening for `η ≤ 1`: `compositeObj_scgMomentumStep_le_sharp`,
  `compositeObj_scgMomentumStep_le_of_Icc_sharp`,
  `compositeObj_scgMomentumStep_le_of_Icc_gradMapping_upper_sharp`.
* Section 4.3, `\label{lemma3}` (lines 504–514) and Appendix B (lines 1314–1347):
  `compositeObj_inner_loop_le`, `integral_compositeObj_inner_loop_le`,
  `integral_compositeObj_finiteSumObj_inner_loop_le`.
* Appendix C, `\label{Thm_1}` (lines 1356–1363): `compositeObj_inner_loop_le_alg1`,
  `integral_compositeObj_inner_loop_le_alg1`,
  `integral_compositeObj_finiteSumObj_inner_loop_le_alg1`.
* Appendix D, lines 1451–1458 (and Section 5.1 Theorem 3 display, line 800):
  `compositeObj_inner_loop_switching_le`, `compositeObj_inner_loop_switching_le_sharp`,
  `integral_compositeObj_inner_loop_switching_le`,
  `integral_compositeObj_inner_loop_switching_le_sharp`,
  `integral_compositeObj_inner_loop_switching_le_gradMapping_upper_sharp`,
  `integral_compositeObj_finiteSumObj_inner_loop_switching_le`,
  `integral_compositeObj_finiteSumObj_inner_loop_switching_le_sharp`.

## Source notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Private algebraic and Finset helpers -/

private lemma range_succ_eq_insert_Icc (m : ℕ) :
    Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
private lemma sum_range_succ_eq_add_sum_Icc (m : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), F k = F 0 + ∑ k ∈ Finset.Icc 1 m, F k := by
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
private lemma sum_range_succ_partition {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m)
    (F : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), F k = F 0 + (∑ k ∈ S, F k) + ∑ k ∈ Finset.Icc 1 m \ S, F k := by
  rw [sum_range_succ_eq_add_sum_Icc, ← Finset.sum_sdiff hS]; ring
private lemma mem_range_succ_of_mem_Icc {m k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    k ∈ Finset.range (m + 1) := by
  simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
private lemma norm_add_conj_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g v dPrev : H} {β βHat : ℝ} (hβ : |β| ≤ βHat) :
    ‖g + (-v + β • dPrev)‖ ^ 2 ≤ 2 * ‖g - v‖ ^ 2 + 2 * βHat ^ 2 * ‖dPrev‖ ^ 2 := by
  rw [show g + (-v + β • dPrev) = (g - v) + β • dPrev by abel]
  have htri : ‖(g - v) + β • dPrev‖ ≤ ‖g - v‖ + |β| * ‖dPrev‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hsq1 : ‖(g - v) + β • dPrev‖ ^ 2 ≤ (‖g - v‖ + |β| * ‖dPrev‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (‖g - v‖ + |β| * ‖dPrev‖) ^ 2 ≤ 2 * ‖g - v‖ ^ 2 + 2 * (|β| * ‖dPrev‖) ^ 2 := by
    nlinarith [sq_nonneg (‖g - v‖ - |β| * ‖dPrev‖)]
  have hmul : (|β| * ‖dPrev‖) ^ 2 ≤ βHat ^ 2 * ‖dPrev‖ ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg β]) (sq_nonneg _)
  linarith

/-! ### Effective-domain preservation and single-step proximal-momentum bounds -/

section EffectiveDomain
/-- Convex combinations in `scgMomentumStep` with `γ ∈ [0, 1]` preserve finiteness of an
extended-real functional with convex epigraph. -/
theorem apply_scgMomentumStep_ne_top_of_ne_top {H : Type*} [AddCommGroup H] [Module ℝ H]
    {φ : H → EReal} {γ : ℝ} {w y : H} (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hγ : γ ∈ Set.Icc 0 1) (hw : φ w ≠ ⊤) (hy : φ y ≠ ⊤) : φ (scgMomentumStep γ w y) ≠ ⊤ := by
  rw [scgMomentumStep_def]
  exact TauCeti.convex_setOf_ne_top hconv hw hy (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
end EffectiveDomain

section SmoothMomentum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Smooth quadratic descent along a momentum combination `scgMomentumStep γ w y` for an
`L`-smooth function `f` with gradient `g_f`. -/
theorem apply_scgMomentumStep_le {L : ℝ} {f : H → ℝ} {g_f : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g_f) (γ : ℝ) (w y : H) :
    f (scgMomentumStep γ w y) ≤ f w + γ * ⟪g_f w, y - w⟫ + L * γ ^ 2 / 2 * ‖y - w‖ ^ 2 := by
  have hdesc := hf.apply_le_add_inner_add_div_norm_sq w (scgMomentumStep γ w y)
  rw [scgMomentumStep_sub_eq, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hdesc; linarith
end SmoothMomentum

section SingleStepHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under Hilbert proximal hypotheses and `0 < η`, the proximal update `scgProxStep φ η w d`
lies in the effective domain `{x | φ x ≠ ⊤}`. -/
theorem apply_scgProxStep_ne_top {φ : H → EReal} {η : ℝ≥0} (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η)
    (w d : H) : φ (scgProxStep φ η w d) ≠ ⊤ := by
  rw [scgProxStep_def]; exact TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hη (w + (η : ℝ) • d)
/-- Under Hilbert proximal hypotheses, `0 < η`, `γ ∈ [0, 1]`, and `φ w ≠ ⊤`, the composite
proximal-momentum step `scgMomentumStep γ w (scgProxStep φ η w d)` stays in `{x | φ x ≠ ⊤}`. -/
theorem apply_scgMomentumStep_ne_top {φ : H → EReal} {η : ℝ≥0} {γ : ℝ} {w : H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (hγ : γ ∈ Set.Icc 0 1)
    (hw : φ w ≠ ⊤) (d : H) : φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≠ ⊤ :=
  apply_scgMomentumStep_ne_top_of_ne_top hconv hγ hw
    (apply_scgProxStep_ne_top hφ hlsc hconv hη w d)
/-- Effective-domain preservation along an inner loop of proximal-momentum iterates: if
`φ (w 0) ≠ ⊤` and each step `k ≤ m` uses `0 < η k`, `γ ∈ [0, 1]`,
`y k = scgProxStep φ (η k) (w k) (d k)`, and `w (k + 1) = scgMomentumStep γ (w k) (y k)`, then
`φ (w k) ≠ ⊤` for all `k ≤ m + 1`. -/
theorem apply_iterate_scgMomentumStep_ne_top {φ : H → EReal} {m : ℕ} {γ : ℝ} {w y d : ℕ → H}
    {η : ℕ → ℝ≥0} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hγ : γ ∈ Set.Icc 0 1) (hw0 : φ (w 0) ≠ ⊤)
    (hη : ∀ k ∈ Finset.range (m + 1), 0 < η k)
    (hy : ∀ k ∈ Finset.range (m + 1), y k = scgProxStep φ (η k) (w k) (d k))
    (hw : ∀ k ∈ Finset.range (m + 1), w (k + 1) = scgMomentumStep γ (w k) (y k))
    {k : ℕ} (hk : k ≤ m + 1) : φ (w k) ≠ ⊤ := by
  induction k with
  | zero => exact hw0
  | succ k ih =>
    have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    rw [hw k hk_mem, hy k hk_mem]
    exact apply_scgMomentumStep_ne_top hφ hlsc hconv (hη k hk_mem) hγ (ih (by omega)) (d k)
/-- Subdifferential optimality of `scgProxStep`: for proper lower semicontinuous convex `φ` and
`0 < η`, `d - η⁻¹ • (scgProxStep φ η w d - w)` belongs to `∂φ(scgProxStep φ η w d)`. -/
theorem sub_smul_sub_mem_subdifferential_scgProxStep {φ : H → EReal} {η : ℝ≥0}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (w d : H) :
    d - (η : ℝ)⁻¹ • (scgProxStep φ η w d - w) ∈
      TauCeti.subdifferential (innerₗ H) φ (scgProxStep φ η w d) := by
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hη (w + (η : ℝ) • d)
  rw [← scgProxStep_def φ η w d] at hsub
  have heq : (η : ℝ)⁻¹ • (w + (η : ℝ) • d - scgProxStep φ η w d) =
      d - (η : ℝ)⁻¹ • (scgProxStep φ η w d - w) := by
    rw [show w + (η : ℝ) • d - scgProxStep φ η w d =
          (η : ℝ) • d - (scgProxStep φ η w d - w) by abel,
      smul_sub, inv_smul_smul₀ (NNReal.coe_pos.2 hη).ne']
  rwa [heq] at hsub

/-- Convexity and proximal-optimality inequality for the nonsmooth regularizer along a
proximal-momentum step: for `φ w ≠ ⊤`, `0 < η`, and `γ ∈ [0, 1]`,
`(φ (scgMomentumStep γ w y)).toReal ≤ (φ w).toReal + γ * ⟪d, y - w⟫ - (γ / η) * ‖y - w‖ ^ 2`
where `y = scgProxStep φ η w d`. -/
theorem toReal_scgMomentumStep_le {φ : H → EReal} {η : ℝ≥0} {γ : ℝ} {w : H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (hγ : γ ∈ Set.Icc 0 1)
    (hw : φ w ≠ ⊤) (d : H) :
    (φ (scgMomentumStep γ w (scgProxStep φ η w d))).toReal ≤
      (φ w).toReal + γ * ⟪d, scgProxStep φ η w d - w⟫ -
        (γ / (η : ℝ)) * ‖scgProxStep φ η w d - w‖ ^ 2 := by
  set y := scgProxStep φ η w d
  have hy : φ y ≠ ⊤ := apply_scgProxStep_ne_top hφ hlsc hconv hη w d
  have hcvx := (TauCeti.convexOn_toReal hconv hφ.ne_bot).2 hw hy (sub_nonneg.2 hγ.2) hγ.1
    (sub_add_cancel 1 γ)
  simp only [smul_eq_mul] at hcvx; rw [← scgMomentumStep_def] at hcvx
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (sub_smul_sub_mem_subdifferential_scgProxStep hφ hlsc hconv hη w d) hw
  change (φ y).toReal + ⟪w - y, d - (η : ℝ)⁻¹ • (y - w)⟫ ≤ (φ w).toReal at hsub
  rw [show w - y = -(y - w) by abel, inner_neg_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm d (y - w)] at hsub
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (φ y).toReal - (φ w).toReal ≤ ⟪d, y - w⟫ - (η : ℝ)⁻¹ * ‖y - w‖ ^ 2) hγ.1
  have hdiv : γ * ((η : ℝ)⁻¹ * ‖y - w‖ ^ 2) = (γ / (η : ℝ)) * ‖y - w‖ ^ 2 := by
    rw [div_eq_mul_inv]; ring
  linarith
private lemma compositeObj_scgMomentumStep_le_inner {L : ℝ} {f : H → ℝ} {g_f : H → H}
    {φ : H → EReal} {η : ℝ≥0} {γ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (hγ : γ ∈ Set.Icc 0 1)
    (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w + γ * ⟪g_f w + d, scgProxStep φ η w d - w⟫ +
        (L * γ ^ 2 / 2 - γ / (η : ℝ)) * ‖scgProxStep φ η w d - w‖ ^ 2 := by
  set y := scgProxStep φ η w d
  have hf_le := apply_scgMomentumStep_le hf γ w y
  have hφ_le := toReal_scgMomentumStep_le hφ hlsc hconv hη hγ hw d
  have hmul_inner : γ * ⟪g_f w, y - w⟫ + γ * ⟪d, y - w⟫ = γ * ⟪g_f w + d, y - w⟫ := by
    rw [← mul_add, inner_add_left]
  simp only [TauCeti.compositeObj_def]; linarith
/-- Intermediate single-step composite descent inequality before incorporating the gradient-mapping
lower bound: for `L`-smooth `(f, g_f)`, proper lower semicontinuous convex `φ`, `0 < η`,
`γ ∈ [0, 1]`, and `φ w ≠ ⊤`, letting `y = scgProxStep φ η w d`,
`P(scgMomentumStep γ w y) ≤ P(w) + (γ / 2) * ‖g_f w + d‖ ^ 2 +
  (γ / 2 - γ / η + L * γ ^ 2 / 2) * ‖y - w‖ ^ 2 - (γ / 2) * ‖g_f w + d - (y - w)‖ ^ 2`. -/
theorem compositeObj_scgMomentumStep_le_aux {L : ℝ} {f : H → ℝ} {g_f : H → H} {φ : H → EReal}
    {η : ℝ≥0} {γ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f) (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η)
    (hγ : γ ∈ Set.Icc 0 1) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w + (γ / 2) * ‖g_f w + d‖ ^ 2 +
        (γ / 2 - γ / (η : ℝ) + L * γ ^ 2 / 2) * ‖scgProxStep φ η w d - w‖ ^ 2 -
        (γ / 2) * ‖g_f w + d - (scgProxStep φ η w d - w)‖ ^ 2 := by
  have hcomb := compositeObj_scgMomentumStep_le_inner hf hφ hlsc hconv hη hγ hw d
  have hpol : ⟪g_f w + d, scgProxStep φ η w d - w⟫ =
      (‖g_f w + d‖ ^ 2 + ‖scgProxStep φ η w d - w‖ ^ 2 -
        ‖g_f w + d - (scgProxStep φ η w d - w)‖ ^ 2) / 2 := by
    linarith [norm_sub_sq_real (g_f w + d) (scgProxStep φ η w d - w)]
  rw [hpol] at hcomb; linarith
/-- Triangle-inequality and proximal-nonexpansiveness bound on the scaled gradient mapping:
`η * ‖gradMapping g_f φ η w‖ ≤ ‖scgProxStep φ η w d - w‖ + η * ‖g_f w + d‖`. -/
theorem mul_norm_gradMapping_le_scgProxStep {φ : H → EReal} {η : ℝ≥0} (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η)
    (g_f : H → H) (w d : H) :
    (η : ℝ) * ‖TauCeti.gradMapping g_f φ η w‖ ≤
      ‖scgProxStep φ η w d - w‖ + (η : ℝ) * ‖g_f w + d‖ := by
  set y := scgProxStep φ η w d
  rw [← TauCeti.norm_proxGradStep_sub_eq g_f φ hη w]
  have htri : ‖TauCeti.proxGradStep g_f φ η w - w‖ ≤
      ‖y - w‖ + ‖TauCeti.proxGradStep g_f φ η w - y‖ :=
    (show ‖TauCeti.proxGradStep g_f φ η w - w‖ =
      ‖(y - w) + (TauCeti.proxGradStep g_f φ η w - y)‖ by abel_nf).trans_le (norm_add_le _ _)
  have hlip := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hη).dist_le_mul
    (w - (η : ℝ) • g_f w) (w + (η : ℝ) • d)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [← TauCeti.proxGradStep_def g_f φ η w, ← scgProxStep_def φ η w d,
    show w - (η : ℝ) • g_f w - (w + (η : ℝ) • d) = -((η : ℝ) • (g_f w + d)) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg η)] at hlip
  linarith
/-- Squared gradient-mapping upper bound via proximal nonexpansiveness: for `0 < η`,
`η ^ 2 * ‖gradMapping g_f φ η w‖ ^ 2 ≤
  2 * ‖scgProxStep φ η w d - w‖ ^ 2 + 2 * η ^ 2 * ‖g_f w + d‖ ^ 2`. -/
theorem norm_gradMapping_sq_le_scgProxStep {φ : H → EReal} {η : ℝ≥0} (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η)
    (g_f : H → H) (w d : H) :
    (η : ℝ) ^ 2 * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 ≤
      2 * ‖scgProxStep φ η w d - w‖ ^ 2 + 2 * (η : ℝ) ^ 2 * ‖g_f w + d‖ ^ 2 := by
  have h := mul_norm_gradMapping_le_scgProxStep hφ hlsc hconv hη g_f w d
  have hsq1 : ((η : ℝ) * ‖TauCeti.gradMapping g_f φ η w‖) ^ 2 ≤
      (‖scgProxStep φ η w d - w‖ + (η : ℝ) * ‖g_f w + d‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (NNReal.coe_nonneg η) (norm_nonneg _)) h 2
  have hsq2 : (‖scgProxStep φ η w d - w‖ + (η : ℝ) * ‖g_f w + d‖) ^ 2 ≤
      2 * ‖scgProxStep φ η w d - w‖ ^ 2 + 2 * ((η : ℝ) * ‖g_f w + d‖) ^ 2 := by
    nlinarith [sq_nonneg (‖scgProxStep φ η w d - w‖ - (η : ℝ) * ‖g_f w + d‖)]
  rw [mul_pow] at hsq1 hsq2; linarith
/-- Full deterministic single-step composite descent inequality for the proximal-momentum update
retaining the nonpositive quadratic residual `- (γ / 2) * ‖g_f w + d - (y - w)‖ ^ 2`. -/
theorem compositeObj_scgMomentumStep_le {L : ℝ} {f : H → ℝ} {g_f : H → H} {φ : H → EReal}
    {η : ℝ≥0} {γ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f) (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η)
    (hγ : γ ∈ Set.Icc 0 1) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * (η : ℝ) ^ 2 / 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 +
        (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 -
        (γ / 2) * ‖g_f w + d - (scgProxStep φ η w d - w)‖ ^ 2 := by
  have haux := compositeObj_scgMomentumStep_le_aux hf hφ hlsc hconv hη hγ hw d
  have hgrad := mul_le_mul_of_nonneg_left
    (norm_gradMapping_sq_le_scgProxStep hφ hlsc hconv hη g_f w d) (div_nonneg hγ.1 zero_le_two)
  have halg1 : (γ / 2) * ((η : ℝ) ^ 2 * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2) =
      (γ * (η : ℝ) ^ 2 / 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 := by ring
  have halg2 : (γ / 2) * (2 * ‖scgProxStep φ η w d - w‖ ^ 2 + 2 * (η : ℝ) ^ 2 * ‖g_f w + d‖ ^ 2) =
      γ * ‖scgProxStep φ η w d - w‖ ^ 2 + γ * (η : ℝ) ^ 2 * ‖g_f w + d‖ ^ 2 := by ring
  have halg3 : (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖g_f w + d‖ ^ 2 =
      (γ / 2) * ‖g_f w + d‖ ^ 2 + γ * (η : ℝ) ^ 2 * ‖g_f w + d‖ ^ 2 := by ring
  have halg4 : (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 =
      -(γ / 2 - γ / (η : ℝ) + L * γ ^ 2 / 2) * ‖scgProxStep φ η w d - w‖ ^ 2 -
        γ * ‖scgProxStep φ η w d - w‖ ^ 2 := by ring
  linarith
/-- Deterministic single-step composite descent inequality obtained by dropping the nonpositive
quadratic residual term. -/
theorem compositeObj_scgMomentumStep_le_drop_residual {L : ℝ} {f : H → ℝ} {g_f : H → H}
    {φ : H → EReal} {η : ℝ≥0} {γ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (hγ : γ ∈ Set.Icc 0 1)
    (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * (η : ℝ) ^ 2 / 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 +
        (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 := by
  have h := compositeObj_scgMomentumStep_le hf hφ hlsc hconv hη hγ hw d
  linarith [mul_nonneg (div_nonneg hγ.1 zero_le_two)
    (sq_nonneg ‖g_f w + d - (scgProxStep φ η w d - w)‖)]

private lemma norm_sub_proxGradStep_sq_le_inner {φ : H → EReal} {η : ℝ≥0}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (g_f : H → H) (w d : H) :
    ‖scgProxStep φ η w d - TauCeti.proxGradStep g_f φ η w‖ ^ 2 ≤
      (η : ℝ) * ⟪g_f w + d, scgProxStep φ η w d - TauCeti.proxGradStep g_f φ η w⟫ := by
  set y := scgProxStep φ η w d; set z := TauCeti.proxGradStep g_f φ η w; set ζ := y - z
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential g_f hφ hlsc hconv hη w)
    (sub_smul_sub_mem_subdifferential_scgProxStep hφ hlsc hconv hη w d)
  simp only [innerₗ_apply_apply] at hmono
  have hdiff : (d - (η : ℝ)⁻¹ • (y - w)) - (TauCeti.gradMapping g_f φ η w - g_f w) =
      (g_f w + d) - (η : ℝ)⁻¹ • ζ := by
    dsimp only [ζ, z]; rw [TauCeti.gradMapping_of_pos g_f φ hη w]; module
  have hnonneg : 0 ≤ ⟪ζ, (g_f w + d) - (η : ℝ)⁻¹ • ζ⟫ := by
    rw [← hdiff, inner_sub_right]; linarith
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (g_f w + d) ζ] at hnonneg
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (η : ℝ)⁻¹ * ‖ζ‖ ^ 2 ≤ ⟪g_f w + d, ζ⟫) (NNReal.coe_nonneg η)
  rwa [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_pos.2 hη).ne', one_mul] at hmul

omit [CompleteSpace H] in
private lemma firm_nonexp_quad_nonneg {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {u v ζ : H}
    (hfirm : ‖ζ‖ ^ 2 ≤ η * ⟪u, ζ⟫) :
    0 ≤ ((1 + 2 * η ^ 2) / 2) * ‖u‖ ^ 2 + (3 / 2) * ‖v‖ ^ 2 - ⟪u, v⟫ - ‖ζ - v‖ ^ 2 := by
  have hid : ((1 + 2 * η ^ 2) / 2) * ‖u‖ ^ 2 + (3 / 2) * ‖v‖ ^ 2 - ⟪u, v⟫ - ‖ζ - v‖ ^ 2 =
      (1 / 2) * ‖v + ((2 : ℝ) • ζ - u)‖ ^ 2 +
        (η ^ 2 * ‖u‖ ^ 2 + 2 * ⟪u, ζ⟫ - 3 * ‖ζ‖ ^ 2) := by
    have h1 := norm_sub_sq_real ζ v
    have h2 := norm_add_sq_real v ((2 : ℝ) • ζ - u)
    have h3 := norm_sub_sq_real ((2 : ℝ) • ζ) u
    rw [real_inner_comm v ζ] at h1
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm u v] at h2
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, real_inner_smul_left,
      real_inner_comm u ζ] at h3
    linarith
  have h2inn : (2 / η) * ‖ζ‖ ^ 2 ≤ 2 * ⟪u, ζ⟫ := by
    have h := mul_le_mul_of_nonneg_left hfirm (div_nonneg zero_le_two hη0.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hη0.ne'] at h
  have htail : 0 ≤ η ^ 2 * ‖u‖ ^ 2 + 2 * ⟪u, ζ⟫ - 3 * ‖ζ‖ ^ 2 := by
    rcases le_or_gt η (2 / 3) with h23 | h23
    · have hc : 0 ≤ 2 / η - 3 := sub_nonneg.2 ((le_div_iff₀ hη0).2 (by linarith))
      nlinarith [sq_nonneg ‖u‖, sq_nonneg η, sq_nonneg ‖ζ‖]
    · have hc : 2 / η - 3 ≤ 0 := sub_nonpos.2 ((div_le_iff₀ hη0).2 (by linarith))
      have hnorm : ‖ζ‖ ≤ η * ‖u‖ := by
        have hcs : ‖ζ‖ ^ 2 ≤ η * (‖u‖ * ‖ζ‖) :=
          hfirm.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm u ζ) hη0.le)
        rcases eq_or_lt_of_le (norm_nonneg ζ) with h0 | hpos
        · rw [← h0]; positivity
        · exact le_of_mul_le_mul_right (by nlinarith : ‖ζ‖ * ‖ζ‖ ≤ (η * ‖u‖) * ‖ζ‖) hpos
      have hsq : ‖ζ‖ ^ 2 ≤ η ^ 2 * ‖u‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg ζ) hnorm 2
      have hmul : (2 / η - 3) * (η ^ 2 * ‖u‖ ^ 2) ≤ (2 / η - 3) * ‖ζ‖ ^ 2 :=
        mul_le_mul_of_nonpos_left hsq hc
      have heq : η ^ 2 * ‖u‖ ^ 2 + (2 / η - 3) * (η ^ 2 * ‖u‖ ^ 2) =
          2 * η * (1 - η) * ‖u‖ ^ 2 := by field_simp [hη0.ne']; ring
      have hpos : 0 ≤ 2 * η * (1 - η) * ‖u‖ ^ 2 := by
        have : 0 ≤ 1 - η := sub_nonneg.2 hη1; positivity
      linarith
  linarith [sq_nonneg ‖v + ((2 : ℝ) • ζ - u)‖]

/-- Sharpened deterministic single-step composite descent inequality for `(η : ℝ) ≤ 1`: using
firm nonexpansiveness of the proximal operator, the gradient-mapping descent coefficient doubles
from `γ * η ^ 2 / 2` to `γ * η ^ 2` while preserving the remaining step coefficients. -/
theorem compositeObj_scgMomentumStep_le_sharp {L : ℝ} {f : H → ℝ} {g_f : H → H} {φ : H → EReal}
    {η : ℝ≥0} {γ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f) (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η)
    (hη1 : (η : ℝ) ≤ 1) (hγ : γ ∈ Set.Icc 0 1) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * (η : ℝ) ^ 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 +
        (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 := by
  set y := scgProxStep φ η w d; set z := TauCeti.proxGradStep g_f φ η w
  set u := g_f w + d; set v := y - w; set ζ := y - z
  have hinner := compositeObj_scgMomentumStep_le_inner hf hφ hlsc hconv hη hγ hw d
  change TauCeti.compositeObj f φ (scgMomentumStep γ w y) ≤
    TauCeti.compositeObj f φ w + γ * ⟪u, v⟫ + (L * γ ^ 2 / 2 - γ / (η : ℝ)) * ‖v‖ ^ 2 at hinner
  have hfirm := norm_sub_proxGradStep_sq_le_inner hφ hlsc hconv hη g_f w d
  have hquad := mul_le_mul_of_nonneg_left
    (firm_nonexp_quad_nonneg (NNReal.coe_pos.2 hη) hη1 (u := u) (v := v) (ζ := ζ) hfirm) hγ.1
  rw [mul_zero] at hquad
  have hgrad_vec : (η : ℝ) • TauCeti.gradMapping g_f φ η w = ζ - v := by
    dsimp only [ζ, v, z]; rw [TauCeti.proxGradStep_eq_sub_smul_gradMapping g_f φ hη w]; abel
  have hgrad_γ : γ * ‖ζ - v‖ ^ 2 = (γ * (η : ℝ) ^ 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 := by
    have hnorm : (η : ℝ) ^ 2 * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 = ‖ζ - v‖ ^ 2 := by
      rw [← hgrad_vec, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg η), mul_pow]
    rw [← hnorm]; ring
  have halg2 : γ * (((1 + 2 * (η : ℝ) ^ 2) / 2) * ‖u‖ ^ 2 + (3 / 2) * ‖v‖ ^ 2 - ⟪u, v⟫ -
        ‖ζ - v‖ ^ 2) =
      (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖u‖ ^ 2 + (3 / 2 * γ) * ‖v‖ ^ 2 - γ * ⟪u, v⟫ -
        γ * ‖ζ - v‖ ^ 2 := by ring
  have halg3 : (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖v‖ ^ 2 =
      -(L * γ ^ 2 / 2 - γ / (η : ℝ)) * ‖v‖ ^ 2 - (3 / 2 * γ) * ‖v‖ ^ 2 := by ring
  change TauCeti.compositeObj f φ (scgMomentumStep γ w y) ≤
    TauCeti.compositeObj f φ w - (γ * (η : ℝ) ^ 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 +
      (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖u‖ ^ 2 -
      (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖v‖ ^ 2
  linarith

/-! ### Step-size monotonicity of the gradient mapping and range descent bounds -/

private lemma gradMapping_norm_factor_nonneg {φ : H → EReal} {η₁ η₂ : ℝ≥0}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (g : H → H) (w : H) :
    0 ≤ (‖TauCeti.gradMapping g φ η₁ w‖ - ‖TauCeti.gradMapping g φ η₂ w‖) *
      ((η₂ : ℝ) * ‖TauCeti.gradMapping g φ η₂ w‖ - (η₁ : ℝ) * ‖TauCeti.gradMapping g φ η₁ w‖) := by
  set G₁ := TauCeti.gradMapping g φ η₁ w; set G₂ := TauCeti.gradMapping g φ η₂ w
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential g hφ hlsc hconv hη₂ w)
    (TauCeti.gradMapping_sub_mem_subdifferential g hφ hlsc hconv hη₁ w)
  simp only [innerₗ_apply_apply] at hmono
  have hdiff : TauCeti.proxGradStep g φ η₁ w - TauCeti.proxGradStep g φ η₂ w =
      (η₂ : ℝ) • G₂ - (η₁ : ℝ) • G₁ := by
    rw [TauCeti.proxGradStep_eq_sub_smul_gradMapping g φ hη₁ w,
      TauCeti.proxGradStep_eq_sub_smul_gradMapping g φ hη₂ w]; abel
  have hnonneg : 0 ≤ ⟪(η₂ : ℝ) • G₂ - (η₁ : ℝ) • G₁, G₁ - G₂⟫ := by
    rw [← hdiff, show G₁ - G₂ = (G₁ - g w) - (G₂ - g w) by abel, inner_sub_right]; linarith
  have hexp : ⟪(η₂ : ℝ) • G₂ - (η₁ : ℝ) • G₁, G₁ - G₂⟫ =
      ((η₁ : ℝ) + (η₂ : ℝ)) * ⟪G₁, G₂⟫ - (η₁ : ℝ) * ‖G₁‖ ^ 2 - (η₂ : ℝ) * ‖G₂‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm G₂ G₁]; ring
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm G₁ G₂)
    (add_nonneg (NNReal.coe_nonneg η₁) (NNReal.coe_nonneg η₂))
  nlinarith
/-- **Antitonicity of the composite gradient mapping norm in the step size:** for proper lower
semicontinuous convex `φ` and `0 < η₁ ≤ η₂`,
`‖gradMapping g φ η₂ w‖ ≤ ‖gradMapping g φ η₁ w‖`. -/
theorem norm_gradMapping_anti {φ : H → EReal} {η₁ η₂ : ℝ≥0} (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη₁ : 0 < η₁)
    (hη : η₁ ≤ η₂) (g : H → H) (w : H) :
    ‖TauCeti.gradMapping g φ η₂ w‖ ≤ ‖TauCeti.gradMapping g φ η₁ w‖ := by
  have hfac := gradMapping_norm_factor_nonneg hφ hlsc hconv hη₁ (hη₁.trans_le hη) g w
  by_contra! hgt
  have hpos2 : 0 < (η₂ : ℝ) * ‖TauCeti.gradMapping g φ η₂ w‖ -
      (η₁ : ℝ) * ‖TauCeti.gradMapping g φ η₁ w‖ := by
    have h1 := mul_lt_mul_of_pos_left hgt (NNReal.coe_pos.2 hη₁)
    have h2 := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hη)
      (norm_nonneg (TauCeti.gradMapping g φ η₂ w))
    linarith
  linarith [mul_neg_of_neg_of_pos (sub_neg.2 hgt) hpos2]
/-- **Monotonicity of the proximal-gradient displacement norm in the step size:** for proper lower
semicontinuous convex `φ` and `0 < η₁ ≤ η₂`,
`(η₁ : ℝ) * ‖gradMapping g φ η₁ w‖ ≤ (η₂ : ℝ) * ‖gradMapping g φ η₂ w‖`. -/
theorem mul_norm_gradMapping_mono {φ : H → EReal} {η₁ η₂ : ℝ≥0} (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη₁ : 0 < η₁)
    (hη : η₁ ≤ η₂) (g : H → H) (w : H) :
    (η₁ : ℝ) * ‖TauCeti.gradMapping g φ η₁ w‖ ≤ (η₂ : ℝ) * ‖TauCeti.gradMapping g φ η₂ w‖ := by
  have hfac := gradMapping_norm_factor_nonneg hφ hlsc hconv hη₁ (hη₁.trans_le hη) g w
  by_contra! hgt
  have hpos1 : 0 < ‖TauCeti.gradMapping g φ η₁ w‖ - ‖TauCeti.gradMapping g φ η₂ w‖ := by
    have h1 := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hη)
      (norm_nonneg (TauCeti.gradMapping g φ η₂ w))
    linarith [lt_of_mul_lt_mul_left (h1.trans_lt hgt) (NNReal.coe_nonneg η₁)]
  linarith [mul_neg_of_pos_of_neg hpos1 (sub_neg.2 hgt)]
private lemma scgMomentumStep_icc_coeff_bounds {L γ η₁ η η₂ a b c : ℝ} (hγ0 : 0 ≤ γ)
    (hη₁ : 0 < η₁) (hη_lo : η₁ ≤ η) (hη_hi : η ≤ η₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (γ * η₁ ^ 2) * a ≤ (γ * η ^ 2) * a ∧
      (γ / 2) * (1 + 2 * η ^ 2) * b ≤ (γ / 2) * (1 + 2 * η₂ ^ 2) * b ∧
      (γ / 2) * (2 / η₂ - L * γ - 3) * c ≤ (γ / 2) * (2 / η - L * γ - 3) * c := by
  have hη_posR : 0 < η := hη₁.trans_le hη_lo
  have hsq1 : η₁ ^ 2 ≤ η ^ 2 := by nlinarith
  have hsq2 : η ^ 2 ≤ η₂ ^ 2 := by nlinarith
  refine ⟨mul_le_mul_of_nonneg_right (by nlinarith) ha,
    mul_le_mul_of_nonneg_right (by nlinarith) hb, mul_le_mul_of_nonneg_right ?_ hc⟩
  have hdiv := div_le_div_of_nonneg_left zero_le_two hη_posR hη_hi
  nlinarith
/-- Variable step-size range corollary of `compositeObj_scgMomentumStep_le`: for any step size
`η : ℝ≥0` satisfying `0 < η₁ ≤ (η : ℝ) ≤ η₂`, all step-dependent coefficients are uniformly
bounded in terms of `η₁` and `η₂`. -/
theorem compositeObj_scgMomentumStep_le_of_Icc {L : ℝ} {f : H → ℝ} {g_f : H → H} {φ : H → EReal}
    {η : ℝ≥0} {γ η₁ η₂ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁)
    (hη_lo : η₁ ≤ (η : ℝ)) (hη_hi : (η : ℝ) ≤ η₂) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * η₁ ^ 2 / 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 -
        (γ / 2) * ‖g_f w + d - (scgProxStep φ η w d - w)‖ ^ 2 := by
  have hstep := compositeObj_scgMomentumStep_le hf hφ hlsc hconv
    (NNReal.coe_pos.1 (hη₁.trans_le hη_lo)) hγ hw d
  obtain ⟨h1, h2, h3⟩ := scgMomentumStep_icc_coeff_bounds (L := L) hγ.1 hη₁ hη_lo hη_hi
    (sq_nonneg ‖TauCeti.gradMapping g_f φ η w‖) (sq_nonneg ‖g_f w + d‖)
    (sq_nonneg ‖scgProxStep φ η w d - w‖)
  linarith
/-- Sharpened variable step-size range corollary of `compositeObj_scgMomentumStep_le_sharp` for
`0 < η₁ ≤ (η : ℝ) ≤ η₂ ≤ 1`, retaining the doubled gradient-mapping coefficient `γ * η₁ ^ 2`. -/
theorem compositeObj_scgMomentumStep_le_of_Icc_sharp {L : ℝ} {f : H → ℝ} {g_f : H → H}
    {φ : H → EReal} {η : ℝ≥0} {γ η₁ η₂ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁)
    (hη_lo : η₁ ≤ (η : ℝ)) (hη_hi : (η : ℝ) ≤ η₂) (hη₂ : η₂ ≤ 1) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * η₁ ^ 2) * ‖TauCeti.gradMapping g_f φ η w‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 := by
  have hstep := compositeObj_scgMomentumStep_le_sharp hf hφ hlsc hconv
    (NNReal.coe_pos.1 (hη₁.trans_le hη_lo)) (hη_hi.trans hη₂) hγ hw d
  obtain ⟨h1, h2, h3⟩ := scgMomentumStep_icc_coeff_bounds (L := L) hγ.1 hη₁ hη_lo hη_hi
    (sq_nonneg ‖TauCeti.gradMapping g_f φ η w‖) (sq_nonneg ‖g_f w + d‖)
    (sq_nonneg ‖scgProxStep φ η w d - w‖)
  linarith
/-- Fixed upper-threshold gradient-mapping variant of `compositeObj_scgMomentumStep_le_of_Icc`:
using `norm_gradMapping_anti`, the random-step gradient mapping `‖gradMapping g_f φ η w‖ ^ 2` is
lower-bounded by the fixed-step `‖gradMapping g_f φ η₂ w‖ ^ 2` whenever `0 < η₁ ≤ (η : ℝ)` and
`η ≤ η₂`. -/
theorem compositeObj_scgMomentumStep_le_of_Icc_gradMapping_upper {L : ℝ} {f : H → ℝ} {g_f : H → H}
    {φ : H → EReal} {η η₂ : ℝ≥0} {γ η₁ : ℝ} {w : H} (hf : TauCeti.HasLipschitzGrad L f g_f)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁)
    (hη_lo : η₁ ≤ (η : ℝ)) (hη_hi : η ≤ η₂) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * η₁ ^ 2 / 2) * ‖TauCeti.gradMapping g_f φ η₂ w‖ ^ 2 +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / (η₂ : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 -
        (γ / 2) * ‖g_f w + d - (scgProxStep φ η w d - w)‖ ^ 2 := by
  have hstep := compositeObj_scgMomentumStep_le_of_Icc hf hφ hlsc hconv hγ hη₁ hη_lo
    (NNReal.coe_le_coe.2 hη_hi) hw d
  have hanti := pow_le_pow_left₀ (norm_nonneg _)
    (norm_gradMapping_anti hφ hlsc hconv (NNReal.coe_pos.1 (hη₁.trans_le hη_lo)) hη_hi g_f w) 2
  linarith [mul_le_mul_of_nonneg_left hanti
    (by nlinarith [hγ.1, sq_nonneg η₁] : 0 ≤ γ * η₁ ^ 2 / 2)]
/-- Sharpened fixed upper-threshold gradient-mapping variant of
`compositeObj_scgMomentumStep_le_of_Icc_sharp` for `(η₂ : ℝ) ≤ 1`: replaces
`‖gradMapping g_f φ η w‖ ^ 2` by `‖gradMapping g_f φ η₂ w‖ ^ 2` with coefficient `γ * η₁ ^ 2`. -/
theorem compositeObj_scgMomentumStep_le_of_Icc_gradMapping_upper_sharp {L : ℝ} {f : H → ℝ}
    {g_f : H → H} {φ : H → EReal} {η η₂ : ℝ≥0} {γ η₁ : ℝ} {w : H}
    (hf : TauCeti.HasLipschitzGrad L f g_f) (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁) (hη_lo : η₁ ≤ (η : ℝ)) (hη_hi : η ≤ η₂)
    (hη₂ : (η₂ : ℝ) ≤ 1) (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj f φ (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj f φ w -
        (γ * η₁ ^ 2) * ‖TauCeti.gradMapping g_f φ η₂ w‖ ^ 2 +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) * ‖g_f w + d‖ ^ 2 -
        (γ / 2) * (2 / (η₂ : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 := by
  have hstep := compositeObj_scgMomentumStep_le_of_Icc_sharp hf hφ hlsc hconv hγ hη₁ hη_lo
    (NNReal.coe_le_coe.2 hη_hi) hη₂ hw d
  have hanti := pow_le_pow_left₀ (norm_nonneg _)
    (norm_gradMapping_anti hφ hlsc hconv (NNReal.coe_pos.1 (hη₁.trans_le hη_lo)) hη_hi g_f w) 2
  linarith [mul_le_mul_of_nonneg_left hanti
    (by nlinarith [hγ.1, sq_nonneg η₁] : 0 ≤ γ * η₁ ^ 2)]

/-! ### Pathwise inner-loop telescoping descent bounds -/

omit [CompleteSpace H] in
private lemma compositeObj_inner_loop_switching_of_step {L : ℝ} {f : H → ℝ} {g_f : H → H}
    {φ : H → EReal} {m t : ℕ} {conjSteps : Finset ℕ} {γ η₂ βHat cG : ℝ} {w y d v : ℕ → H}
    {β : ℕ → ℝ} {G : ℕ → ℝ} {h : H} (hγ0 : 0 ≤ γ) (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hd0 : d 0 = -h) (hd_conj : ∀ k ∈ conjSteps, d k = -v k + β k • d (k - t))
    (hβ : ∀ k ∈ conjSteps, |β k| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, d k = -v k)
    (hstep : ∀ k ∈ Finset.range (m + 1),
      TauCeti.compositeObj f φ (w (k + 1)) - TauCeti.compositeObj f φ (w k) ≤
        -cG * G k + (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f (w k) + d k‖ ^ 2 -
          (γ / 2) * (2 / η₂ - L * γ - 3) * ‖y k - w k‖ ^ 2) :
    TauCeti.compositeObj f φ (w (m + 1)) ≤
      TauCeti.compositeObj f φ (w 0) +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ‖g_f (w k) - v k‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ‖d (k - t)‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k) - v k‖ ^ 2 -
        cG * ∑ k ∈ Finset.range (m + 1), G k -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k - w k‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f (w 0) - h‖ ^ 2 := by
  have htel : TauCeti.compositeObj f φ (w (m + 1)) - TauCeti.compositeObj f φ (w 0) ≤
      -cG * ∑ k ∈ Finset.range (m + 1), G k +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.range (m + 1), ‖g_f (w k) + d k‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k - w k‖ ^ 2 := by
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub (fun k ↦ TauCeti.compositeObj f φ (w k)) (m + 1)] at hsum
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  have hpart := sum_range_succ_partition hS (fun k ↦ ‖g_f (w k) + d k‖ ^ 2)
  have h0 : ‖g_f (w 0) + d 0‖ ^ 2 = ‖g_f (w 0) - h‖ ^ 2 := by rw [hd0, sub_eq_add_neg]
  have hconj : ∑ k ∈ conjSteps, ‖g_f (w k) + d k‖ ^ 2 ≤
      2 * (∑ k ∈ conjSteps, ‖g_f (w k) - v k‖ ^ 2) +
        2 * βHat ^ 2 * ∑ k ∈ conjSteps, ‖d (k - t)‖ ^ 2 := by
    have hle : ∑ k ∈ conjSteps, ‖g_f (w k) + d k‖ ^ 2 ≤
        ∑ k ∈ conjSteps, (2 * ‖g_f (w k) - v k‖ ^ 2 + 2 * βHat ^ 2 * ‖d (k - t)‖ ^ 2) :=
      Finset.sum_le_sum fun k hk ↦ by rw [hd_conj k hk]; exact norm_add_conj_sq_le (hβ k hk)
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  have hnonconj : ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k) + d k‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k) - v k‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hd_nonconj k hk, sub_eq_add_neg]
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : ∑ k ∈ Finset.range (m + 1), ‖g_f (w k) + d k‖ ^ 2 ≤
      ‖g_f (w 0) - h‖ ^ 2 + 2 * (∑ k ∈ conjSteps, ‖g_f (w k) - v k‖ ^ 2) +
        2 * βHat ^ 2 * (∑ k ∈ conjSteps, ‖d (k - t)‖ ^ 2) +
        ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k) - v k‖ ^ 2)
    (by nlinarith [sq_nonneg η₂] : 0 ≤ (γ / 2) * (1 + 2 * η₂ ^ 2))
  linarith

section PathwiseInnerLoop
variable {L : ℝ} {f : H → ℝ} {g_f : H → H} {φ : H → EReal} {m : ℕ} {γ η₁ η₂ βHat : ℝ}
  {w y d v : ℕ → H} {η : ℕ → ℝ≥0} {β : ℕ → ℝ}
  (hf : TauCeti.HasLipschitzGrad L f g_f) (hφ : TauCeti.IsProper φ)
  (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
  (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁) (hw0 : φ (w 0) ≠ ⊤)
  (hη_lo : ∀ k ∈ Finset.range (m + 1), η₁ ≤ (η k : ℝ))
  (hη_hi : ∀ k ∈ Finset.range (m + 1), (η k : ℝ) ≤ η₂)
  (hy : ∀ k ∈ Finset.range (m + 1), y k = scgProxStep φ (η k) (w k) (d k))
  (hw : ∀ k ∈ Finset.range (m + 1), w (k + 1) = scgMomentumStep γ (w k) (y k))

include hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hη_hi hy hw

/-- Pathwise telescoping inner-loop descent bound for the switching conjugate scheme: conjugate
directions `d k = -v k + β k • d (k - t)` are used on `k ∈ conjSteps ⊆ Icc 1 m` with
`|β k| ≤ βHat`, pure negative gradient estimators `d k = -v k` on `Icc 1 m \ conjSteps`, and
initial direction `d 0 = -h`. -/
theorem compositeObj_inner_loop_switching_le {t : ℕ} {conjSteps : Finset ℕ} {h : H}
    (hS : conjSteps ⊆ Finset.Icc 1 m) (hd0 : d 0 = -h)
    (hd_conj : ∀ k ∈ conjSteps, d k = -v k + β k • d (k - t))
    (hβ : ∀ k ∈ conjSteps, |β k| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, d k = -v k) :
    TauCeti.compositeObj f φ (w (m + 1)) ≤
      TauCeti.compositeObj f φ (w 0) +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ‖g_f (w k) - v k‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ‖d (k - t)‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k) - v k‖ ^ 2 -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ‖TauCeti.gradMapping g_f φ (η k) (w k)‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k - w k‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f (w 0) - h‖ ^ 2 := by
  refine compositeObj_inner_loop_switching_of_step hγ.1 hS hd0 hd_conj hβ hd_nonconj fun k hk ↦ ?_
  have hwk := apply_iterate_scgMomentumStep_ne_top hφ hlsc hconv hγ hw0
    (fun j hj ↦ NNReal.coe_pos.1 (hη₁.trans_le (hη_lo j hj))) hy hw
    (Nat.le_of_lt (Finset.mem_range.1 hk))
  have hle := compositeObj_scgMomentumStep_le_of_Icc hf hφ hlsc hconv hγ hη₁
    (hη_lo k hk) (hη_hi k hk) hwk (d k)
  rw [← hy k hk, ← hw k hk] at hle
  linarith [mul_nonneg (div_nonneg hγ.1 zero_le_two) (sq_nonneg ‖g_f (w k) + d k - (y k - w k)‖)]
/-- Sharpened pathwise telescoping inner-loop descent bound for the switching conjugate scheme when
`η₂ ≤ 1`, doubling the gradient-mapping descent coefficient to `γ * η₁ ^ 2`. -/
theorem compositeObj_inner_loop_switching_le_sharp {t : ℕ} {conjSteps : Finset ℕ} {h : H}
    (hη₂ : η₂ ≤ 1) (hS : conjSteps ⊆ Finset.Icc 1 m) (hd0 : d 0 = -h)
    (hd_conj : ∀ k ∈ conjSteps, d k = -v k + β k • d (k - t))
    (hβ : ∀ k ∈ conjSteps, |β k| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, d k = -v k) :
    TauCeti.compositeObj f φ (w (m + 1)) ≤
      TauCeti.compositeObj f φ (w 0) +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ‖g_f (w k) - v k‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ‖d (k - t)‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k) - v k‖ ^ 2 -
        (γ * η₁ ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ‖TauCeti.gradMapping g_f φ (η k) (w k)‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k - w k‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f (w 0) - h‖ ^ 2 := by
  refine compositeObj_inner_loop_switching_of_step hγ.1 hS hd0 hd_conj hβ hd_nonconj fun k hk ↦ ?_
  have hwk := apply_iterate_scgMomentumStep_ne_top hφ hlsc hconv hγ hw0
    (fun j hj ↦ NNReal.coe_pos.1 (hη₁.trans_le (hη_lo j hj))) hy hw
    (Nat.le_of_lt (Finset.mem_range.1 hk))
  have hle := compositeObj_scgMomentumStep_le_of_Icc_sharp hf hφ hlsc hconv hγ hη₁
    (hη_lo k hk) (hη_hi k hk) hη₂ hwk (d k)
  rw [← hy k hk, ← hw k hk] at hle; linarith
/-- Pathwise telescoping inner-loop descent bound for the general-epoch conjugate scheme with
initial direction `d 0 = -h` and unit-lag conjugate updates `d k = -v k + β k • d (k - 1)` for
`1 ≤ k ≤ m`. -/
theorem compositeObj_inner_loop_le_alg1 {h : H} (hd0 : d 0 = -h)
    (hd : ∀ k ∈ Finset.Icc 1 m, d k = -v k + β k • d (k - 1))
    (hβ : ∀ k ∈ Finset.Icc 1 m, |β k| ≤ βHat) :
    TauCeti.compositeObj f φ (w (m + 1)) ≤
      TauCeti.compositeObj f φ (w 0) -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ‖TauCeti.gradMapping g_f φ (η k) (w k)‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ‖d (k - 1)‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.range (m + 1), ‖g_f (w k) - v k‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k - w k‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f (w 0) - h‖ ^ 2 := by
  have hsw := compositeObj_inner_loop_switching_le (t := 1) (conjSteps := Finset.Icc 1 m)
    hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hη_hi hy hw Finset.Subset.rfl hd0 hd hβ
    (fun k hk ↦ by simp at hk)
  simp only [Finset.sdiff_self, Finset.sum_empty, mul_zero, add_zero] at hsw
  rw [sum_range_succ_eq_add_sum_Icc m (fun k ↦ ‖g_f (w k) - v k‖ ^ 2)]
  have hv0 : 0 ≤ γ * (1 + 2 * η₂ ^ 2) * ‖g_f (w 0) - v 0‖ ^ 2 :=
    mul_nonneg (by nlinarith [hγ.1, sq_nonneg η₂]) (sq_nonneg _)
  linarith
/-- Pathwise telescoping inner-loop descent bound for the exact-initialization / deterministic
restart scheme (`d 0 = -g_f (w 0)`). -/
theorem compositeObj_inner_loop_le (hd0 : d 0 = -g_f (w 0))
    (hd : ∀ k ∈ Finset.Icc 1 m, d k = -v k + β k • d (k - 1))
    (hβ : ∀ k ∈ Finset.Icc 1 m, |β k| ≤ βHat) :
    TauCeti.compositeObj f φ (w (m + 1)) ≤
      TauCeti.compositeObj f φ (w 0) -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ‖TauCeti.gradMapping g_f φ (η k) (w k)‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ‖d (k - 1)‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.range (m + 1), ‖g_f (w k) - v k‖ ^ 2 -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k - w k‖ ^ 2 := by
  simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] using
    compositeObj_inner_loop_le_alg1 (h := g_f (w 0)) hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hη_hi
      hy hw hd0 hd hβ
end PathwiseInnerLoop
end SingleStepHilbert

/-! ### Integrated inner-loop telescoping descent bounds on measure spaces -/

private lemma integral_switching_of_grad_bound_aux {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] {L : ℝ} {f : H → ℝ} {g_f : H → H}
    {φ : H → EReal} {m t : ℕ} {conjSteps : Finset ℕ} {γ η₂ βHat σ cG : ℝ}
    {w y d v : ℕ → Ω → H} {G_ref G : ℕ → Ω → ℝ} {h : Ω → H}
    (hγ0 : 0 ≤ γ) (hcG : 0 ≤ cG) (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj f φ (w 0 ω)) μ)
    (hIntPm : Integrable (fun ω ↦ TauCeti.compositeObj f φ (w (m + 1) ω)) μ)
    (hIntY : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖y k ω - w k ω‖ ^ 2) μ)
    (hG_le : ∀ k ∈ Finset.range (m + 1), ∀ ω, G k ω ≤ G_ref k ω)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable (G k) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ)
    (hsw : ∀ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ≤
      TauCeti.compositeObj f φ (w 0 ω) +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ‖g_f (w k ω) - v k ω‖ ^ 2 +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ‖d (k - t) ω‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k ω) - v k ω‖ ^ 2 -
        cG * ∑ k ∈ Finset.range (m + 1), G_ref k ω -
        (γ / 2) * (2 / η₂ - L * γ - 3) * ∑ k ∈ Finset.range (m + 1), ‖y k ω - w k ω‖ ^ 2 +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ‖g_f (w 0 ω) - h ω‖ ^ 2) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        cG * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 := by
  let cV : ℝ := γ * (1 + 2 * η₂ ^ 2); let cD : ℝ := γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2
  let cN : ℝ := (γ / 2) * (1 + 2 * η₂ ^ 2); let cY : ℝ := (γ / 2) * (2 / η₂ - L * γ - 3)
  let F_conj : Ω → ℝ := fun ω ↦ ∑ k ∈ conjSteps, ‖g_f (w k ω) - v k ω‖ ^ 2
  let F_D : Ω → ℝ := fun ω ↦ ∑ k ∈ conjSteps, ‖d (k - t) ω‖ ^ 2
  let F_nonconj : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 m \ conjSteps, ‖g_f (w k ω) - v k ω‖ ^ 2
  let F_G : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (m + 1), G k ω
  let F_Y : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (m + 1), ‖y k ω - w k ω‖ ^ 2
  have hIc : Integrable (fun ω ↦ cV * F_conj ω) μ :=
    (integrable_finsetSum conjSteps fun k hk ↦ hIntV k (hS hk)).const_mul cV
  have hId : Integrable (fun ω ↦ cD * F_D ω) μ := (integrable_finsetSum conjSteps hIntD).const_mul _
  have hIn : Integrable (fun ω ↦ cN * F_nonconj ω) μ :=
    (integrable_finsetSum _ fun k hk ↦ hIntV k (Finset.sdiff_subset hk)).const_mul cN
  have hIg : Integrable (fun ω ↦ cG * F_G ω) μ := (integrable_finsetSum _ hIntG).const_mul cG
  have hIy : Integrable (fun ω ↦ cY * F_Y ω) μ := (integrable_finsetSum _ hIntY).const_mul cY
  have h1 : Integrable (fun ω ↦ TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω) μ :=
    hIntP0.add hIc
  have h2 : Integrable (fun ω ↦
      TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω + cD * F_D ω) μ := h1.add hId
  have h3 : Integrable (fun ω ↦
      TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω + cD * F_D ω + cN * F_nonconj ω) μ :=
    h2.add hIn
  have h4 : Integrable (fun ω ↦
      TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω + cD * F_D ω + cN * F_nonconj ω -
        cG * F_G ω) μ := h3.sub hIg
  have h5 : Integrable (fun ω ↦
      TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω + cD * F_D ω + cN * F_nonconj ω -
        cG * F_G ω - cY * F_Y ω) μ := h4.sub hIy
  have hIntRHS : Integrable (fun ω ↦
      TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω + cD * F_D ω + cN * F_nonconj ω -
        cG * F_G ω - cY * F_Y ω + cN * ‖g_f (w 0 ω) - h ω‖ ^ 2) μ := h5.add (hIntH.const_mul cN)
  have hpath : ∀ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ≤
      TauCeti.compositeObj f φ (w 0 ω) + cV * F_conj ω + cD * F_D ω + cN * F_nonconj ω -
        cG * F_G ω - cY * F_Y ω + cN * ‖g_f (w 0 ω) - h ω‖ ^ 2 := fun ω ↦ by
    have hswω := hsw ω
    have hGmul := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k hk ↦ hG_le k hk ω :
        F_G ω ≤ ∑ k ∈ Finset.range (m + 1), G_ref k ω) hcG
    dsimp only [cV, cD, cN, cY, F_conj, F_D, F_nonconj, F_G, F_Y] at hGmul ⊢; linarith
  have hmono := integral_mono hIntPm hIntRHS hpath
  rw [integral_add h5 (hIntH.const_mul cN), integral_sub h4 hIy, integral_sub h3 hIg,
    integral_add h2 hIn, integral_add h1 hId, integral_add hIntP0 hIc,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_finsetSum conjSteps fun k hk ↦ hIntV k (hS hk), integral_finsetSum conjSteps hIntD,
    integral_finsetSum (Finset.Icc 1 m \ conjSteps) fun k hk ↦ hIntV k (Finset.sdiff_subset hk),
    integral_finsetSum _ hIntG, integral_finsetSum _ hIntY] at hmono
  have hσ_mul := mul_le_mul_of_nonneg_left hσ
    (by dsimp only [cN]; nlinarith [sq_nonneg η₂] : 0 ≤ cN)
  dsimp only [cV, cD, cN, cY] at hmono hσ_mul; linarith

section IntegratedInnerLoop

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {L : ℝ} {f : H → ℝ} {g_f : H → H} {φ : H → EReal} {m : ℕ} {γ η₁ βHat : ℝ}
  {w y d v : ℕ → Ω → H} {η : ℕ → Ω → ℝ≥0} {β : ℕ → Ω → ℝ}
  (hf : TauCeti.HasLipschitzGrad L f g_f) (hφ : TauCeti.IsProper φ)
  (hlsc : LowerSemicontinuous φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
  (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁) (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
  (hη_lo : ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η k ω : ℝ))
  (hy : ∀ k ∈ Finset.range (m + 1), ∀ ω, y k ω = scgProxStep φ (η k ω) (w k ω) (d k ω))
  (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
  (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj f φ (w 0 ω)) μ)
  (hIntPm : Integrable (fun ω ↦ TauCeti.compositeObj f φ (w (m + 1) ω)) μ)
  (hIntY : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖y k ω - w k ω‖ ^ 2) μ)

include hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY

private lemma integral_switching_of_grad_bound {t : ℕ} {conjSteps : Finset ℕ} {η₂ σ : ℝ}
    {h : Ω → H} {G : ℕ → Ω → ℝ} (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hG_le : ∀ k ∈ Finset.range (m + 1), ∀ ω,
      G k ω ≤ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable (G k) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_switching_of_grad_bound_aux hγ.1 (by nlinarith [hγ.1, sq_nonneg η₁]) hS hIntP0 hIntPm
    hIntY hG_le hσ hIntG hIntV hIntD hIntH fun ω ↦ compositeObj_inner_loop_switching_le hf hφ hlsc
      hconv hγ hη₁ (hw0 ω) (fun k hk ↦ hη_lo k hk ω) (fun k hk ↦ hη_hi k hk ω)
      (fun k hk ↦ hy k hk ω) (fun k hk ↦ hw k hk ω) hS (hd0 ω) (fun k hk ↦ hd_conj k hk ω)
      (fun k hk ↦ hβ k hk ω) (fun k hk ↦ hd_nonconj k hk ω)

private lemma integral_switching_of_grad_bound_sharp {t : ℕ} {conjSteps : Finset ℕ} {η₂ σ : ℝ}
    {h : Ω → H} {G : ℕ → Ω → ℝ} (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hη₂ : η₂ ≤ 1)
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hG_le : ∀ k ∈ Finset.range (m + 1), ∀ ω,
      G k ω ≤ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable (G k) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_switching_of_grad_bound_aux hγ.1 (by nlinarith [hγ.1, sq_nonneg η₁]) hS hIntP0 hIntPm
    hIntY hG_le hσ hIntG hIntV hIntD hIntH fun ω ↦ compositeObj_inner_loop_switching_le_sharp hf
      hφ hlsc hconv hγ hη₁ (hw0 ω) (fun k hk ↦ hη_lo k hk ω) (fun k hk ↦ hη_hi k hk ω)
      (fun k hk ↦ hy k hk ω) (fun k hk ↦ hw k hk ω) hη₂ hS (hd0 ω) (fun k hk ↦ hd_conj k hk ω)
      (fun k hk ↦ hβ k hk ω) (fun k hk ↦ hd_nonconj k hk ω)

private lemma integral_alg1_of_grad_bound {η₂ σ : ℝ} {h : Ω → H} {G : ℕ → Ω → ℝ}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hG_le : ∀ k ∈ Finset.range (m + 1), ∀ ω,
      G k ω ≤ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable (G k) μ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 := by
  have hsw := integral_switching_of_grad_bound (t := 1) (conjSteps := Finset.Icc 1 m)
    hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY Finset.Subset.rfl hη_hi hd0 hd hβ
    (fun k hk ↦ by simp at hk) hG_le hσ hIntG
    (fun k hk ↦ hIntV k (mem_range_succ_of_mem_Icc hk)) hIntD hIntH
  simp only [Finset.sdiff_self, Finset.sum_empty, mul_zero, add_zero] at hsw
  rw [sum_range_succ_eq_add_sum_Icc m (fun k ↦ ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ)]
  have hv0 : 0 ≤ ∫ ω, ‖g_f (w 0 ω) - v 0 ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hcV : 0 ≤ γ * (1 + 2 * η₂ ^ 2) := by nlinarith [hγ.1, sq_nonneg η₂]
  nlinarith

/-- Integrated inner-loop telescoping descent bound for the switching stochastic conjugate
scheme over any measure space `(Ω, μ)`: conjugate updates `d k = -v k + β k • d (k - t)` with
`|β k| ≤ βHat` are used on `k ∈ conjSteps ⊆ Icc 1 m`, pure estimators `d k = -v k` on
`Icc 1 m \ conjSteps`, and initial direction `d 0 = -h` with `∫ ‖g_f(w 0) - h‖ ^ 2 ≤ σ ^ 2`. -/
theorem integral_compositeObj_inner_loop_switching_le {t : ℕ} {conjSteps : Finset ℕ} {η₂ σ : ℝ}
    {h : Ω → H} (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_switching_of_grad_bound hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY
    hS hη_hi hd0 hd_conj hβ hd_nonconj (fun _ _ _ ↦ le_rfl) hσ hIntG hIntV hIntD hIntH
/-- Sharpened integrated inner-loop telescoping descent bound for the switching stochastic
conjugate scheme when `η₂ ≤ 1`, doubling the gradient-mapping descent coefficient to
`γ * η₁ ^ 2`. -/
theorem integral_compositeObj_inner_loop_switching_le_sharp {t : ℕ} {conjSteps : Finset ℕ}
    {η₂ σ : ℝ} {h : Ω → H} (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hη₂ : η₂ ≤ 1)
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_switching_of_grad_bound_sharp hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm
    hIntY hS hη_hi hη₂ hd0 hd_conj hβ hd_nonconj (fun _ _ _ ↦ le_rfl) hσ hIntG hIntV hIntD hIntH
/-- Integrated inner-loop telescoping descent bound for a general epoch with historical initial
direction `d 0 = -h` satisfying `∫ ‖g_f (w 0) - h‖ ^ 2 ≤ σ ^ 2` and unit-lag conjugate steps
`d k = -v k + β k • d (k - 1)` with `|β k| ≤ βHat`. -/
theorem integral_compositeObj_inner_loop_le_alg1 {η₂ σ : ℝ} {h : Ω → H}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2) μ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_alg1_of_grad_bound hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY
    hη_hi hd0 hd hβ (fun _ _ _ ↦ le_rfl) hσ hIntG hIntD hIntV hIntH
/-- Integrated inner-loop telescoping descent bound for exact gradient initialization
`d 0 = -g_f (w 0)` and unit-lag conjugate steps `d k = -v k + β k • d (k - 1)` with
`|β k| ≤ βHat`, valid for all `m : ℕ` and arbitrary step sizes `η k ω ∈ [η₁, η₂]`. -/
theorem integral_compositeObj_inner_loop_le {η₂ : ℝ}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂) (hd0 : ∀ ω, d 0 ω = -g_f (w 0 ω))
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2) μ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ (η k ω) (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ := by
  simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
    integral_compositeObj_inner_loop_le_alg1 (h := fun ω ↦ g_f (w 0 ω)) (σ := 0) hf hφ hlsc hconv
      hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY hη_hi hd0 hd hβ (by simp) hIntG hIntD hIntV
      (by simp)
/-- Fixed upper-threshold gradient-mapping version of
`integral_compositeObj_inner_loop_switching_le`: replacing `gradMapping g_f φ (η k ω) (w k ω)` by
the deterministic threshold step `gradMapping g_f φ η₂ (w k ω)` via `norm_gradMapping_anti`. -/
theorem integral_compositeObj_inner_loop_switching_le_gradMapping_upper {t : ℕ}
    {conjSteps : Finset ℕ} {η₂ : ℝ≥0} {σ : ℝ} {h : Ω → H} (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2 ∂μ -
        (γ / 2) * (2 / (η₂ : ℝ) - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) * σ ^ 2 :=
  integral_switching_of_grad_bound hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY
    hS (fun k hk ω ↦ NNReal.coe_le_coe.2 (hη_hi k hk ω)) hd0 hd_conj hβ hd_nonconj
    (fun k hk ω ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradMapping_anti hφ hlsc hconv (NNReal.coe_pos.1 (hη₁.trans_le (hη_lo k hk ω)))
        (hη_hi k hk ω) g_f (w k ω)) 2)
    hσ hIntG hIntV hIntD hIntH
/-- Sharpened fixed upper-threshold gradient-mapping version of
`integral_compositeObj_inner_loop_switching_le_sharp` for `(η₂ : ℝ) ≤ 1`, doubling the
gradient-mapping descent coefficient to `γ * η₁ ^ 2`. -/
theorem integral_compositeObj_inner_loop_switching_le_gradMapping_upper_sharp {t : ℕ}
    {conjSteps : Finset ℕ} {η₂ : ℝ≥0} {σ : ℝ} {h : Ω → H} (hS : conjSteps ⊆ Finset.Icc 1 m)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂) (hη₂ : (η₂ : ℝ) ≤ 1)
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) * ∑ k ∈ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc 1 m \ conjSteps, ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2 ∂μ -
        (γ / 2) * (2 / (η₂ : ℝ) - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) * σ ^ 2 :=
  integral_switching_of_grad_bound_sharp hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm
    hIntY hS (fun k hk ω ↦ NNReal.coe_le_coe.2 (hη_hi k hk ω)) hη₂ hd0 hd_conj hβ hd_nonconj
    (fun k hk ω ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradMapping_anti hφ hlsc hconv (NNReal.coe_pos.1 (hη₁.trans_le (hη_lo k hk ω)))
        (hη_hi k hk ω) g_f (w k ω)) 2)
    hσ hIntG hIntV hIntD hIntH
/-- Fixed upper-threshold gradient-mapping version of
`integral_compositeObj_inner_loop_le_alg1`. -/
theorem integral_compositeObj_inner_loop_le_alg1_gradMapping_upper {η₂ : ℝ≥0} {σ : ℝ} {h : Ω → H}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hσ : ∫ ω, ‖g_f (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2) μ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖g_f (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / (η₂ : ℝ) - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * (η₂ : ℝ) ^ 2) * σ ^ 2 :=
  integral_alg1_of_grad_bound hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY
    (fun k hk ω ↦ NNReal.coe_le_coe.2 (hη_hi k hk ω)) hd0 hd hβ
    (fun k hk ω ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradMapping_anti hφ hlsc hconv (NNReal.coe_pos.1 (hη₁.trans_le (hη_lo k hk ω)))
        (hη_hi k hk ω) g_f (w k ω)) 2)
    hσ hIntG hIntD hIntV hIntH
/-- Fixed upper-threshold gradient-mapping version of `integral_compositeObj_inner_loop_le`. -/
theorem integral_compositeObj_inner_loop_le_gradMapping_upper {η₂ : ℝ≥0}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂) (hd0 : ∀ ω, d 0 ω = -g_f (w 0 ω))
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hIntG : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2) μ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖g_f (w k ω) - v k ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj f φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj f φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖TauCeti.gradMapping g_f φ η₂ (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * (η₂ : ℝ) ^ 2) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖g_f (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / (η₂ : ℝ) - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ := by
  simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
    integral_compositeObj_inner_loop_le_alg1_gradMapping_upper (h := fun ω ↦ g_f (w 0 ω)) (σ := 0)
      hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY hη_hi hd0 hd hβ (by simp)
      hIntG hIntD hIntV (by simp)

end IntegratedInnerLoop

/-! ### Finite-sum specializations under `HasAvgSmoothGrad` -/

section FiniteSumSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `L`-average smoothness implies `L`-Lipschitz smoothness of `TauCeti.finiteSumObj f_i` with
gradient `TauCeti.finiteSumGrad g_i` for every `n : ℕ` (including `n = 0`). -/
theorem hasLipschitzGrad_finiteSumObj_of_avgSmooth {n : ℕ} {L : ℝ} {f_i : Fin n → H → ℝ}
    {g_i : Fin n → H → H} (h : HasAvgSmoothGrad L f_i g_i) :
    TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f_i) (TauCeti.finiteSumGrad g_i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine TauCeti.hasLipschitzGrad_iff.2 ⟨h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hobj : TauCeti.finiteSumObj f_i = fun _ ↦ (0 : ℝ) := by
        ext u; simp [TauCeti.finiteSumObj_def]
      have hgrad : TauCeti.finiteSumGrad g_i x = 0 := by simp [TauCeti.finiteSumGrad_def]
      rw [hobj, hgrad, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
    · have hgrad : ∀ u, TauCeti.finiteSumGrad g_i u = 0 := fun u ↦ by
        simp [TauCeti.finiteSumGrad_def]
      rw [hgrad x, hgrad y, sub_self, norm_zero]; exact mul_nonneg h.nonneg (norm_nonneg _)
  · exact h.hasLipschitzGrad_finiteSumObj hn

variable [CompleteSpace H]

/-- Single-step composite descent inequality specialized to the finite-sum objective
`TauCeti.finiteSumObj f_i` under `L`-average smoothness. -/
theorem compositeObj_finiteSumObj_scgMomentumStep_le {n : ℕ} {L : ℝ} {f_i : Fin n → H → ℝ}
    {g_i : Fin n → H → H} {φ : H → EReal} {η : ℝ≥0} {γ : ℝ} {w : H}
    (hf : HasAvgSmoothGrad L f_i g_i) (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hη : 0 < η) (hγ : γ ∈ Set.Icc 0 1)
    (hw : φ w ≠ ⊤) (d : H) :
    TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ
        (scgMomentumStep γ w (scgProxStep φ η w d)) ≤
      TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ w -
        (γ * (η : ℝ) ^ 2 / 2) *
          ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g_i) φ η w‖ ^ 2 +
        (γ / 2) * (1 + 2 * (η : ℝ) ^ 2) * ‖TauCeti.finiteSumGrad g_i w + d‖ ^ 2 -
        (γ / 2) * (2 / (η : ℝ) - L * γ - 3) * ‖scgProxStep φ η w d - w‖ ^ 2 -
        (γ / 2) * ‖TauCeti.finiteSumGrad g_i w + d - (scgProxStep φ η w d - w)‖ ^ 2 :=
  compositeObj_scgMomentumStep_le (hasLipschitzGrad_finiteSumObj_of_avgSmooth hf)
    hφ hlsc hconv hη hγ hw d

section FiniteSumIntegrated

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ} {L : ℝ} {f_i : Fin n → H → ℝ}
  {g_i : Fin n → H → H} {φ : H → EReal} {γ η₁ η₂ βHat : ℝ} {w y d v : ℕ → Ω → H}
  {η : ℕ → Ω → ℝ≥0} {β : ℕ → Ω → ℝ}
  (hf : HasAvgSmoothGrad L f_i g_i) (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
  (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hγ : γ ∈ Set.Icc 0 1) (hη₁ : 0 < η₁)
  (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
  (hη_lo : ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η k ω : ℝ))
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
  (hy : ∀ k ∈ Finset.range (m + 1), ∀ ω, y k ω = scgProxStep φ (η k ω) (w k ω) (d k ω))
  (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
  (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w 0 ω)) μ)
  (hIntPm : Integrable
    (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w (m + 1) ω)) μ)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g_i) φ (η k ω) (w k ω)‖ ^ 2) μ)
  (hIntY : ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖y k ω - w k ω‖ ^ 2) μ)

include hf hφ hlsc hconv hγ hη₁ hw0 hη_lo hη_hi hy hw hIntP0 hIntPm hIntG hIntY

/-- Integrated inner-loop telescoping descent bound specialized to `TauCeti.finiteSumObj f_i`
under `L`-average smoothness for exact gradient initialization `d 0 = -finiteSumGrad g_i (w 0)`. -/
theorem integral_compositeObj_finiteSumObj_inner_loop_le
    (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g_i (w 0 ω))
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g_i) φ (η k ω) (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ :=
  integral_compositeObj_inner_loop_le (hasLipschitzGrad_finiteSumObj_of_avgSmooth hf)
    hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY hη_hi hd0 hd hβ hIntG hIntD hIntV
/-- Integrated inner-loop telescoping descent bound specialized to `TauCeti.finiteSumObj f_i`
under `L`-average smoothness for a general epoch with `d 0 = -h`. -/
theorem integral_compositeObj_finiteSumObj_inner_loop_le_alg1 {σ : ℝ} {h : Ω → H}
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g_i (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hIntV : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g_i) φ (η k ω) (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_compositeObj_inner_loop_le_alg1 (hasLipschitzGrad_finiteSumObj_of_avgSmooth hf)
    hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY hη_hi hd0 hd hβ hσ hIntG hIntD hIntV
    hIntH
/-- Integrated switching inner-loop telescoping descent bound specialized to
`TauCeti.finiteSumObj f_i` under `L`-average smoothness. -/
theorem integral_compositeObj_finiteSumObj_inner_loop_switching_le {t : ℕ} {conjSteps : Finset ℕ}
    {σ : ℝ} {h : Ω → H} (hS : conjSteps ⊆ Finset.Icc 1 m) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g_i (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntV : ∀ k ∈ Finset.Icc 1 m,
      Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps,
          ∫ ω, ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.Icc 1 m \ conjSteps,
          ∫ ω, ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g_i) φ (η k ω) (w k ω)‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_compositeObj_inner_loop_switching_le (hasLipschitzGrad_finiteSumObj_of_avgSmooth hf)
    hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY hS hη_hi hd0 hd_conj hβ hd_nonconj
    hσ hIntG hIntV hIntD hIntH
/-- Sharpened integrated switching inner-loop telescoping descent bound specialized to
`TauCeti.finiteSumObj f_i` under `L`-average smoothness for `η₂ ≤ 1`, doubling the gradient-mapping
descent coefficient to `γ * η₁ ^ 2`. -/
theorem integral_compositeObj_finiteSumObj_inner_loop_switching_le_sharp {t : ℕ}
    {conjSteps : Finset ℕ} {σ : ℝ} {h : Ω → H} (hη₂ : η₂ ≤ 1)
    (hS : conjSteps ⊆ Finset.Icc 1 m) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ conjSteps, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ : ∀ k ∈ conjSteps, ∀ ω, |β k ω| ≤ βHat)
    (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ conjSteps, ∀ ω, d k ω = -v k ω)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g_i (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntV : ∀ k ∈ Finset.Icc 1 m,
      Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2) μ)
    (hIntD : ∀ k ∈ conjSteps, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g_i (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f_i) φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ conjSteps,
          ∫ ω, ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ conjSteps, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.Icc 1 m \ conjSteps,
          ∫ ω, ‖TauCeti.finiteSumGrad g_i (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g_i) φ (η k ω) (w k ω)‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 :=
  integral_compositeObj_inner_loop_switching_le_sharp
    (hasLipschitzGrad_finiteSumObj_of_avgSmooth hf) hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0
    hIntPm hIntY hS hη_hi hη₂ hd0 hd_conj hβ hd_nonconj hσ hIntG hIntV hIntD hIntH
end FiniteSumIntegrated

end FiniteSumSpecializations

end Papers.arxiv_2310_13251

end

end
