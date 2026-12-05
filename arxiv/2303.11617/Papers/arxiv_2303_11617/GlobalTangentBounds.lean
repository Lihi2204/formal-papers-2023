module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.CPWLApproxSpace
public import Papers.arxiv_2303_11617.TangentBounds

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Global Tangent Bounds Infrastructure (`arXiv:2303.11617`, Lemma 2 `\label{lem:bound}`)

Shared `L^p`, `EReal`, symmetry, and curvature-exponent infrastructure for global Lemma 2,
together with the predicate `HasTangentBounds` over compatible partitions
`CompatiblePartition ρ` and reductions from `lem_bound_of_left_power` and
`lem_bound_of_pinched`.

## Main declarations

- `tangentValExp`, `tangentDerivExp`: curvature exponents `p / (2p + 1)` and `p / (p + 1)`
  (and `1 / 2`, `1` at `p = ⊤`).
- `HasTangentBounds`: uniform value and derivative tangent bounds on all compatible subintervals.
- `eLpNorm_top_deriv_le_of_one_le`, `left_power_tangent_bounds`, `pinched_tangent_bounds`:
  wrappers connecting `TangentBounds.lean` to `HasTangentBounds`.
- Shared analytic/symmetry helpers: `lintegral_rpow_neg_Ioi`, `eLpNorm_rpow_neg_Ioi`,
  `eLpNorm_ge_of_const_Ioo`, `eLpNorm_top_ge_of_bound`, `eLpNorm_even_rpow_tail_le`,
  `twoTangentApprox_eq_max_of_pos`, `eLpNorm_comp_neg_affine`, `ereal_coe_of_le_lt`,
  `ereal_coe_of_le_lt_left`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 55–70.
- `src/9.proofs.tex`: lines 14–62.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Common `L^p`, `EReal`, Convexity, and Reflection Helpers -/

section Helpers

private lemma ofReal_mul_le {a A : ℝ} {N : ℝ≥0∞} (h : a ≤ A) :
    ENNReal.ofReal a * N ≤ ENNReal.ofReal A * N :=
  mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) bot_le

lemma ereal_coe_of_le_lt {a b : ℝ} {x y : EReal} (ha : (a : EReal) ≤ x) (hxy : x < y)
    (hb : y ≤ (b : EReal)) : ∃ x₀ y₀ : ℝ, x = x₀ ∧ y = y₀ ∧ a ≤ x₀ ∧ x₀ < y₀ ∧ y₀ ≤ b := by
  cases x using EReal.rec <;> cases y using EReal.rec
  all_goals first
    | exact absurd ha (not_le_of_gt (EReal.bot_lt_coe _))
    | exact absurd hxy (not_lt_of_ge le_top)
    | exact absurd hxy (not_lt_of_ge bot_le)
    | exact absurd hb (not_le_of_gt (EReal.coe_lt_top _))
    | exact ⟨_, _, rfl, rfl, EReal.coe_le_coe_iff.mp ha,
        EReal.coe_lt_coe_iff.mp hxy, EReal.coe_le_coe_iff.mp hb⟩

lemma ereal_coe_of_le_lt_left {a : ℝ} {x y : EReal} (ha : (a : EReal) ≤ x)
    (hxy : x < y) : ∃ x₀ : ℝ, x = x₀ ∧ a ≤ x₀ := by
  cases x using EReal.rec with
  | bot => exact absurd ha (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact absurd hxy (not_lt_of_ge le_top)
  | coe x₀ => exact ⟨x₀, rfl, EReal.coe_le_coe_iff.mp ha⟩

lemma lintegral_rpow_neg_Ioi {β p x : ℝ} (hp : 0 < p) (hβp : 1 < β * p) (hx : 0 < x) :
    (∫⁻ t in Set.Ioi x, ‖t ^ (-β)‖ₑ ^ p ∂volume) =
      ENNReal.ofReal (x ^ (1 - β * p) / (β * p - 1)) := by
  have hc : ∀ t ∈ Set.Ioi x, ‖t ^ (-β)‖ₑ ^ p = ENNReal.ofReal (t ^ (-(β * p))) := fun t ht ↦ by
    have ht0 := hx.trans ht
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg ht0.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht0.le _) hp.le, ← Real.rpow_mul ht0.le,
      neg_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hc, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (a := -(β * p)) (by linarith) hx)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ Real.rpow_nonneg (hx.trans ht).le _),
    integral_Ioi_rpow_of_lt (a := -(β * p)) (by linarith) hx]
  have hden : 1 - β * p ≠ 0 := by linarith
  congr 1; rw [show -(β * p) + 1 = 1 - β * p by ring]; field_simp [hden]; ring

lemma eLpNorm_rpow_neg_Ioi {β p x : ℝ} (hp : 0 < p) (hβp : 1 < β * p) (hx : 0 < x) :
    eLpNorm (fun t : ℝ ↦ t ^ (-β)) (ENNReal.ofReal p) (volume.restrict (Set.Ioi x)) =
      ENNReal.ofReal ((β * p - 1) ^ (-1 / p) * x ^ (1 / p - β)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-β)) (volume.restrict (Set.Ioi x)) :=
    (measurable_id.pow_const (-β)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le, lintegral_rpow_neg_Ioi hp hβp hx,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1; have h1 : 0 < β * p - 1 := by linarith
  rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hx.le _) (by positivity),
    ← Real.rpow_mul hx.le, Real.inv_rpow h1.le, ← Real.rpow_neg h1.le, mul_comm]
  congr 1 <;> [congr 1; congr 1] <;> field_simp [hp.ne']

lemma eLpNorm_ge_of_const_Ioo {f : ℝ → ℝ} (_ : AEStronglyMeasurable f volume)
    {a b m r : ℝ} (hab : a < b) (hm : 0 ≤ m) (hr : 0 < r)
    (hlow : ∀ t ∈ Set.Ioo a b, m ≤ |f t|) {s : Set ℝ} (hsub : Set.Ioo a b ⊆ s) :
    ENNReal.ofReal (m * (b - a) ^ r⁻¹) ≤ eLpNorm f (ENNReal.ofReal r) (volume.restrict s) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ‖m‖ ≤ ‖f t‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg hm] using hlow t ht
  have hval : eLpNorm (fun _ : ℝ ↦ m) (ENNReal.ofReal r) (volume.restrict (Set.Ioo a b)) =
      ENNReal.ofReal (m * (b - a) ^ r⁻¹) := by
    rw [eLpNorm_const' m (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal hr.le, one_div, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hm,
      ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab), ← ENNReal.ofReal_mul hm]
  exact hval ▸ (eLpNorm_mono_ae aestronglyMeasurable_const hae).trans
    (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl))

lemma eLpNorm_top_ge_of_bound {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {s U : Set ℝ} (hU : MeasurableSet U) (hUs : U ⊆ s) (hpos : 0 < volume U)
    {B : ℝ} (hbound : ∀ t ∈ U, B ≤ |f t|) :
    ENNReal.ofReal B ≤ eLpNorm f ⊤ (volume.restrict s) := by
  by_contra! hlt; rw [eLpNorm_exponent_top hf.restrict] at hlt
  have hbad : ∀ᵐ t ∂(volume.restrict U), False := by
    filter_upwards [ae_restrict_mem hU,
      ae_restrict_of_ae_restrict_of_subset hUs (ae_le_eLpNormEssSup (f := f))] with t htU hle
    exact ((ENNReal.ofReal_le_ofReal (hbound t htU)).trans_eq
      (Real.eNorm_eq_ofReal_abs (f t)).symm |>.trans hle).not_gt hlt
  have h0 : volume.restrict U Set.univ = 0 := by simpa using ae_iff.mp hbad
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h0; exact hpos.ne' h0

lemma eLpNorm_even_rpow_tail_le {R β D q : ℝ} (hR : 0 < R) (hD : 0 ≤ D) (hq : 0 < q)
    (hβq : 1 < β * q) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hm1 : ∀ t ∈ Set.Icc (-R) R, |f t| ≤ D / R ^ β)
    (hm2 : ∀ t, R < |t| → |f t| ≤ D * |t| ^ (-β)) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (((D / R ^ β) ^ q * (2 * R) +
        2 * (D ^ q * (R ^ (1 - β * q) / (β * q - 1)))) ^ (1 / q)) := by
  have hD_q : 0 ≤ D ^ q := Real.rpow_nonneg hD q; have hden : 0 < β * q - 1 := by linarith
  have hIcc : (∫⁻ t in Set.Icc (-R) R, ‖f t‖ₑ ^ q) ≤
      ENNReal.ofReal ((D / R ^ β) ^ q * (2 * R)) :=
    (setLIntegral_mono' measurableSet_Icc (g := fun _ ↦ ENNReal.ofReal ((D / R ^ β) ^ q))
      fun t ht ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hm1 t ht) hq.le)).trans
      (by rw [setLIntegral_const, Real.volume_Icc, show R - -R = 2 * R by ring,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hD (Real.rpow_nonneg hR.le _)) _)])
  have hIoi_b : ∀ g : ℝ → ℝ, (∀ t ∈ Set.Ioi R, |g t| ≤ D * t ^ (-β)) →
      (∫⁻ t in Set.Ioi R, ‖g t‖ₑ ^ q) ≤
        ENNReal.ofReal (D ^ q * (R ^ (1 - β * q) / (β * q - 1))) := fun g hg ↦
    (setLIntegral_mono' measurableSet_Ioi (g := fun t ↦ ENNReal.ofReal (D ^ q) * ‖t ^ (-β)‖ₑ ^ q)
      fun t ht ↦ by
        have ht0 := hR.trans ht
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (Real.rpow_nonneg ht0.le _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht0.le _) hq.le,
          ← ENNReal.ofReal_mul hD_q, ← Real.mul_rpow hD (Real.rpow_nonneg ht0.le _)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hg t ht) hq.le)).trans
      (by rw [lintegral_const_mul' (ENNReal.ofReal (D ^ q)) _ ENNReal.ofReal_ne_top,
            lintegral_rpow_neg_Ioi hq hβq hR, ← ENNReal.ofReal_mul hD_q])
  have hIoi := hIoi_b f fun t ht ↦ by
    simpa [abs_of_pos (hR.trans ht)] using hm2 t (ht.trans_le (le_abs_self t))
  have hIio : (∫⁻ t in Set.Iio (-R), ‖f t‖ₑ ^ q) ≤
      ENNReal.ofReal (D ^ q * (R ^ (1 - β * q) / (β * q - 1))) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi R = Set.Iio (-R) := by ext t; simp
    have mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Set.Ioi R)
    rw [hpre] at mp
    rw [show (∫⁻ t in Set.Iio (-R), ‖f t‖ₑ ^ q) = ∫⁻ u in Set.Ioi R, ‖f (-u)‖ₑ ^ q by
      simpa using mp.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun u : ℝ ↦ ‖f (-u)‖ₑ ^ q)]
    exact hIoi_b (fun u ↦ f (-u)) fun u hu ↦ by
      have hu0 := hR.trans hu
      simpa [abs_neg, abs_of_pos hu0] using hm2 (-u) (by rwa [abs_neg, abs_of_pos hu0])
  have hmeas_le : (volume : Measure ℝ) ≤
      volume.restrict (Set.Iio (-R)) +
        (volume.restrict (Set.Icc (-R) R) + volume.restrict (Set.Ioi R)) := by
    have hcov : (Set.univ : Set ℝ) ⊆ Set.Iio (-R) ∪ (Set.Icc (-R) R ∪ Set.Ioi R) := fun t _ ↦
      (lt_or_ge t (-R)).elim Or.inl fun h1 ↦
        (le_or_gt t R).elim (fun h2 ↦ Or.inr (Or.inl ⟨h1, h2⟩)) (fun h2 ↦ Or.inr (Or.inr h2))
    conv_lhs => rw [← Measure.restrict_univ (μ := volume)]
    exact (Measure.restrict_mono hcov le_rfl).trans
      ((Measure.restrict_union_le _ _).trans (add_le_add le_rfl (Measure.restrict_union_le _ _)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq.le]
  have h1 : 0 ≤ (D / R ^ β) ^ q * (2 * R) := by positivity
  have h2 : 0 ≤ D ^ q * (R ^ (1 - β * q) / (β * q - 1)) :=
    mul_nonneg hD_q (div_nonneg (Real.rpow_nonneg hR.le _) hden.le)
  have hsum : (∫⁻ t, ‖f t‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal ((D / R ^ β) ^ q * (2 * R) +
      2 * (D ^ q * (R ^ (1 - β * q) / (β * q - 1)))) := by
    refine (lintegral_mono' hmeas_le le_rfl).trans ?_
    simp only [lintegral_add_measure]
    refine (add_le_add hIio (add_le_add hIcc hIoi)).trans_eq ?_
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h2 (add_nonneg h1 h2)]; congr 1; ring
  exact (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg (add_nonneg h1 (mul_nonneg (by norm_num) h2)) (by positivity))

lemma twoTangentApprox_eq_max_of_pos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t) {x y : EReal} (hx : a ≤ x)
    (hxy : x < y) (hy : y ≤ b) (t : ℝ) :
    twoTangentApprox ρ x y t = max (extTangent ρ x t) (extTangent ρ y t) := by
  have hsl := extSlope_lt_extSlope_of_pos hα hρ hpos hx hxy hy
  have hcx := extTangent_tangentCross_eq hsl.ne
  rw [twoTangentApprox_def]; split_ifs with htc
  · refine (le_max_left (extTangent ρ x t) (extTangent ρ y t)).antisymm (max_le le_rfl ?_)
    simp only [extTangent_def] at hcx ⊢; nlinarith
  · have hgt := not_le.mp htc
    refine (le_max_right (extTangent ρ x t) (extTangent ρ y t)).antisymm (max_le ?_ le_rfl)
    simp only [extTangent_def] at hcx ⊢; nlinarith

private lemma eLpNorm_comp_neg_eq {f g : ℝ → ℝ} (x y : EReal) (q : ℝ≥0∞)
    (hf : AEStronglyMeasurable f (volume.restrict (erealIoo x y)))
    (hg : AEStronglyMeasurable g (volume.restrict (erealIoo (-y) (-x))))
    (hae : ∀ᵐ t ∂(volume.restrict (erealIoo x y)), |f t| = |g (-t)|) :
    eLpNorm f q (volume.restrict (erealIoo x y)) =
      eLpNorm g q (volume.restrict (erealIoo (-y) (-x))) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' erealIoo (-y) (-x) = erealIoo x y := by
    ext t; simp only [mem_preimage, mem_erealIoo_iff, EReal.coe_neg, EReal.neg_lt_neg_iff]
    exact and_comm
  have mp : MeasurePreserving (fun t : ℝ ↦ -t)
      (volume.restrict (erealIoo x y)) (volume.restrict (erealIoo (-y) (-x))) := by
    simpa [hpre] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (erealIoo (-y) (-x))
  rw [← eLpNorm_comp_measurePreserving hg mp]
  exact eLpNorm_congr_norm_ae hf (hg.comp_quasiMeasurePreserving mp.quasiMeasurePreserving)
    (hae.mono fun _ ht ↦ by simpa [Function.comp_apply, Real.norm_eq_abs] using ht)

private lemma deriv_comp_neg_apply {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  simpa [Function.comp_def] using ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv

private lemma secondDeriv_comp_neg_apply {ρ : ℝ → ℝ}
    (h₁ : Differentiable ℝ ρ) (h₂ : Differentiable ℝ (deriv ρ)) (x : ℝ) :
    deriv (deriv (fun t ↦ ρ (-t))) x = deriv (deriv ρ) (-x) := by
  rw [show deriv (fun t ↦ ρ (-t)) = fun t ↦ -deriv ρ (-t) from funext (deriv_comp_neg_apply h₁)]
  simpa [Function.comp_def] using ((h₂ (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg.deriv

lemma eLpNorm_comp_neg_affine {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {σ c : ℝ} (hσ : |σ| = 1)
    (heq : ∀ u : ℝ, ρ (-u) = σ * ρ u + c * u) (x y : EReal) (q : ℝ≥0∞) :
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ x y t) q (volume.restrict (erealIoo x y)) =
      eLpNorm (fun u ↦ ρ u - twoTangentApprox ρ (-y) (-x) u) q
        (volume.restrict (erealIoo (-y) (-x))) ∧
    eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t) q
        (volume.restrict (erealIoo x y)) =
      eLpNorm (fun u ↦ deriv ρ u - deriv (twoTangentApprox ρ (-y) (-x)) u) q
        (volume.restrict (erealIoo (-y) (-x))) ∧
    eLpNorm (deriv (deriv ρ)) q (volume.restrict (erealIoo x y)) =
      eLpNorm (deriv (deriv ρ)) q (volume.restrict (erealIoo (-y) (-x))) := by
  let ρ₁ : ℝ → ℝ := fun u ↦ ρ (-u); have hρ₁ : ρ₁ = fun u ↦ σ * ρ u + c * u := funext heq
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hd_aff : ∀ r : ℝ, deriv (fun u ↦ σ * ρ u + c * u) r = σ * deriv ρ r + c := fun r ↦ by
    simpa using (((hρ.diff_one r).hasDerivAt.const_mul σ).fun_add
      ((hasDerivAt_id' r).const_mul c)).deriv
  have hpos_as := slantAsymptotePos_unique hα hρ.comp_neg (a := σ * slantSlopePos ρ + c)
    (b := σ * slantInterceptPos ρ) (((tendsto_const_nhds (x := σ)).mul
      (tendsto_sub_slantAsymptotePos hα hρ)).congr' (Eventually.of_forall fun u ↦ by
        simp only [heq u, slantAsymptotePos_apply]; ring) |>.trans (by simp))
  have hneg_as := slantAsymptoteNeg_unique hα hρ.comp_neg (a := σ * slantSlopeNeg ρ + c)
    (b := σ * slantInterceptNeg ρ) (((tendsto_const_nhds (x := σ)).mul
      (tendsto_sub_slantAsymptoteNeg hα hρ)).congr' (Eventually.of_forall fun u ↦ by
        simp only [heq u, slantAsymptoteNeg_apply]; ring) |>.trans (by simp))
  have hext_s : ∀ z : EReal, extSlope ρ₁ z = σ * extSlope ρ z + c := fun z ↦ by
    cases z using EReal.rec with
    | bot => rw [extSlope_bot, extSlope_bot]; exact hneg_as.1.symm
    | top => rw [extSlope_top, extSlope_top]; exact hpos_as.1.symm
    | coe r => rw [extSlope_coe, extSlope_coe, hρ₁, hd_aff r]
  have hext_i : ∀ z : EReal, extIntercept ρ₁ z = σ * extIntercept ρ z := fun z ↦ by
    cases z using EReal.rec with
    | bot => exact hneg_as.2.symm
    | top => exact hpos_as.2.symm
    | coe r => simp only [extIntercept_coe]; rw [hρ₁, hd_aff r]; ring
  have htc : tangentCross ρ₁ (-y) (-x) = tangentCross ρ (-y) (-x) := by
    simp only [tangentCross_def, hext_i, hext_s]
    rw [show -(σ * extIntercept ρ (-x) - σ * extIntercept ρ (-y)) =
        σ * -(extIntercept ρ (-x) - extIntercept ρ (-y)) by ring,
      show σ * extSlope ρ (-x) + c - (σ * extSlope ρ (-y) + c) =
        σ * (extSlope ρ (-x) - extSlope ρ (-y)) by ring, mul_div_mul_left _ _ hσ0]
  have htc_eq : tangentCross ρ₁ (-y) (-x) = -tangentCross ρ x y := by
    rw [tangentCross_def, tangentCross_def, extIntercept_comp_neg hρ x,
      extIntercept_comp_neg hρ y, extSlope_comp_neg hρ x, extSlope_comp_neg hρ y]; ring
  have hne1 : ∀ᵐ t ∂(volume.restrict (erealIoo x y)), t ≠ tangentCross ρ x y :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  refine ⟨?_, ?_, ?_⟩
  · refine eLpNorm_comp_neg_eq x y q
      (hρ.continuous.measurable.sub (measurable_twoTangentApprox _ _ _)).aestronglyMeasurable
      (hρ.continuous.measurable.sub (measurable_twoTangentApprox _ _ _)).aestronglyMeasurable ?_
    filter_upwards [hne1] with t ht
    have h_comp : twoTangentApprox ρ₁ (-y) (-x) (-t) = twoTangentApprox ρ x y t := by
      rw [twoTangentApprox_def, twoTangentApprox_def, htc_eq]; dsimp only [ρ₁]
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · simp only [hlt.le, ↓reduceIte, show ¬ (-t ≤ -tangentCross ρ x y) by linarith]
        exact extTangent_comp_neg hρ x t
      · simp only [hgt.not_ge, ↓reduceIte, show -t ≤ -tangentCross ρ x y by linarith]
        exact extTangent_comp_neg hρ y t
    have htta : twoTangentApprox ρ₁ (-y) (-x) (-t) =
        σ * twoTangentApprox ρ (-y) (-x) (-t) + c * (-t) := by
      rw [twoTangentApprox_def, twoTangentApprox_def, htc]
      split_ifs <;> simp [extTangent_def, hext_s, hext_i] <;> ring
    have hρt : ρ t = σ * ρ (-t) + c * (-t) := by simpa using heq (-t)
    rw [show ρ t - twoTangentApprox ρ x y t =
      σ * (ρ (-t) - twoTangentApprox ρ (-y) (-x) (-t)) by linarith, abs_mul, hσ, one_mul]
  · refine eLpNorm_comp_neg_eq x y q (hρ.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox _ _ _ _))
      (hρ.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox _ _ _ _)) ?_
    filter_upwards [hne1] with t ht
    have htc_ne : -t ≠ tangentCross ρ (-y) (-x) := fun h ↦ ht (by linarith [htc, htc_eq, h])
    have h_dcomp : deriv (twoTangentApprox ρ₁ (-y) (-x)) (-t) =
        -deriv (twoTangentApprox ρ x y) t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv,
          (hasDerivAt_twoTangentApprox_of_gt (by rw [htc_eq]; linarith)).deriv,
          extSlope_comp_neg hρ x]
      · rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv,
          (hasDerivAt_twoTangentApprox_of_lt (by rw [htc_eq]; linarith)).deriv,
          extSlope_comp_neg hρ y]
    have hder_shift : deriv (twoTangentApprox ρ₁ (-y) (-x)) (-t) =
        σ * deriv (twoTangentApprox ρ (-y) (-x)) (-t) + c := by
      rcases lt_or_gt_of_ne htc_ne with hlt | hgt
      · rw [(hasDerivAt_twoTangentApprox_of_lt (htc ▸ hlt)).deriv,
          (hasDerivAt_twoTangentApprox_of_lt hlt).deriv, hext_s]
      · rw [(hasDerivAt_twoTangentApprox_of_gt (htc ▸ hgt)).deriv,
          (hasDerivAt_twoTangentApprox_of_gt hgt).deriv, hext_s]
    have hd1 : deriv ρ₁ (-t) = -deriv ρ t := by
      dsimp [ρ₁]; rw [deriv_comp_neg_apply hρ.diff_one (-t), neg_neg]
    have hd2 : deriv ρ₁ (-t) = σ * deriv ρ (-t) + c := hρ₁ ▸ hd_aff (-t)
    rw [show deriv ρ t - deriv (twoTangentApprox ρ x y) t =
      -(σ * (deriv ρ (-t) - deriv (twoTangentApprox ρ (-y) (-x)) (-t))) by linarith,
      abs_neg, abs_mul, hσ, one_mul]
  · refine eLpNorm_comp_neg_eq x y q (measurable_secondDeriv hρ).aestronglyMeasurable
      (measurable_secondDeriv hρ).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have h1 := secondDeriv_comp_neg_apply hρ.diff_one hρ.diff_two (-t); rw [neg_neg] at h1
    have h2 : deriv (deriv ρ₁) (-t) = σ * deriv (deriv ρ) (-t) := by
      rw [show deriv ρ₁ = fun u ↦ σ * deriv ρ u + c from funext fun u ↦ hρ₁ ▸ hd_aff u]
      exact (((hρ.diff_two (-t)).hasDerivAt.const_mul σ).add_const c).deriv
    rw [← h1, h2, abs_mul, hσ, one_mul]

end Helpers

/-! ### Curvature Exponents, `HasTangentBounds`, and Bounded Reductions -/

section GlobalLemmaTwo

/-- Curvature exponent `p / (2p + 1)` (`1 / 2` for `p = ⊤`) in Lemma 2 value bounds. -/
def tangentValExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then ENNReal.ofReal (1 / 2)
  else ENNReal.ofReal (p.toReal / (2 * p.toReal + 1))

/-- Curvature exponent `p / (p + 1)` (`1` for `p = ⊤`) in Lemma 2 derivative bounds. -/
def tangentDerivExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then 1 else ENNReal.ofReal (p.toReal / (p.toReal + 1))

@[simp] lemma tangentValExp_top : tangentValExp ⊤ = ENNReal.ofReal (1 / 2) := rfl
@[simp] lemma tangentDerivExp_top : tangentDerivExp ⊤ = 1 := rfl

lemma tangentValExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    tangentValExp p = ENNReal.ofReal (p.toReal / (2 * p.toReal + 1)) := by
  simp [tangentValExp, hp]

lemma tangentDerivExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    tangentDerivExp p = ENNReal.ofReal (p.toReal / (p.toReal + 1)) := by
  simp [tangentDerivExp, hp]

lemma tangentValExp_toReal_pos {p : ℝ≥0∞} (hp : 0 < p) :
    0 < (tangentValExp p).toReal := by
  by_cases hptop : p = ⊤
  · simp [hptop]
  · have hq := ENNReal.toReal_pos hp.ne' hptop
    rw [tangentValExp_of_ne_top hptop, ENNReal.toReal_ofReal (by positivity)]; positivity

lemma tangentDerivExp_toReal_pos {p : ℝ≥0∞} (hp : 0 < p) :
    0 < (tangentDerivExp p).toReal := by
  by_cases hptop : p = ⊤
  · simp [hptop]
  · have hq := ENNReal.toReal_pos hp.ne' hptop
    rw [tangentDerivExp_of_ne_top hptop, ENNReal.toReal_ofReal (by positivity)]; positivity

lemma tangentValExp_ne_top (p : ℝ≥0∞) : tangentValExp p ≠ ⊤ := by
  by_cases h : p = ⊤ <;> simp [tangentValExp, h]

lemma tangentDerivExp_ne_top (p : ℝ≥0∞) : tangentDerivExp p ≠ ⊤ := by
  by_cases h : p = ⊤ <;> simp [tangentDerivExp, h]

/-- Global Lemma 2 predicate for `(ρ, P)` at exponent `p`:
there exist nonnegative constants `A, B` controlling value and derivative `L^p` tangent
approximation errors over every compatible subinterval `erealIoo x y ⊆ P.interval i`. -/
structure HasTangentBounds (ρ : ℝ → ℝ) (P : CompatiblePartition ρ)
    (p : ℝ≥0∞) (A B : ℝ) : Prop where
  /-- Nonnegativity of the value constant `A`. -/
  nonneg_A : 0 ≤ A
  /-- Nonnegativity of the derivative constant `B`. -/
  nonneg_B : 0 ≤ B
  /-- Value tangent bound on all subintervals of compatible intervals. -/
  val_bound : ∀ (i : Fin (P.numInterior + 1)) {x y : EReal},
    P.nodes i.castSucc ≤ x → x < y → y ≤ P.nodes i.succ →
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ x y t) p (volume.restrict (erealIoo x y)) ≤
      ENNReal.ofReal A *
        eLpNorm (deriv (deriv ρ)) (tangentValExp p) (volume.restrict (erealIoo x y))
  /-- Derivative tangent bound on all subintervals of compatible intervals. -/
  deriv_bound : ∀ (i : Fin (P.numInterior + 1)) {x y : EReal},
    P.nodes i.castSucc ≤ x → x < y → y ≤ P.nodes i.succ →
    eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t) p
        (volume.restrict (erealIoo x y)) ≤
      ENNReal.ofReal B *
        eLpNorm (deriv (deriv ρ)) (tangentDerivExp p) (volume.restrict (erealIoo x y))

lemma eLpNorm_top_deriv_le_of_one_le {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (x y : EReal) {C : ℝ} (hC : 1 ≤ C) :
    eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t) ⊤
        (volume.restrict (erealIoo x y)) ≤
      ENNReal.ofReal C *
        eLpNorm (deriv (deriv ρ)) (tangentDerivExp ⊤) (volume.restrict (erealIoo x y)) := by
  rw [tangentDerivExp_top]
  refine (eLpNorm_top_deriv_sub_twoTangentApprox_le hα hρ x y).trans ?_
  simpa using ofReal_mul_le hC (N := eLpNorm (deriv (deriv ρ)) 1 (volume.restrict (erealIoo x y)))

lemma left_power_tangent_bounds {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (n : ℕ)
    (hbound : ∀ t ∈ Set.Ioo a b,
      c₁ * (t - a) ^ n ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ c₂ * (t - a) ^ n)
    {x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) p
        (volume.restrict (erealIoo (x : EReal) (y : EReal))) ≤
      ENNReal.ofReal (if p = ⊤ then (c₂ / (2 * c₁)) * (2 : ℝ) ^ (n + 2)
        else (c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + 2 + p.toReal⁻¹)) *
        eLpNorm (deriv (deriv ρ)) (tangentValExp p)
          (volume.restrict (erealIoo (x : EReal) (y : EReal))) ∧
    eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) p
        (volume.restrict (erealIoo (x : EReal) (y : EReal))) ≤
      ENNReal.ofReal (if p = ⊤ then 1
        else (c₂ / c₁) * (2 : ℝ) ^ ((n : ℝ) + 1 + p.toReal⁻¹)) *
        eLpNorm (deriv (deriv ρ)) (tangentDerivExp p)
          (volume.restrict (erealIoo (x : EReal) (y : EReal))) := by
  obtain ⟨hfin, htop⟩ := lem_bound_of_left_power hρ hc₁ hc₂ n hbound hax hxy hyb
  by_cases hptop : p = ⊤
  · subst hptop; rw [erealIoo_coe_coe, tangentValExp_top]
    refine ⟨by simpa using htop, ?_⟩; rw [← erealIoo_coe_coe]
    simpa using eLpNorm_top_deriv_le_of_one_le hα hρ (x : EReal) (y : EReal) le_rfl
  · rw [erealIoo_coe_coe, tangentValExp_of_ne_top hptop, tangentDerivExp_of_ne_top hptop]
    simpa [hptop] using hfin p hp0 hptop

lemma pinched_tangent_bounds {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b m M K : ℝ} (hm : 0 < m) (hM : m ≤ M) (hKm : M / m ≤ K)
    (hbound : ∀ t ∈ Set.Ioo a b, m ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ M)
    {x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) p
        (volume.restrict (erealIoo (x : EReal) (y : EReal))) ≤
      ENNReal.ofReal (if p = ⊤ then (K / 2) * 4
        else (K / 2) * (2 : ℝ) ^ ((2 : ℝ) + p.toReal⁻¹)) *
        eLpNorm (deriv (deriv ρ)) (tangentValExp p)
          (volume.restrict (erealIoo (x : EReal) (y : EReal))) ∧
    eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) p
        (volume.restrict (erealIoo (x : EReal) (y : EReal))) ≤
      ENNReal.ofReal (if p = ⊤ then 1 else K * (2 : ℝ) ^ ((1 : ℝ) + p.toReal⁻¹)) *
        eLpNorm (deriv (deriv ρ)) (tangentDerivExp p)
          (volume.restrict (erealIoo (x : EReal) (y : EReal))) := by
  obtain ⟨hv, hd⟩ := left_power_tangent_bounds hα hρ hm hM 0
    (fun t ht ↦ by simpa using hbound t ht) hax hxy hyb hp0
  refine ⟨hv.trans (ofReal_mul_le ?_), hd.trans (ofReal_mul_le ?_)⟩ <;> by_cases hptop : p = ⊤
  · simp only [hptop, ↓reduceIte, zero_add]
    rw [show M / (2 * m) * (2 : ℝ) ^ 2 = (M / m) / 2 * 4 by ring]; gcongr
  · simp only [hptop, ↓reduceIte, Nat.cast_zero, zero_add]
    rw [show M / (2 * m) = (M / m) / 2 by ring]; gcongr
  · simp [hptop]
  · simp only [hptop, ↓reduceIte, Nat.cast_zero, zero_add]; gcongr

end GlobalLemmaTwo

end Papers.arxiv_2303_11617
