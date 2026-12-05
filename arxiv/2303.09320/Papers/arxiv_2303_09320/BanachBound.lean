module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.SobolevDefs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Direct Banach-Space Semigroup Stability Bounds and Latushkin–Yurov Estimate

Direct Banach-space proof of Helffer's semigroup norm estimate (Theorem `\ref{thBanach}`) and
the quantitative Latushkin–Yurov exponential stability bound for B. Helffer, *Stability estimates
for semigroups in the Banach case* (`main.tex`).

## Main declarations

* `Papers.arxiv_2303_09320.duhamelConv_deriv_cutoff`: cutoff Duhamel identity
  $(1 - \chi(t)) S(t) v = -\mathcal{K}^+(\chi'(\cdot) S(\cdot) v)(t)$ for Lipschitz cutoffs.
* `Papers.arxiv_2303_09320.exp_neg_mul_norm_realOperator_le_of_cutoffs`: double-cutoff operator
  bound `\eqref{eq:banach}`.
* `Papers.arxiv_2303_09320.optimalHolderCutoff`,
  `Papers.arxiv_2303_09320.expWeightedLpNorm_deriv_optimalHolderCutoff_mul`,
  `Papers.arxiv_2303_09320.semigroup_norm_le_of_duhamelNorm`: explicit optimal Hölder cutoffs
  and Theorem `\ref{thBanach}` (`\eqref{int.4aaa}`) for $t \ge a + b$.
* `Papers.arxiv_2303_09320.semigroup_norm_le_exp_of_duhamelNorm`: Latushkin–Yurov bound
  $\|S(t)\| \le M e^{\omega t}$.

## Source correspondence (`main.tex`)

* Theorem `\ref{thBanach}`, `\eqref{eq:h1}`, `\eqref{int.4aaa}`, `\eqref{eq:banach}`, `\eqref{18}`,
  `\eqref{19}` (ll. 112–124, 168–248): `duhamelConv_deriv_cutoff`,
  `exp_neg_mul_norm_realOperator_le_of_cutoffs`, `optimalHolderCutoff`,
  `expWeightedLpNorm_deriv_optimalHolderCutoff_mul`, `semigroup_norm_le_of_duhamelNorm`.
* Section 2.2, Latushkin–Yurov theorem (ll. 251–268): `semigroup_norm_le_exp_of_duhamelNorm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Cutoff Duhamel identity and double-cutoff bound -/

section BanachCutoffs

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma abs_deriv_le_of_lipschitzWith {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (s : ℝ) : |deriv f s| ≤ K := by
  by_cases hd : DifferentiableAt ℝ f s
  · rw [← Real.norm_eq_abs]
    refine le_of_tendsto' hd.hasDerivAt.tendsto_slope_zero.norm fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, ← Real.dist_eq]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [inv_mul_le_iff₀ (abs_pos.mpr hx)]
      simpa [Real.dist_eq, mul_comm] using hf.dist_le_mul (s + x) s
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact K.coe_nonneg

private lemma integral_Ioo_deriv_eq_sub_of_lipschitzWith {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {a b : ℝ} (hab : a ≤ b) : ∫ s in Ioo a b, deriv f s = f b - f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hmem : MemLp (deriv f) (ENNReal.ofReal 1) (volume.restrict (Ioo a b)) := by
      rw [ENNReal.ofReal_one]
      exact MemLp.of_bound
        ((aestronglyMeasurable_deriv f volume).mono_measure Measure.restrict_le_self) (K : ℝ)
        (.of_forall fun s ↦ Real.norm_eq_abs (deriv f s) ▸ abs_deriv_le_of_lipschitzWith hf s)
    obtain ⟨u, ⟨hu_rep, hu_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac hlt le_rfl
      (hf.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval hmem
    rw [integral_congr_ae hu_deriv.symm, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le,
      integral_w1pDeriv_eq_sub hlt u (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le),
      hu_rep b (right_mem_Icc.mpr hlt.le), hu_rep a (left_mem_Icc.mpr hlt.le)]

private lemma deriv_eq_zero_of_eqOn_Ici {f : ℝ → ℝ} {c a s : ℝ} (h : ∀ r ≥ a, f r = c)
    (hs : a < s) : deriv f s = 0 :=
  ((Filter.EventuallyEq.symm (by filter_upwards [Ioi_mem_nhds hs] with r hr using (h r hr.le).symm)
    |>.deriv_eq).trans (deriv_const s c))

private lemma aestronglyMeasurable_exp_deriv_mul {ω a : ℝ} (ha : 0 < a) {m χ : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) :
    AEStronglyMeasurable (fun s ↦ Real.exp (-(ω * s)) • (deriv χ s * m s))
      (volume.restrict (Ioo 0 a)) := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-(ω * s)) * m (projIcc 0 a ha.le s)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (hm_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (projIcc 0 a ha.le s).2)
  refine (hc.aestronglyMeasurable.mul ((aestronglyMeasurable_deriv χ volume).mono_measure
    Measure.restrict_le_self)).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  simp only [Pi.mul_apply, smul_eq_mul, projIcc_of_mem ha.le (Ioo_subset_Icc_self hs)]; ring

private lemma memLp_exp_deriv_mul {ω p a : ℝ} (ha : 0 < a) {m χ : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) {K : ℝ≥0} (hχ_lip : LipschitzWith K χ) :
    MemLp (fun s ↦ Real.exp (-(ω * s)) • (deriv χ s * m s)) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 a)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  refine MemLp.of_bound (aestronglyMeasurable_exp_deriv_mul ha hm_cont)
    (Real.exp (|ω| * a) * ((K : ℝ) * M)) (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr <| ((le_abs_self _).trans_eq
      (by rw [abs_neg, abs_mul, abs_of_pos hs.1])).trans
    (mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg ω)))
    (mul_le_mul (abs_deriv_le_of_lipschitzWith hχ_lip s)
      (Real.norm_eq_abs (m s) ▸ hM s (Ioo_subset_Icc_self hs)) (abs_nonneg _) K.coe_nonneg)
    (by positivity) (Real.exp_nonneg _)

private lemma expWeightedLpNorm_eq_integral_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ω p : ℝ} (hp : 0 < p) {I : Set ℝ} {u : ℝ → E}
    (hmem : MemLp (fun s ↦ Real.exp (-(ω * s)) • u s) (ENNReal.ofReal p) (volume.restrict I)) :
    expWeightedLpNorm ω p I u = (∫ s in I, (Real.exp (-(ω * s)) * ‖u s‖) ^ p) ^ (1 / p) := by
  have hint : IntegrableOn (fun s ↦ (Real.exp (-(ω * s)) * ‖u s‖) ^ p) I volume :=
    (hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
      (ae_of_all _ fun s ↦ by
        simp [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ENNReal.toReal_ofReal hp.le])
  have heq : ∫⁻ s in I, ‖Real.exp (-(ω * s)) • u s‖ₑ ^ p =
      ENNReal.ofReal (∫ s in I, (Real.exp (-(ω * s)) * ‖u s‖) ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr fun s ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    congr 1; rw [eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_nonneg _), ← ofReal_norm,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [expWeightedLpNorm_def, expWeightedLpENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_of_eLpNorm_ne_top hmem.ne),
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow, heq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

/-- Cutoff Duhamel identity: if $\chi : \mathbb{R} \to \mathbb{R}$ is Lipschitz with $\chi(0) = 1$,
then for all $t \ge 0$ and $v \in B$,
$(1 - \chi(t)) S(t) v = -\mathcal{K}^+(\chi'(\cdot) S(\cdot) v)(t)$. -/
theorem duhamelConv_deriv_cutoff (S : StronglyContinuousSemigroup B) {K : ℝ≥0} {χ : ℝ → ℝ}
    (hχ_lip : LipschitzWith K χ) (hχ_zero : χ 0 = 1) {t : ℝ} (ht : 0 ≤ t) (v : B) :
    (1 - χ t) • S.realOperator t v =
      -duhamelConv S (fun s ↦ deriv χ s • S.realOperator s v) t := by
  have hconv : duhamelConv S (fun s ↦ deriv χ s • S.realOperator s v) t =
      (∫ s in Ioo 0 t, deriv χ s) • S.realOperator t v := by
    rw [duhamelConv_apply, ← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [map_smul, ← S.realOperator_add_apply (t - s) s (sub_nonneg.mpr hs.2.le) hs.1.le,
      sub_add_cancel]
  rw [hconv, integral_Ioo_deriv_eq_sub_of_lipschitzWith hχ_lip ht, hχ_zero, ← neg_smul, neg_sub]

end BanachCutoffs

/-- Double-cutoff Banach operator bound (`\eqref{eq:banach}`): for $t > a + b$ and Lipschitz
cutoffs $\chi_1, \chi_2$ equal to $1$ on $(-\infty, 0]$ and vanishing on $[a, \infty)$ and
$[b, \infty)$,
$e^{-\omega t} \|S(t)\| \le K_{\omega,p} \|\chi_1' m\|_{e^{\omega \cdot} L^p(0,a)}
\|\chi_2' m\|_{e^{\omega \cdot} L^q(0,b)}$. -/
theorem exp_neg_mul_norm_realOperator_le_of_cutoffs
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : StronglyContinuousSemigroup B) {ω p q a b t : ℝ} (hp : 1 < p)
    (hq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) (ht : a + b < t)
    (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_bound : ∀ s ≥ 0, ‖S.realOperator s‖ ≤ m s) {K₁ K₂ : ℝ≥0} {χ₁ χ₂ : ℝ → ℝ}
    (hχ₁_lip : LipschitzWith K₁ χ₁) (hχ₁_one : ∀ s ≤ 0, χ₁ s = 1) (hχ₁_zero : ∀ s ≥ a, χ₁ s = 0)
    (hχ₂_lip : LipschitzWith K₂ χ₂) (hχ₂_one : ∀ s ≤ 0, χ₂ s = 1) (hχ₂_zero : ∀ s ≥ b, χ₂ s = 0) :
    Real.exp (-(ω * t)) * ‖S.realOperator t‖ ≤
      duhamelNorm S ω p * expWeightedLpNorm ω p (Ioo 0 a) (fun s ↦ deriv χ₁ s * m s) *
        expWeightedLpNorm ω q (Ioo 0 b) (fun s ↦ deriv χ₂ s * m s) := by
  have hp0 : 0 < p := by linarith
  have hq_conj : q.HolderConjugate p := hq.symm
  have hq0 : 0 < q := hq_conj.pos
  rw [← Real.norm_of_nonneg (Real.exp_nonneg (-(ω * t))), ← norm_smul]
  refine (Real.exp (-(ω * t)) • S.realOperator t).opNorm_le_bound
    (mul_nonneg (mul_nonneg (duhamelNorm_nonneg _ _ _) (expWeightedLpNorm_nonneg _ _ _ _))
      (expWeightedLpNorm_nonneg _ _ _ _)) fun v ↦ ?_
  let u₁ : ℝ → B := fun r ↦ deriv χ₁ r • S.realOperator r v
  have hχ₂_int : ∫ r in Ioo 0 b, deriv χ₂ r = -1 := by
    rw [integral_Ioo_deriv_eq_sub_of_lipschitzWith hχ₂_lip hb.le, hχ₂_zero b le_rfl,
      hχ₂_one 0 le_rfl]; ring
  have hStv : S.realOperator t v =
      ∫ s in Ioo (t - b) t, deriv χ₂ (t - s) • S.realOperator (t - s) (duhamelConv S u₁ s) := by
    calc S.realOperator t v
        = -(∫ r in Ioo 0 b, deriv χ₂ r) • S.realOperator t v := by rw [hχ₂_int]; simp
      _ = -∫ r in Ioo 0 b, deriv χ₂ r • S.realOperator r (S.realOperator (t - r) v) := by
          rw [neg_smul, ← integral_smul_const]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          rw [← S.realOperator_add_apply r (t - r) hr.1.le (by linarith [hr.2, ht]), add_sub_cancel]
      _ = -∫ s in Ioo (t - b) t,
            deriv χ₂ (t - s) • S.realOperator (t - s) (S.realOperator s v) := by
          congr 1; rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hb.le,
            ← intervalIntegral.integral_of_le (by linarith)]
          simpa only [sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
            (fun s ↦ deriv χ₂ (t - s) • S.realOperator (t - s) (S.realOperator s v)) t
            (a := 0) (b := b)
      _ = ∫ s in Ioo (t - b) t,
            deriv χ₂ (t - s) • S.realOperator (t - s) (duhamelConv S u₁ s) := by
          rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hdu := duhamelConv_deriv_cutoff S hχ₁_lip (hχ₁_one 0 le_rfl) (t := s)
            (by linarith [hs.1, ht]) v
          rw [hχ₁_zero s (by linarith [hs.1, ht]), sub_zero, one_smul] at hdu
          rw [hdu, map_neg, smul_neg, neg_neg]
  let F : ℝ → ℝ := fun s ↦ Real.exp (-(ω * (t - s))) * (|deriv χ₂ (t - s)| * m (t - s))
  let G : ℝ → ℝ := fun s ↦ Real.exp (-(ω * s)) * ‖duhamelConv S u₁ s‖
  have hm_icc_a : ContinuousOn m (Icc 0 a) := hm_cont.mono Icc_subset_Ici_self
  have hm_icc_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hmem_a := memLp_exp_deriv_mul (ω := ω) (p := p) ha hm_icc_a hχ₁_lip
  have hmem_b := memLp_exp_deriv_mul (ω := ω) (p := q) hb hm_icc_b hχ₂_lip
  have hu₁_enorm_le : expWeightedLpENorm ω p (Ioi 0) u₁ ≤
      ENNReal.ofReal ‖v‖ * expWeightedLpENorm ω p (Ioo 0 a) (fun r ↦ deriv χ₁ r * m r) := by
    have hmeas_ioi : AEStronglyMeasurable (fun s ↦ Real.exp (-(ω * s)) • u₁ s)
        (volume.restrict (Ioi 0)) :=
      (((aestronglyMeasurable_deriv χ₁ volume).mono_measure Measure.restrict_le_self).smul
        ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(ω * r))).smul
          (S.continuous_realOperator_apply v)).aestronglyMeasurable).congr
        (ae_of_all _ fun r ↦ by simp [u₁, smul_comm (Real.exp (-(ω * r)))])
    rw [expWeightedLpENorm_def, expWeightedLpENorm_def,
      ← eLpNorm_norm (fun s ↦ Real.exp (-(ω * s)) • u₁ s) hmeas_ioi]
    conv_rhs => rw [← Real.eNorm_eq_ofReal (norm_nonneg v),
      ← eLpNorm_const_smul ‖v‖ (fun r ↦ Real.exp (-(ω * r)) • (deriv χ₁ r * m r))]
    have hae : (fun r ↦ ‖Real.exp (-(ω * r)) • u₁ r‖) =ᵐ[volume.restrict (Ioi 0)]
        (Ioo 0 a).indicator (fun r ↦ ‖Real.exp (-(ω * r)) • u₁ r‖) := by
      filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ r : ℝ, r ≠ a),
        ae_restrict_mem measurableSet_Ioi] with r hr_ne hr_pos
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · simp [show r ∈ Ioo 0 a from ⟨hr_pos, hlt⟩]
      · simp [show r ∉ Ioo 0 a from fun h ↦ not_lt_of_gt hgt h.2, u₁,
          deriv_eq_zero_of_eqOn_Ici hχ₁_zero hgt]
    conv_lhs => rw [eLpNorm_congr_ae hae,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    refine eLpNorm_mono_ae
      (hmeas_ioi.norm.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
    have hmr : 0 ≤ m r := (norm_nonneg _).trans (hm_bound r hr.1.le)
    simp only [u₁, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v), abs_of_nonneg hmr, abs_abs,
      abs_of_nonneg (norm_nonneg (S.realOperator r v)), abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(ω * r)) * (|deriv χ₁ r| * ‖S.realOperator r v‖)
        ≤ Real.exp (-(ω * r)) * (|deriv χ₁ r| * (m r * ‖v‖)) := by
          gcongr; exact ((S.realOperator r).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hm_bound r hr.1.le) (norm_nonneg v))
      _ = ‖v‖ * (Real.exp (-(ω * r)) * (|deriv χ₁ r| * m r)) := by ring
  have hu₁_lt : expWeightedLpENorm ω p (Ioi 0) u₁ < ⊤ := hu₁_enorm_le.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rwa [expWeightedLpENorm_def]))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_icc_b
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo (t - b) t)) := by
    have hc2 : Continuous (fun s : ℝ ↦ m (projIcc 0 b hb.le (t - s))) := hm_icc_b.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.sub continuous_id)))
      fun s ↦ (projIcc 0 b hb.le (t - s)).2
    have hd : AEStronglyMeasurable (fun s ↦ |deriv χ₂ (t - s)|)
        (volume.restrict (Ioo (t - b) t)) :=
      ((aestronglyMeasurable_deriv χ₂ volume).norm.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume t)).mono_measure Measure.restrict_le_self
    refine (((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(ω * (t - s))))).mul (hd.mul hc2.aestronglyMeasurable))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    simp only [F, Pi.mul_apply,
      projIcc_of_mem hb.le (show t - s ∈ Icc 0 b from ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
  have hF_mem : MemLp F (ENNReal.ofReal q) (volume.restrict (Ioo (t - b) t)) := by
    refine MemLp.of_bound hF_meas (Real.exp (|ω| * b) * ((K₂ : ℝ) * M₂))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hr_mem : t - s ∈ Ioo 0 b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hm_nn : 0 ≤ m (t - s) := (norm_nonneg _).trans (hm_bound (t - s) hr_mem.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (abs_nonneg _) hm_nn))]
    refine mul_le_mul (Real.exp_le_exp.mpr <| ((le_abs_self _).trans_eq
        (by rw [abs_neg, abs_mul, abs_of_pos hr_mem.1])).trans
      (mul_le_mul_of_nonneg_left hr_mem.2.le (abs_nonneg ω)))
      (mul_le_mul (abs_deriv_le_of_lipschitzWith hχ₂_lip _)
        ((le_abs_self _).trans (Real.norm_eq_abs (m (t - s)) ▸ hM₂ _ (Ioo_subset_Icc_self hr_mem)))
        hm_nn K₂.coe_nonneg) (by positivity) (Real.exp_nonneg _)
  have hconv_lp_lt : MemLp (fun s ↦ Real.exp (-(ω * s)) • duhamelConv S u₁ s)
      (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
    rw [MemLp, ← expWeightedLpENorm_def]
    exact (expWeightedLpENorm_duhamelConv_le S ω hp0 hu₁_lt).trans_lt
      (ENNReal.mul_lt_top hK.lt_top hu₁_lt)
  have hG_mem : MemLp G (ENNReal.ofReal p) (volume.restrict (Ioo (t - b) t)) := by
    have heq : eLpNorm G (ENNReal.ofReal p) (volume.restrict (Ioi 0)) =
        eLpNorm (fun s ↦ ‖Real.exp (-(ω * s)) • duhamelConv S u₁ s‖)
          (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := eLpNorm_congr_ae (ae_of_all _ fun s ↦ by
        simp [G, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)])
    have hG_ioi : MemLp G (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
      rw [MemLp, heq, eLpNorm_norm]
      exacts [hconv_lp_lt, aestronglyMeasurable_of_eLpNorm_ne_top hconv_lp_lt.ne]
    exact hG_ioi.mono_measure (Measure.restrict_mono
      (fun s (hs : s ∈ Ioo (t - b) t) ↦ show 0 < s by linarith [hs.1, ht]) le_rfl)
  have hF_norm : (∫ s in Ioo (t - b) t, F s ^ q) ^ (1 / q) =
      expWeightedLpNorm ω q (Ioo 0 b) (fun r ↦ deriv χ₂ r * m r) := by
    rw [expWeightedLpNorm_eq_integral_rpow hq0 hmem_b]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hb.le]
    have hsub := intervalIntegral.integral_comp_sub_left (fun s ↦ F s ^ q) t (a := 0) (b := b)
    rw [sub_zero] at hsub
    refine hsub.symm.trans (intervalIntegral.integral_congr fun r hr ↦ ?_)
    rw [Set.uIcc_of_le hb.le] at hr
    simp [F, Real.norm_of_nonneg ((norm_nonneg _).trans (hm_bound r hr.1))]
  have hG_norm : (∫ s in Ioo (t - b) t, G s ^ p) ^ (1 / p) ≤
      duhamelNorm S ω p * expWeightedLpNorm ω p (Ioo 0 a) (fun r ↦ deriv χ₁ r * m r) * ‖v‖ := by
    have hG_le_ioi : (∫ s in Ioo (t - b) t, G s ^ p) ^ (1 / p) ≤
        expWeightedLpNorm ω p (Ioi 0) (duhamelConv S u₁) := by
      rw [expWeightedLpNorm_eq_integral_rpow hp0 hconv_lp_lt]
      have hG_int_ioi : IntegrableOn (fun s ↦ G s ^ p) (Ioi 0) volume :=
        (hconv_lp_lt.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top).congr (ae_of_all _ fun s ↦ by
            simp [G, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
              ENNReal.toReal_ofReal hp0.le])
      exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
        (setIntegral_mono_set hG_int_ioi (ae_of_all _ fun _ ↦ by positivity)
          (Eventually.of_forall fun s hs ↦ show 0 < s by linarith [hs.1, ht])) (by positivity)
    have hu₁_real : expWeightedLpNorm ω p (Ioi 0) u₁ ≤
        expWeightedLpNorm ω p (Ioo 0 a) (fun r ↦ deriv χ₁ r * m r) * ‖v‖ := by
      rw [expWeightedLpNorm_def, expWeightedLpNorm_def, mul_comm,
        ← ENNReal.toReal_ofReal (norm_nonneg v), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by rw [expWeightedLpENorm_def]; exact hmem_a.ne)) hu₁_enorm_le
    exact hG_le_ioi.trans ((expWeightedLpNorm_duhamelConv_le hp0 hK hu₁_lt).trans
      ((mul_le_mul_of_nonneg_left hu₁_real (duhamelNorm_nonneg S ω p)).trans_eq (by ring)))
  have htriple : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal p) 1 := ⟨by
    simp [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hp0.le),
      hq_conj.inv_add_inv_eq_one]⟩
  have hint_prod_int : IntegrableOn (fun s ↦ F s * G s) (Ioo (t - b) t) volume :=
    hF_mem.integrable_mul hG_mem
  have hpt_fg : ∀ s ∈ Ioo (t - b) t, ‖Real.exp (-(ω * t)) •
      (deriv χ₂ (t - s) • S.realOperator (t - s) (duhamelConv S u₁ s))‖ ≤ F s * G s := by
    intro s hs
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    calc Real.exp (-(ω * t)) *
          (|deriv χ₂ (t - s)| * ‖S.realOperator (t - s) (duhamelConv S u₁ s)‖)
        ≤ Real.exp (-(ω * t)) * (|deriv χ₂ (t - s)| * (m (t - s) * ‖duhamelConv S u₁ s‖)) := by
          gcongr; exact ((S.realOperator (t - s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hm_bound (t - s) (by linarith [hs.2])) (norm_nonneg _))
      _ = F s * G s := by
          dsimp only [F, G]; rw [show -(ω * t) = -(ω * (t - s)) + -(ω * s) by ring, Real.exp_add]
          ring
  have hint_norm_int : IntegrableOn (fun s ↦ ‖Real.exp (-(ω * t)) •
      (deriv χ₂ (t - s) • S.realOperator (t - s) (duhamelConv S u₁ s))‖)
      (Ioo (t - b) t) volume := by
    have hcont_S : Continuous (fun p : ℝ × B ↦ S.realOperator p.1 p.2) :=
      continuousOn_univ.mp (S.continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)
    have hcont_du : Continuous (duhamelConv S u₁) := continuous_duhamelConv S fun T _ ↦
      integrableOn_Ioo_of_expWeightedLpENorm_lt_top hp.le hu₁_lt T
    have h1 : AEStronglyMeasurable (fun s ↦ Real.exp (-(ω * t)) * deriv χ₂ (t - s))
        (volume.restrict (Ioo (t - b) t)) :=
      continuous_const.aestronglyMeasurable.mul
        (((aestronglyMeasurable_deriv χ₂ volume).comp_measurePreserving
          (Measure.measurePreserving_sub_left volume t)).mono_measure Measure.restrict_le_self)
    refine hint_prod_int.mono' (AEStronglyMeasurable.norm <| (h1.smul (hcont_S.comp
        ((continuous_const (y := t).sub continuous_id).prodMk hcont_du)).aestronglyMeasurable
      ).congr (ae_of_all _ fun s ↦ by simp [smul_smul]))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hpt_fg s hs))
  calc ‖(Real.exp (-(ω * t)) • S.realOperator t) v‖
      = ‖∫ s in Ioo (t - b) t, Real.exp (-(ω * t)) •
          (deriv χ₂ (t - s) • S.realOperator (t - s) (duhamelConv S u₁ s))‖ := by
        change ‖Real.exp (-(ω * t)) • S.realOperator t v‖ = _; rw [hStv, ← integral_smul]
    _ ≤ ∫ s in Ioo (t - b) t, ‖Real.exp (-(ω * t)) •
          (deriv χ₂ (t - s) • S.realOperator (t - s) (duhamelConv S u₁ s))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioo (t - b) t, F s * G s :=
        setIntegral_mono_on hint_norm_int hint_prod_int measurableSet_Ioo hpt_fg
    _ ≤ (∫ s in Ioo (t - b) t, F s ^ q) ^ (1 / q) * (∫ s in Ioo (t - b) t, G s ^ p) ^ (1 / p) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg hq_conj
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ mul_nonneg (Real.exp_nonneg _)
            (mul_nonneg (abs_nonneg _)
              ((norm_nonneg _).trans (hm_bound (t - s) (by linarith [hs.2])))))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦
            mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hF_mem hG_mem
    _ ≤ expWeightedLpNorm ω q (Ioo 0 b) (fun r ↦ deriv χ₂ r * m r) * (duhamelNorm S ω p *
          expWeightedLpNorm ω p (Ioo 0 a) (fun r ↦ deriv χ₁ r * m r) * ‖v‖) := by
        rw [hF_norm]; exact mul_le_mul_of_nonneg_left hG_norm (expWeightedLpNorm_nonneg _ _ _ _)
    _ = duhamelNorm S ω p * expWeightedLpNorm ω p (Ioo 0 a) (fun r ↦ deriv χ₁ r * m r) *
          expWeightedLpNorm ω q (Ioo 0 b) (fun r ↦ deriv χ₂ r * m r) * ‖v‖ := by ring

private lemma tendsto_one_div_nat_add (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)

/-! ### Section 2: Optimal Hölder cutoffs and Theorem `\ref{thBanach}` -/

section OptimalHolderCutoff

/-- Optimal Hölder cutoff function on $\mathbb{R}$ vanishing on $[a, \infty)$ and equal to $1$ on
$(-\infty, 0]$:
$\chi(s) = 1 - \frac{\int_0^{\min(\max(s, 0), a)} e^{q \omega \tau} m(\tau)^{-q}\,d\tau}
{\int_0^a e^{q \omega \tau} m(\tau)^{-q}\,d\tau}$. -/
def optimalHolderCutoff (ω q a : ℝ) (m : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 - (∫ τ in Ioo (0 : ℝ) (projIcc 0 (max a 0) (le_max_right a 0) s),
      Real.exp (q * ω * τ) / m τ ^ q) /
    (∫ τ in Ioo 0 a, Real.exp (q * ω * τ) / m τ ^ q)

/-- Function-level unfolding of `optimalHolderCutoff`. -/
theorem optimalHolderCutoff_def (ω q a : ℝ) (m : ℝ → ℝ) :
    optimalHolderCutoff ω q a m = fun s ↦
      1 - (∫ τ in Ioo (0 : ℝ) (projIcc 0 (max a 0) (le_max_right a 0) s),
          Real.exp (q * ω * τ) / m τ ^ q) /
        (∫ τ in Ioo 0 a, Real.exp (q * ω * τ) / m τ ^ q) := by
  ext s; rw [optimalHolderCutoff]

/-- Pointwise evaluation of `optimalHolderCutoff`. -/
@[simp, grind =]
theorem optimalHolderCutoff_apply (ω q a : ℝ) (m : ℝ → ℝ) (s : ℝ) :
    optimalHolderCutoff ω q a m s =
      1 - (∫ τ in Ioo (0 : ℝ) (projIcc 0 (max a 0) (le_max_right a 0) s),
          Real.exp (q * ω * τ) / m τ ^ q) /
        (∫ τ in Ioo 0 a, Real.exp (q * ω * τ) / m τ ^ q) := by
  rw [optimalHolderCutoff]

/-- For $s \le 0$, `optimalHolderCutoff ω q a m s = 1`. -/
theorem optimalHolderCutoff_eq_one_of_nonpos (ω q a : ℝ) (m : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    optimalHolderCutoff ω q a m s = 1 := by
  rw [optimalHolderCutoff_apply, projIcc_of_le_left (le_max_right a 0) hs]; simp

/-- For $0 < a$, $0 < q$, continuous positive $m$ on $[0, a]$, and $a \le s$,
`optimalHolderCutoff ω q a m s = 0`. -/
theorem optimalHolderCutoff_eq_zero_of_ge {ω q a : ℝ} (ha : 0 < a) (hq : 0 < q) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 a)) (hm_pos : ∀ x ∈ Icc 0 a, 0 < m x) {s : ℝ} (hs : a ≤ s) :
    optimalHolderCutoff ω q a m s = 0 := by
  have hmax : max a 0 = a := max_eq_left ha.le
  have hD_pos : 0 < ∫ τ in Ioo 0 a, Real.exp (q * ω * τ) / m τ ^ q := by
    rw [← expWeightedLpNorm_one_div_rpow_eq_integral (ω := ω) hq hm_cont hm_pos]
    exact Real.rpow_pos_of_pos (expWeightedLpNorm_one_div_pos (ω := ω) ha hq hm_cont hm_pos) q
  rw [optimalHolderCutoff_apply,
    (congrArg Subtype.val (projIcc_of_right_le (le_max_right a 0)
      (show max a 0 ≤ s by rw [hmax]; exact hs))).trans hmax,
    div_self hD_pos.ne', sub_self]

private lemma lipschitzWith_optimalHolderCutoff_and_deriv {ω q a : ℝ} (ha : 0 < a) (hq : 0 < q)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc 0 a)) (hm_pos : ∀ x ∈ Icc 0 a, 0 < m x) :
    (∃ K : ℝ≥0, LipschitzWith K (optimalHolderCutoff ω q a m)) ∧
      ∀ s ∈ Ioo 0 a, deriv (optimalHolderCutoff ω q a m) s =
        -(Real.exp (q * ω * s) / m s ^ q) /
          (∫ τ in Ioo 0 a, Real.exp (q * ω * τ) / m τ ^ q) := by
  have hmax : max a 0 = a := max_eq_left ha.le
  let w : ℝ → ℝ := fun τ ↦ Real.exp (q * ω * τ) / m τ ^ q
  have hw_cont : ContinuousOn w (Icc 0 a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      (ContinuousOn.rpow_const hm_cont fun x hx ↦ Or.inl (hm_pos x hx).ne')
      fun x hx ↦ (Real.rpow_pos_of_pos (hm_pos x hx) q).ne'
  let w₀ : ℝ → ℝ := fun τ ↦ w (projIcc 0 a ha.le τ)
  have hw₀_cont : Continuous w₀ := hw_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun τ ↦ (projIcc 0 a ha.le τ).2
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hMw_nn : 0 ≤ Mw := (norm_nonneg (w 0)).trans (hMw 0 (left_mem_Icc.mpr ha.le))
  let F₀ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, w₀ τ
  have hF₀_deriv : ∀ s : ℝ, HasDerivAt F₀ (w₀ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hw₀_cont.intervalIntegrable 0 s)
      (hw₀_cont.stronglyMeasurableAtFilter _ _) hw₀_cont.continuousAt
  have hF₀_lip : LipschitzWith ⟨Mw, hMw_nn⟩ F₀ :=
    lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hF₀_deriv s).differentiableAt) fun s ↦ by
      rw [(hF₀_deriv s).deriv]; change (‖w₀ s‖₊ : ℝ) ≤ Mw; rw [coe_nnNorm]
      exact hMw _ (projIcc 0 a ha.le s).2
  let D : ℝ := ∫ τ in Ioo 0 a, w τ
  have hD_pos : 0 < D := by
    dsimp only [D, w]; rw [← expWeightedLpNorm_one_div_rpow_eq_integral (ω := ω) hq hm_cont hm_pos]
    exact Real.rpow_pos_of_pos (expWeightedLpNorm_one_div_pos (ω := ω) ha hq hm_cont hm_pos) q
  have heq_all : ∀ s : ℝ, optimalHolderCutoff ω q a m s = 1 - F₀ (projIcc 0 a ha.le s) / D := by
    intro s
    rw [optimalHolderCutoff_apply, show (projIcc 0 (max a 0) (le_max_right a 0) s : ℝ) =
      projIcc 0 a ha.le s by change max 0 (min (max a 0) s) = max 0 (min a s); rw [hmax]]
    congr 2
    have h0_le : 0 ≤ (projIcc 0 a ha.le s : ℝ) := (projIcc 0 a ha.le s).2.1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0_le]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le h0_le] at hτ
    simp only [w₀, w, projIcc_of_mem ha.le ⟨hτ.1, hτ.2.trans (projIcc 0 a ha.le s).2.2⟩]
  have hproj_lip : LipschitzWith 1 (fun s : ℝ ↦ (projIcc 0 a ha.le s : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      change |max 0 (min a x) - max 0 (min a y)| ≤ |x - y|
      exact (abs_max_sub_max_le_max _ _ _ _).trans
        (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
  refine ⟨⟨⟨Mw, hMw_nn⟩ * 1 * ⟨D⁻¹, inv_nonneg.mpr hD_pos.le⟩, ?_⟩, fun s hs ↦ ?_⟩
  · have hcomp : LipschitzWith (⟨Mw, hMw_nn⟩ * 1 * ⟨D⁻¹, inv_nonneg.mpr hD_pos.le⟩)
        (fun s ↦ 1 - F₀ (projIcc 0 a ha.le s) / D) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, ← sub_div, abs_div,
          abs_of_pos hD_pos, div_eq_mul_inv, mul_comm]
        have h1 := (hF₀_lip.comp hproj_lip).dist_le_mul y x
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm y x] at h1; push_cast
        calc D⁻¹ * |F₀ (projIcc 0 a ha.le y) - F₀ (projIcc 0 a ha.le x)|
            ≤ D⁻¹ * (Mw * 1 * |x - y|) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hD_pos.le)
          _ = Mw * 1 * D⁻¹ * |x - y| := by ring
    simpa only [funext heq_all] using hcomp
  · have hev : optimalHolderCutoff ω q a m =ᶠ[𝓝 s] fun r ↦ 1 - F₀ r / D := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      rw [heq_all r, projIcc_of_mem ha.le (Ioo_subset_Icc_self hr)]
    rw [hev.deriv_eq, (by simpa using ((hF₀_deriv s).div_const D).const_sub 1 :
      HasDerivAt (fun r ↦ 1 - F₀ r / D) (-(w₀ s / D)) s).deriv]
    simp only [w₀, projIcc_of_mem ha.le (Ioo_subset_Icc_self hs), neg_div]; rfl

/-- Exact weighted $L^p$ norm of `deriv (optimalHolderCutoff ω q a m) * m` on $(0, a)$
(`\eqref{18}`, `\eqref{19}`):
$\|\chi' m\|_{e^{\omega \cdot} L^p(0, a)} = \|1 / m\|_{e^{-\omega \cdot} L^q(0, a)}^{-1}$. -/
theorem expWeightedLpNorm_deriv_optimalHolderCutoff_mul {ω p q a : ℝ} (hp : 1 < p)
    (hq : p.HolderConjugate q) (ha : 0 < a) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Icc 0 a))
    (hm_pos : ∀ x ∈ Icc 0 a, 0 < m x) :
    expWeightedLpNorm ω p (Ioo 0 a) (fun s ↦ deriv (optimalHolderCutoff ω q a m) s * m s) =
      1 / expWeightedLpNorm (-ω) q (Ioo 0 a) (fun s ↦ 1 / m s) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hq.symm.pos
  have hconj : 1 / p + 1 / q = 1 := by simpa only [one_div] using hq.inv_add_inv_eq_one
  have hqp : (q - 1) * p = q := by
    have h2 := congrArg (fun x ↦ x * (p * q)) hconj; field_simp at h2 ⊢; linarith
  obtain ⟨⟨K, hK_lip⟩, hderiv⟩ :=
    lipschitzWith_optimalHolderCutoff_and_deriv (ω := ω) ha hq0 hm_cont hm_pos
  let Iq : ℝ := expWeightedLpNorm (-ω) q (Ioo 0 a) (fun s ↦ 1 / m s)
  have hIq_pos : 0 < Iq := expWeightedLpNorm_one_div_pos (ω := ω) ha hq0 hm_cont hm_pos
  let D : ℝ := ∫ τ in Ioo 0 a, Real.exp (q * ω * τ) / m τ ^ q
  have hD_eq : D = Iq ^ q :=
    (expWeightedLpNorm_one_div_rpow_eq_integral (ω := ω) hq0 hm_cont hm_pos).symm
  have hD_pos : 0 < D := hD_eq ▸ Real.rpow_pos_of_pos hIq_pos q
  have hpt : ∀ s ∈ Ioo 0 a,
      (Real.exp (-(ω * s)) * ‖deriv (optimalHolderCutoff ω q a m) s * m s‖) ^ p =
        (Real.exp (q * ω * s) / m s ^ q) / D ^ p := by
    intro s hs
    have hms : 0 < m s := hm_pos s (Ioo_subset_Icc_self hs)
    rw [hderiv s hs, Real.norm_eq_abs, abs_mul, abs_of_pos hms, abs_div, abs_neg,
      abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hms q)), abs_of_pos hD_pos]
    have hbase : Real.exp (-(ω * s)) * ((Real.exp (q * ω * s) / m s ^ q) / D * m s) =
        (Real.exp ((q - 1) * ω * s) * m s ^ (1 - q)) / D := by
      have hexp1 : Real.exp (-(ω * s)) * Real.exp (q * ω * s) = Real.exp ((q - 1) * ω * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm1 : (1 / m s ^ q) * m s = m s ^ (1 - q) := by
        rw [one_div, ← Real.rpow_neg hms.le]
        conv_lhs => rhs; rw [← Real.rpow_one (m s)]
        rw [← Real.rpow_add hms, neg_add_eq_sub]
      calc Real.exp (-(ω * s)) * ((Real.exp (q * ω * s) / m s ^ q) / D * m s)
          = (Real.exp (-(ω * s)) * Real.exp (q * ω * s)) * ((1 / m s ^ q) * m s) / D := by ring
        _ = (Real.exp ((q - 1) * ω * s) * m s ^ (1 - q)) / D := by rw [hexp1, hm1]
    rw [hbase, Real.div_rpow (by positivity) hD_pos.le,
      Real.mul_rpow (Real.exp_nonneg _) (Real.rpow_nonneg hms.le _),
      ← Real.exp_mul, ← Real.rpow_mul hms.le,
      show (q - 1) * ω * s * p = q * ω * s by calc
        _ = ((q - 1) * p) * ω * s := by ring
        _ = q * ω * s := by rw [hqp],
      show (1 - q) * p = -q by linarith, Real.rpow_neg hms.le, ← div_eq_mul_inv]
  have hint_eq : ∫ s in Ioo 0 a,
      (Real.exp (-(ω * s)) * ‖deriv (optimalHolderCutoff ω q a m) s * m s‖) ^ p = D / D ^ p := by
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]; dsimp only [D]; rw [integral_div]
  rw [expWeightedLpNorm_eq_integral_rpow hp0 (memLp_exp_deriv_mul (ω := ω) ha hm_cont hK_lip),
    hint_eq, hD_eq, ← Real.rpow_mul hIq_pos.le, ← Real.rpow_sub hIq_pos, ← Real.rpow_mul hIq_pos.le,
    show (q - q * p) * (1 / p) = -1 by field_simp [hp0.ne']; linarith,
    Real.rpow_neg_one, one_div]

private lemma semigroup_norm_le_of_duhamelNorm_strict
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : StronglyContinuousSemigroup B) {ω p q a b t : ℝ} (hp : 1 < p)
    (hq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) (ht : a + b < t)
    (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hm_bound : ∀ s ≥ 0, ‖S.realOperator s‖ ≤ m s) :
    ‖S.realOperator t‖ ≤ duhamelNorm S ω p * Real.exp (ω * t) /
      (expWeightedLpNorm (-ω) q (Ioo 0 a) (fun s ↦ 1 / m s) *
        expWeightedLpNorm (-ω) p (Ioo 0 b) (fun s ↦ 1 / m s)) := by
  have hm_a : ContinuousOn m (Icc 0 a) := hm_cont.mono Icc_subset_Ici_self
  have hm_b : ContinuousOn m (Icc 0 b) := hm_cont.mono Icc_subset_Ici_self
  have hm_pos_a : ∀ x ∈ Icc 0 a, 0 < m x := fun x hx ↦ hm_pos x hx.1
  have hm_pos_b : ∀ x ∈ Icc 0 b, 0 < m x := fun x hx ↦ hm_pos x hx.1
  obtain ⟨⟨K₁, hK₁⟩, _⟩ :=
    lipschitzWith_optimalHolderCutoff_and_deriv (ω := ω) ha hq.symm.pos hm_a hm_pos_a
  obtain ⟨⟨K₂, hK₂⟩, _⟩ :=
    lipschitzWith_optimalHolderCutoff_and_deriv (ω := ω) (q := p) hb (by linarith) hm_b hm_pos_b
  have hcut := exp_neg_mul_norm_realOperator_le_of_cutoffs S hp hq ha hb ht hK hm_cont hm_bound
    hK₁ (fun _ hs ↦ optimalHolderCutoff_eq_one_of_nonpos _ _ _ _ hs)
    (fun _ hs ↦ optimalHolderCutoff_eq_zero_of_ge (ω := ω) ha hq.symm.pos hm_a hm_pos_a hs)
    hK₂ (fun _ hs ↦ optimalHolderCutoff_eq_one_of_nonpos _ _ _ _ hs)
    (fun _ hs ↦
      optimalHolderCutoff_eq_zero_of_ge (ω := ω) (q := p) hb (by linarith) hm_b hm_pos_b hs)
  rw [expWeightedLpNorm_deriv_optimalHolderCutoff_mul (ω := ω) hp hq ha hm_a hm_pos_a,
    expWeightedLpNorm_deriv_optimalHolderCutoff_mul (ω := ω) hq.symm.lt hq.symm hb hm_b hm_pos_b]
    at hcut
  have hmul := mul_le_mul_of_nonneg_left hcut (Real.exp_nonneg (ω * t))
  rw [show Real.exp (ω * t) * (Real.exp (-(ω * t)) * ‖S.realOperator t‖) = ‖S.realOperator t‖ by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]] at hmul
  exact hmul.trans_eq (by ring)

private lemma continuousAt_expWeightedLpNorm_one_div {ω r x₀ : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀)
    {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0)) (hm_pos : ∀ s ≥ 0, 0 < m s) :
    ContinuousAt (fun x : ℝ ↦ expWeightedLpNorm (-ω) r (Ioo 0 x) (fun s ↦ 1 / m s)) x₀ := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (r * ω * s) / m (max s 0) ^ r
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      ((hm_cont.comp_continuous (continuous_id.max continuous_const)
        fun s ↦ le_max_right s 0).rpow_const fun s ↦ Or.inl (hm_pos _ (le_max_right s 0)).ne')
      fun s ↦ (Real.rpow_pos_of_pos (hm_pos _ (le_max_right s 0)) r).ne'
  let G : ℝ → ℝ := fun x ↦ (∫ s in (0 : ℝ)..x, g s) ^ (1 / r)
  have hG_eq : ∀ x > 0, expWeightedLpNorm (-ω) r (Ioo 0 x) (fun s ↦ 1 / m s) = G x := by
    intro x hx
    have hm_x : ContinuousOn m (Icc 0 x) := hm_cont.mono Icc_subset_Ici_self
    have hm_pos_x : ∀ s ∈ Icc 0 x, 0 < m s := fun s hs ↦ hm_pos s hs.1
    have hint_eq : ∫ s in Ioo 0 x, Real.exp (r * ω * s) / m s ^ r = ∫ s in (0 : ℝ)..x, g s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hx.le] at hs; simp [g, max_eq_left hs.1]
    have hpow := expWeightedLpNorm_one_div_rpow_eq_integral (ω := ω) hr hm_x hm_pos_x
    rw [hint_eq] at hpow
    calc expWeightedLpNorm (-ω) r (Ioo 0 x) (fun s ↦ 1 / m s)
        = (expWeightedLpNorm (-ω) r (Ioo 0 x) (fun s ↦ 1 / m s) ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (expWeightedLpNorm_nonneg _ _ _ _),
            mul_one_div_cancel hr.ne', Real.rpow_one]
      _ = G x := by rw [hpow]
  have hInt_nn : 0 ≤ ∫ s in (0 : ℝ)..x₀, g s := by
    rw [intervalIntegral.integral_of_le hx₀.le]
    exact integral_nonneg fun s ↦ div_nonneg (Real.exp_nonneg _)
      (Real.rpow_nonneg (hm_pos _ (le_max_right s 0)).le _)
  have hInt_pos : 0 < ∫ s in (0 : ℝ)..x₀, g s := by
    have hpos0 := expWeightedLpNorm_one_div_pos (ω := ω) hx₀ hr
      (hm_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hm_pos s hs.1)
    rw [hG_eq x₀ hx₀] at hpos0
    by_contra hle
    exact hpos0.ne' ((Real.rpow_eq_zero_iff_of_nonneg hInt_nn).mpr
      ⟨le_antisymm (not_lt.mp hle) hInt_nn, by positivity⟩)
  exact ((intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b)
    0).continuousAt.rpow_const (Or.inl hInt_pos.ne')).congr
    (by filter_upwards [Ioi_mem_nhds hx₀] with x hx using (hG_eq x hx).symm)

/-- **Theorem `\ref{thBanach}`** (`\eqref{int.4aaa}`): for $\omega \in \mathbb{R}$, $1 < p$,
$1/p + 1/q = 1$, $K_{\omega,p} < \infty$, and continuous positive $m : [0, \infty) \to (0, \infty)$
with $\|S(s)\| \le m(s)$, for all $t, a, b > 0$ with $t \ge a + b$,
$\|S(t)\| \le \frac{K_{\omega,p} e^{\omega t}}{\|1/m\|_{e^{-\omega \cdot} L^q(0,a)}
\|1/m\|_{e^{-\omega \cdot} L^p(0,b)}}$. -/
theorem semigroup_norm_le_of_duhamelNorm
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : StronglyContinuousSemigroup B) {ω p q a b t : ℝ} (hp : 1 < p)
    (hq : p.HolderConjugate q) (ha : 0 < a) (hb : 0 < b) (ht : a + b ≤ t)
    (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (hm_pos : ∀ s ≥ 0, 0 < m s) (hm_bound : ∀ s ≥ 0, ‖S.realOperator s‖ ≤ m s) :
    ‖S.realOperator t‖ ≤
      duhamelNorm S ω p * Real.exp (ω * t) /
        (expWeightedLpNorm (-ω) q (Ioo 0 a) (fun s ↦ 1 / m s) *
          expWeightedLpNorm (-ω) p (Ioo 0 b) (fun s ↦ 1 / m s)) := by
  let c : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    dsimp only [c]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hc_lt : ∀ n : ℕ, c n < 1 := fun n ↦ by
    dsimp only [c]; linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    simpa [c] using tendsto_const_nhds.sub (tendsto_one_div_nat_add 2)
  let denom : ℝ → ℝ → ℝ := fun x y ↦
    expWeightedLpNorm (-ω) q (Ioo 0 x) (fun s ↦ 1 / m s) *
      expWeightedLpNorm (-ω) p (Ioo 0 y) (fun s ↦ 1 / m s)
  have hdenom_tendsto : Tendsto (fun n : ℕ ↦ denom (c n * a) (c n * b)) atTop (𝓝 (denom a b)) :=
    ((continuousAt_expWeightedLpNorm_one_div hq.symm.pos ha hm_cont hm_pos).tendsto.comp
      (by simpa using hc_tendsto.mul_const a)).mul
      ((continuousAt_expWeightedLpNorm_one_div (by linarith) hb hm_cont hm_pos).tendsto.comp
        (by simpa using hc_tendsto.mul_const b))
  have hdenom_pos : 0 < denom a b :=
    mul_pos (expWeightedLpNorm_one_div_pos (ω := ω) ha hq.symm.pos
        (hm_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hm_pos s hs.1))
      (expWeightedLpNorm_one_div_pos (ω := ω) hb (by linarith)
        (hm_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hm_pos s hs.1))
  exact ge_of_tendsto' (tendsto_const_nhds.div hdenom_tendsto hdenom_pos.ne') fun n ↦
    semigroup_norm_le_of_duhamelNorm_strict S hp hq
      (mul_pos (hc_pos n) ha) (mul_pos (hc_pos n) hb) (by nlinarith [hc_lt n])
      hK hm_cont hm_pos hm_bound

end OptimalHolderCutoff

/-! ### Section 3: Theorem of Latushkin and Yurov -/

section LatushkinYurov

private lemma integral_Ioo_exp_neg_mul {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫ s in Ioo 0 a, Real.exp (-(α * s)) = (1 - Real.exp (-(α * a))) / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le]
  have h1 : ∀ s : ℝ, HasDerivAt (fun x ↦ -Real.exp (-(α * x)) / α) (Real.exp (-(α * s))) s := by
    intro s
    have hd : HasDerivAt (fun x ↦ -(α * x)) (-α) s :=
      (by simpa using (hasDerivAt_id s).const_mul α : HasDerivAt (fun x : ℝ ↦ α * x) α s).neg
    convert (((Real.hasDerivAt_exp (-(α * s))).comp s hd).div_const (-α)).congr_deriv ?_ using 1
    · ext x; dsimp only [Function.comp_apply]; ring
    · field_simp [hα.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h1 s)
    (Continuous.intervalIntegrable (by fun_prop) 0 a)]
  simp only [mul_zero, neg_zero, Real.exp_zero]; ring

private lemma expWeightedLpNorm_one_div_mul_exp_eq {ω r α L a : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hα : 0 < α) (ha : 0 < a) :
    expWeightedLpNorm (-ω) r (Ioo 0 a) (fun s ↦ 1 / (L * Real.exp ((ω + α) * s))) =
      L⁻¹ * ((1 - Real.exp (-(r * α * a))) / (r * α)) ^ (1 / r) := by
  let m : ℝ → ℝ := fun s ↦ L * Real.exp ((ω + α) * s)
  have hm_cont : ContinuousOn m (Icc 0 a) := by fun_prop
  have hm_pos : ∀ s ∈ Icc 0 a, 0 < m s := fun s _ ↦ mul_pos hL (Real.exp_pos _)
  have hrα : 0 < r * α := mul_pos hr hα
  have hpow := expWeightedLpNorm_one_div_rpow_eq_integral (ω := ω) hr hm_cont hm_pos
  have hint : ∫ s in Ioo 0 a, Real.exp (r * ω * s) / m s ^ r =
      L ^ (-r) * ((1 - Real.exp (-(r * α * a))) / (r * α)) := by
    have heq : (fun s ↦ Real.exp (r * ω * s) / m s ^ r) =
        fun s ↦ L ^ (-r) * Real.exp (-(r * α * s)) := by
      ext s; dsimp only [m]
      rw [Real.mul_rpow hL.le (Real.exp_nonneg _), ← Real.exp_mul, Real.rpow_neg hL.le,
        div_mul_eq_div_div_swap,
        show Real.exp (r * ω * s) / Real.exp ((ω + α) * s * r) = Real.exp (-(r * α * s)) by
          rw [← Real.exp_sub]; congr 1; ring, div_eq_mul_inv, mul_comm]
    rw [heq, integral_const_mul, integral_Ioo_exp_neg_mul hrα ha]
  rw [hint] at hpow
  calc expWeightedLpNorm (-ω) r (Ioo 0 a) (fun s ↦ 1 / m s)
      = (expWeightedLpNorm (-ω) r (Ioo 0 a) (fun s ↦ 1 / m s) ^ r) ^ (1 / r) := by
        rw [← Real.rpow_mul (expWeightedLpNorm_nonneg _ _ _ _),
          mul_one_div_cancel hr.ne', Real.rpow_one]
    _ = (L ^ (-r) * ((1 - Real.exp (-(r * α * a))) / (r * α))) ^ (1 / r) := by rw [hpow]
    _ = L⁻¹ * ((1 - Real.exp (-(r * α * a))) / (r * α)) ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hL.le _)
            (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hrα.le),
          ← Real.rpow_mul hL.le, neg_mul, mul_one_div_cancel hr.ne', Real.rpow_neg_one]

/-- **Theorem of Latushkin and Yurov** (Section 2.2): if $\omega < \lambda$, $1 < p$,
$1/p + 1/q = 1$, $\|S(t)\| \le L e^{\lambda t}$ for all $t \ge 0$, and $K_{\omega,p} < \infty$,
then $\|S(t)\| \le M e^{\omega t}$ for all $t \ge 0$ with
$M = L \bigl(1 + 4 p^{-1/p} q^{-1/q} L K_{\omega,p} (\lambda - \omega)\bigr)$. -/
theorem semigroup_norm_le_exp_of_duhamelNorm
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : StronglyContinuousSemigroup B) {ω lam p q L : ℝ} (hp : 1 < p)
    (hq : p.HolderConjugate q) (hω : ω < lam) (hL : 0 < L)
    (hm_bound : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ L * Real.exp (lam * t))
    (hK : duhamelENorm S ω p ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t‖ ≤
      L * (1 + 4 * p ^ (-(1 / p)) * q ^ (-(1 / q)) * L * duhamelNorm S ω p * (lam - ω)) *
        Real.exp (ω * t) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hq.symm.pos
  have hα : 0 < lam - ω := sub_pos.mpr hω
  have hconj : 1 / p + 1 / q = 1 := by simpa only [one_div] using hq.inv_add_inv_eq_one
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · rw [show S.realOperator t = 0 from Subsingleton.elim _ _, norm_zero]
    have := duhamelNorm_nonneg S ω p
    have := Real.rpow_nonneg hp0.le (-(1 / p)); have := Real.rpow_nonneg hq0.le (-(1 / q))
    positivity
  · have hK_pos : 0 < duhamelNorm S ω p := duhamelNorm_pos (by linarith) hK
    let η : ℝ := 4 * p ^ (-(1 / p)) * q ^ (-(1 / q)) * L * duhamelNorm S ω p * (lam - ω)
    have hη_pos : 0 < η := by
      have := Real.rpow_pos_of_pos hp0 (-(1 / p)); have := Real.rpow_pos_of_pos hq0 (-(1 / q))
      dsimp only [η]; positivity
    let a : ℝ := Real.log (1 + η) / (q * (lam - ω))
    let b : ℝ := Real.log (1 + η) / (p * (lam - ω))
    have hlog_pos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
    have ha : 0 < a := div_pos hlog_pos (mul_pos hq0 hα)
    have hb : 0 < b := div_pos hlog_pos (mul_pos hp0 hα)
    have hab : a + b = Real.log (1 + η) / (lam - ω) := by
      have h2 := congrArg (fun x ↦ x * (p * q)) hconj; field_simp at h2
      dsimp only [a, b]; field_simp [hp0.ne', hq0.ne', hα.ne']; nlinarith
    rcases le_or_gt t (a + b) with hle | hgt
    · have hmul_le : (lam - ω) * t ≤ Real.log (1 + η) := (le_div_iff₀' hα).mp (hab ▸ hle)
      calc ‖S.realOperator t‖
          ≤ L * Real.exp (lam * t) := hm_bound t ht
        _ = L * Real.exp ((lam - ω) * t) * Real.exp (ω * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ L * Real.exp (Real.log (1 + η)) * Real.exp (ω * t) := by gcongr
        _ = L * (1 + η) * Real.exp (ω * t) := by rw [Real.exp_log (by linarith)]
    · have hm_eq : (fun s : ℝ ↦ 1 / (L * Real.exp (lam * s))) =
          fun s ↦ 1 / (L * Real.exp ((ω + (lam - ω)) * s)) := by ext s; ring_nf
      have hban := semigroup_norm_le_of_duhamelNorm S hp hq ha hb hgt.le hK
        (by fun_prop) (fun s _ ↦ mul_pos hL (Real.exp_pos _)) hm_bound
      have h1η_pos : 0 < 1 + η := by linarith
      rw [hm_eq, expWeightedLpNorm_one_div_mul_exp_eq hq0 hL hα ha,
        expWeightedLpNorm_one_div_mul_exp_eq hp0 hL hα hb,
        show q * (lam - ω) * a = Real.log (1 + η) by dsimp only [a]; field_simp [hq0.ne', hα.ne'],
        show p * (lam - ω) * b = Real.log (1 + η) by dsimp only [b]; field_simp [hp0.ne', hα.ne'],
        show 1 - Real.exp (-Real.log (1 + η)) = η / (1 + η) by
          rw [Real.exp_neg, Real.exp_log h1η_pos]; field_simp [h1η_pos.ne']; ring] at hban
      have hfac : ∀ {r : ℝ}, 0 < r → ((η / (1 + η)) / (r * (lam - ω))) ^ (1 / r) =
          (η / ((1 + η) * (lam - ω))) ^ (1 / r) * r ^ (-(1 / r)) := fun {r} hr ↦ by
        rw [show (η / (1 + η)) / (r * (lam - ω)) = (η / ((1 + η) * (lam - ω))) * r⁻¹ by
              field_simp [hr.ne', hα.ne', h1η_pos.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hr.le),
          ← Real.rpow_neg_one, ← Real.rpow_mul hr.le, neg_one_mul]
      rw [hfac hq0, hfac hp0, show (L⁻¹ * ((η / ((1 + η) * (lam - ω))) ^ (1 / q) *
            q ^ (-(1 / q)))) * (L⁻¹ * ((η / ((1 + η) * (lam - ω))) ^ (1 / p) * p ^ (-(1 / p)))) =
          L⁻¹ * L⁻¹ * ((η / ((1 + η) * (lam - ω))) ^ (1 / q) *
            (η / ((1 + η) * (lam - ω))) ^ (1 / p)) * p ^ (-(1 / p)) * q ^ (-(1 / q)) by ring,
        ← Real.rpow_add (by positivity), add_comm (1 / q) (1 / p), hconj, Real.rpow_one] at hban
      have hgm : p ^ (1 / p) * q ^ (1 / q) ≤ 2 := by
        have h := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / p)
          (by positivity : 0 ≤ 1 / q) hp0.le hq0.le hconj
        rw [one_div_mul_cancel hp0.ne', one_div_mul_cancel hq0.ne'] at h; linarith
      have hgm_sq :
          1 ≤ 4 * p ^ (-(1 / p)) * q ^ (-(1 / q)) * (p ^ (-(1 / p)) * q ^ (-(1 / q))) := by
        have hsq : (p ^ (1 / p) * q ^ (1 / q)) ^ 2 ≤ 2 ^ 2 := by gcongr
        rw [Real.rpow_neg hp0.le, Real.rpow_neg hq0.le,
          show 4 * (p ^ (1 / p))⁻¹ * (q ^ (1 / q))⁻¹ * ((p ^ (1 / p))⁻¹ * (q ^ (1 / q))⁻¹) =
            4 / (p ^ (1 / p) * q ^ (1 / q)) ^ 2 by ring,
          le_div_iff₀ (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hp0 _)
            (Real.rpow_pos_of_pos hq0 _)))]
        linarith
      refine hban.trans ?_
      have := Real.rpow_pos_of_pos hp0 (-(1 / p)); have := Real.rpow_pos_of_pos hq0 (-(1 / q))
      rw [div_le_iff₀ (by positivity),
        show L * (1 + η) * Real.exp (ω * t) *
            (L⁻¹ * L⁻¹ * (η / ((1 + η) * (lam - ω))) * p ^ (-(1 / p)) * q ^ (-(1 / q))) =
          duhamelNorm S ω p * Real.exp (ω * t) *
            (4 * p ^ (-(1 / p)) * q ^ (-(1 / q)) * (p ^ (-(1 / p)) * q ^ (-(1 / q)))) by
          dsimp only [η]; field_simp [hL.ne', h1η_pos.ne', hα.ne']]
      exact le_mul_of_one_le_right (mul_nonneg hK_pos.le (Real.exp_nonneg _)) hgm_sq

end LatushkinYurov

end Papers.arxiv_2303_09320

end
