module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Weakly Singular $L^q$-Weighted Grönwall Inequality and Shifted Beta–Hölder Composition

This module develops the extended-real weighted weakly singular Volterra operator, its shifted
Tonelli–Hölder–Beta composition estimates, $L^{q/(q-1)}$ boundedness via Young's convolution
inequality, and the Lin–Yong $L^q$-weighted weakly singular Grönwall inequality used in
`arXiv:2306.11131v1` (formalized in Lean under standard Lean axioms).

## Main declarations

* `ennrealSingularWeightOp`: extended-real weighted weakly singular Volterra operator
  $\int_0^t \frac{L(s)}{(t - s)^{1 - \alpha}} f(s)\,ds$, with unfolding and algebraic API
  (`ennrealSingularWeightOp_def`, `ennrealSingularWeightOp_of_nonpos`,
  `ennrealSingularWeightOp_zero`, `ennrealSingularWeightOp_zero_right`,
  `ennrealSingularWeightOp_mono_ae`, `ennrealSingularWeightOp_mono`,
  `ennrealSingularWeightOp_add`, `ennrealSingularWeightOp_finset_sum`,
  `ennrealSingularWeightOp_const_mul`, `ennrealSingularWeightOp_indicator_Ioo_left`,
  `ennrealSingularWeightOp_indicator_Ioo_right`, `aemeasurable_ennrealSingularWeightOp`,
  `ofReal_setIntegral_eq_ennrealSingularWeightOp`).
* `ennrealSingularWeightOp_comp_shift_le`: shifted Beta–Hölder composition estimate
  bounding $J_\alpha(s \mapsto J_\gamma f (s - a))(t)$ by
  $C \cdot J_{\alpha + \gamma - 1/q} f(t - a)$ uniformly in $a \ge 0$, $f$, and $t \in [0, T]$.
* `ennrealSingularWeightOp_mono_exponent_le` and
  `ennrealSingularWeightOp_comp_shift_same_le`: exponent-downgrade inequality on
  $[0, T]$ and same-exponent shifted composition bound.
* `integrableOn_and_memLp_singularWeight`: $L^1(0, T)$ integrability of $L \cdot g$,
  almost-everywhere integrability of $s \mapsto L(s) g(s) / (t - s)^{1 - \beta}$ on $(0, t)$, and
  $L^{q/(q-1)}(0, T)$ membership of the singular Volterra integral.
* `exists_uniform_weakly_singular_lq_gronwall` and
  `weakly_singular_lq_gronwall`: uniform-constant and pointwise-existential forms of
  the $L^q$-weighted weakly singular Grönwall inequality on $[0, T]$.

## Source correspondence

* `\label{lemma1}` (`main.tex`, Lemma 1.1 of `arXiv:2306.11131v1`,
  citing Lin–Yong): `weakly_singular_lq_gronwall` and the uniform-constant strengthening
  `exists_uniform_weakly_singular_lq_gronwall`, together with the $L^{q/(q-1)}$ kernel regularity
  lemma `integrableOn_and_memLp_singularWeight`.
* `\label{sey}` and `\label{2c}` (`main.tex`, Section 3 Step 2):
  `ennrealSingularWeightOp_comp_shift_le`, `ennrealSingularWeightOp_mono_exponent_le`, and
  `ennrealSingularWeightOp_comp_shift_same_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_11131

open MeasureTheory

open Filter Set Topology
open scoped BigOperators ENNReal

/-! ### Section 1: Extended-real weighted singular Volterra operator and basic API -/

section OperatorAPI

/-- Extended-real Volterra integral operator with weight `L` and weakly singular kernel
`(t - s) ^ (-(1 - α))` integrated over `(0, t)`. -/
noncomputable def ennrealSingularWeightOp (α : ℝ) (L : ℝ → ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo 0 t, ENNReal.ofReal (L s / (t - s) ^ (1 - α)) * f s

lemma ennrealSingularWeightOp_def (α : ℝ) (L : ℝ → ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ennrealSingularWeightOp α L f t =
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (L s / (t - s) ^ (1 - α)) * f s := by
  rfl

/-- For nonpositive `t`, the integration domain `(0, t)` is empty, so
`ennrealSingularWeightOp α L f t = 0`. -/
lemma ennrealSingularWeightOp_of_nonpos {α : ℝ} {L : ℝ → ℝ} {f : ℝ → ℝ≥0∞} {t : ℝ} (ht : t ≤ 0) :
    ennrealSingularWeightOp α L f t = 0 := by
  rw [ennrealSingularWeightOp_def, Ioo_eq_empty_of_le ht, Measure.restrict_empty,
    lintegral_zero_measure]

@[simp, grind =]
lemma ennrealSingularWeightOp_zero (α : ℝ) (L : ℝ → ℝ) (f : ℝ → ℝ≥0∞) :
    ennrealSingularWeightOp α L f 0 = 0 :=
  ennrealSingularWeightOp_of_nonpos le_rfl

@[simp, grind =]
lemma ennrealSingularWeightOp_zero_right (α : ℝ) (L : ℝ → ℝ) (t : ℝ) :
    ennrealSingularWeightOp α L 0 t = 0 := by
  simp [ennrealSingularWeightOp_def]

/-- Almost-everywhere monotonicity of `ennrealSingularWeightOp` on `(0, t)`. -/
lemma ennrealSingularWeightOp_mono_ae {α : ℝ} {L : ℝ → ℝ} {f g : ℝ → ℝ≥0∞} {t : ℝ}
    (hfg : ∀ᵐ s ∂volume.restrict (Ioo 0 t), f s ≤ g s) :
    ennrealSingularWeightOp α L f t ≤ ennrealSingularWeightOp α L g t := by
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def]
  exact lintegral_mono_ae (hfg.mono fun _ hs ↦ mul_le_mul_right hs _)

/-- Pointwise monotonicity of `ennrealSingularWeightOp` in the input function. -/
lemma ennrealSingularWeightOp_mono {α : ℝ} {L : ℝ → ℝ} {f g : ℝ → ℝ≥0∞} {t : ℝ}
    (hfg : ∀ s, f s ≤ g s) :
    ennrealSingularWeightOp α L f t ≤ ennrealSingularWeightOp α L g t :=
  ennrealSingularWeightOp_mono_ae (ae_of_all _ hfg)

/-- Additivity of `ennrealSingularWeightOp` when `L` and the left summand `f` are a.e. measurable
on `(0, t)`. -/
lemma ennrealSingularWeightOp_add {α : ℝ} {L : ℝ → ℝ} {f g : ℝ → ℝ≥0∞} {t : ℝ}
    (hL : AEMeasurable L (volume.restrict (Ioo 0 t)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 t))) :
    ennrealSingularWeightOp α L (fun s ↦ f s + g s) t =
      ennrealSingularWeightOp α L f t + ennrealSingularWeightOp α L g t := by
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def, ennrealSingularWeightOp_def]
  have hk : Measurable fun s : ℝ ↦ (t - s) ^ (1 - α) :=
    (measurable_const.sub measurable_id).pow_const _
  simp_rw [mul_add]
  exact lintegral_add_left' (((hL.div hk.aemeasurable).ennreal_ofReal).mul hf) _

/-- Finite-sum linearity of `ennrealSingularWeightOp` when `L` and each summand are a.e. measurable
on `(0, t)`. -/
lemma ennrealSingularWeightOp_finset_sum {ι : Type*} {α : ℝ} {L : ℝ → ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ≥0∞) {t : ℝ}
    (hL : AEMeasurable L (volume.restrict (Ioo 0 t)))
    (hf : ∀ i ∈ s, AEMeasurable (f i) (volume.restrict (Ioo 0 t))) :
    ennrealSingularWeightOp α L (fun u ↦ ∑ i ∈ s, f i u) t =
      ∑ i ∈ s, ennrealSingularWeightOp α L (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ennrealSingularWeightOp_def]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [ennrealSingularWeightOp_add hL (hf i (Finset.mem_insert_self i s)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Pulling a finite extended-real scalar out of `ennrealSingularWeightOp`. -/
lemma ennrealSingularWeightOp_const_mul {α : ℝ} {L : ℝ → ℝ} {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (t : ℝ) :
    ennrealSingularWeightOp α L (fun s ↦ c * f s) t = c * ennrealSingularWeightOp α L f t := by
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def]
  simp_rw [mul_left_comm _ c]
  exact lintegral_const_mul' c _ hc

/-- Restricting the weight `L` to `(0, T)` leaves `ennrealSingularWeightOp` unchanged for
`t ≤ T`. -/
lemma ennrealSingularWeightOp_indicator_Ioo_left {α T t : ℝ} (ht : t ≤ T)
    (L : ℝ → ℝ) (f : ℝ → ℝ≥0∞) :
    ennrealSingularWeightOp α ((Ioo 0 T).indicator L) f t = ennrealSingularWeightOp α L f t := by
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht⟩
  rw [indicator_of_mem hsT]

/-- Restricting the input `f` to `(0, T)` leaves `ennrealSingularWeightOp` unchanged for `t ≤ T`. -/
lemma ennrealSingularWeightOp_indicator_Ioo_right {α T t : ℝ} (ht : t ≤ T)
    (L : ℝ → ℝ) (f : ℝ → ℝ≥0∞) :
    ennrealSingularWeightOp α L ((Ioo 0 T).indicator f) t = ennrealSingularWeightOp α L f t := by
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht⟩
  rw [indicator_of_mem hsT]

/-- Global a.e. measurability of `ennrealSingularWeightOp α L f` when `L` and `f` are a.e.
measurable with respect to Lebesgue measure on `ℝ`. -/
theorem aemeasurable_ennrealSingularWeightOp {α : ℝ} {L : ℝ → ℝ} {f : ℝ → ℝ≥0∞}
    (hL : AEMeasurable L volume) (hf : AEMeasurable f volume) :
    AEMeasurable (ennrealSingularWeightOp α L f) volume := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  have hk : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (1 - α) :=
    (measurable_fst.sub measurable_snd).pow_const _
  let G : ℝ × ℝ → ℝ≥0∞ :=
    S.indicator fun p ↦ ENNReal.ofReal (L p.2 / (p.1 - p.2) ^ (1 - α)) * f p.2
  have hG : AEMeasurable G (volume.prod volume) :=
    (((hL.comp_snd.div hk.aemeasurable).ennreal_ofReal).mul hf.comp_snd).indicator hS
  have hEq : ennrealSingularWeightOp α L f = fun t ↦ ∫⁻ s, G (t, s) ∂volume := by
    ext t
    rw [ennrealSingularWeightOp_def, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo 0 t
    · simp [G, S, hs, hs.1, hs.2]
    · have hnot : (t, s) ∉ S := fun h ↦ hs ⟨h.1, h.2⟩
      simp [G, hs, hnot]
  rw [hEq]
  exact hG.lintegral_prod_right'

/-- Identification of the Bochner singular Volterra integral with `ennrealSingularWeightOp` when
the integrand is integrable on `(0, t)` and `L`, `g` are nonnegative. -/
theorem ofReal_setIntegral_eq_ennrealSingularWeightOp {α t : ℝ} {L g : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s) (hg_nn : ∀ s, 0 ≤ g s)
    (hint : IntegrableOn (fun s ↦ L s * g s / (t - s) ^ (1 - α)) (Ioo 0 t) volume) :
    ENNReal.ofReal (∫ s in Ioo 0 t, L s * g s / (t - s) ^ (1 - α)) =
      ennrealSingularWeightOp α L (fun s ↦ ENNReal.ofReal (g s)) t := by
  rw [ofReal_integral_eq_lintegral_ofReal hint, ennrealSingularWeightOp_def]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 ≤ (t - s) ^ (1 - α) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
    rw [← div_mul_eq_mul_div, ENNReal.ofReal_mul (div_nonneg (hL_nn s) hts)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact div_nonneg (mul_nonneg (hL_nn s) (hg_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)

end OperatorAPI

/-! ### Section 2: Shifted Beta–Hölder composition and exponent monotonicity -/

section BetaHolderComposition

private lemma holderConjugate_div_sub_one {q : ℝ} (hq : 1 < q) :
    q.HolderConjugate (q / (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [Real.holderConjugate_iff]
  exact ⟨hq, by field_simp [hq0.ne', hq1.ne']; ring⟩

private lemma holderTriple_ofReal_conj {q : ℝ} (hq : 1 < q) :
    ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (q / (q - 1))) 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'0 : 0 < q / (q - 1) := div_pos hq0 hq1
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hq'0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hq'0.le), inv_one,
    show q⁻¹ + (q / (q - 1))⁻¹ = 1 by field_simp [hq0.ne', hq1.ne']; ring, ENNReal.ofReal_one]

/-- Shifted two-point Euler beta integral over `(u, t)` for `u < t` and positive parameters
`a, b > 0`. -/
private lemma setLIntegral_rpow_sub_mul_sub_rpow {u t a b : ℝ} (hut : u < t)
    (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ s in Ioo u t, ENNReal.ofReal ((t - s) ^ (b - 1) * (s - u) ^ (a - 1))) =
      ENNReal.ofReal ((t - u) ^ (a + b - 1) * ProbabilityTheory.beta a b) := by
  let d : ℝ := t - u
  have hd : 0 < d := sub_pos.mpr hut
  have hbeta_int : IntervalIntegrable (fun r : ℝ ↦ r ^ (a - 1) * (1 - r) ^ (b - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hscaled_int : IntervalIntegrable
      (fun x : ℝ ↦ (x * d⁻¹) ^ (a - 1) * (1 - x * d⁻¹) ^ (b - 1)) volume 0 d := by
    simpa [hd.ne'] using hbeta_int.comp_mul_right (c := d⁻¹)
  have hshift_int : IntervalIntegrable
      (fun s : ℝ ↦ ((s - u) * d⁻¹) ^ (a - 1) * (1 - (s - u) * d⁻¹) ^ (b - 1)) volume u t := by
    simpa [d] using hscaled_int.comp_sub_right u
  have hpoint : ∀ s ∈ Ioo u t,
      (t - s) ^ (b - 1) * (s - u) ^ (a - 1) =
        d ^ (a + b - 2) * (((s - u) * d⁻¹) ^ (a - 1) * (1 - (s - u) * d⁻¹) ^ (b - 1)) := by
    intro s hs
    have hsu : 0 < s - u := sub_pos.mpr hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have h1 : 1 - (s - u) * d⁻¹ = (t - s) * d⁻¹ := by dsimp [d]; field_simp [hd.ne']; ring
    rw [h1, Real.mul_rpow hsu.le (inv_nonneg.mpr hd.le),
      Real.mul_rpow hts.le (inv_nonneg.mpr hd.le), Real.inv_rpow hd.le, Real.inv_rpow hd.le,
      ← Real.rpow_neg hd.le, ← Real.rpow_neg hd.le]
    have hpow : d ^ (a + b - 2) * (d ^ (-(a - 1)) * d ^ (-(b - 1))) = 1 := by
      rw [← Real.rpow_add hd, ← Real.rpow_add hd,
        show a + b - 2 + (-(a - 1) + -(b - 1)) = 0 by ring, Real.rpow_zero]
    linear_combination -(((s - u) ^ (a - 1)) * ((t - s) ^ (b - 1))) * hpow
  have hIoo_int :
      IntegrableOn (fun s ↦ (t - s) ^ (b - 1) * (s - u) ^ (a - 1)) (Ioo u t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hut.le).mp
      (hshift_int.const_mul (d ^ (a + b - 2)))).congr_fun
      (fun s hs ↦ (hpoint s hs).symm) measurableSet_Ioo
  rw [← ofReal_integral_eq_lintegral_ofReal hIoo_int]
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hut.le]
    have hcomp1 : (∫ s in u..t, ((s - u) * d⁻¹) ^ (a - 1) * (1 - (s - u) * d⁻¹) ^ (b - 1)) =
        ∫ x in (0 : ℝ)..d, (x * d⁻¹) ^ (a - 1) * (1 - x * d⁻¹) ^ (b - 1) := by
      simpa only [sub_self, d] using intervalIntegral.integral_comp_sub_right (a := u) (b := t)
        (fun x : ℝ ↦ (x * d⁻¹) ^ (a - 1) * (1 - x * d⁻¹) ^ (b - 1)) u
    have hcomp2 : (∫ x in (0 : ℝ)..d, (x * d⁻¹) ^ (a - 1) * (1 - x * d⁻¹) ^ (b - 1)) =
        d * ProbabilityTheory.beta a b := by
      have hm := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := d) (c := d⁻¹)
        (fun r : ℝ ↦ r ^ (a - 1) * (1 - r) ^ (b - 1)) (inv_ne_zero hd.ne')
      simpa only [zero_mul, mul_inv_cancel₀ hd.ne', inv_inv, smul_eq_mul,
        TauCeti.integral_rpow_mul_one_sub_rpow ha hb] using hm
    rw [hcomp1, hcomp2, ← mul_assoc, ← Real.rpow_add_one hd.ne']
    congr 2; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)

/-- Pointwise Hölder–Beta estimate on the inner kernel integral over `Ioo u t ⊆ Ioo 0 T`. -/
private lemma inner_kernel_holder_beta_le {T α γ q u t : ℝ}
    (hq : 1 < q) (hα : 1 / q < α) (hγ : 1 / q < γ) (hut : u < t) (hsub : Ioo u t ⊆ Ioo 0 T)
    {L : ℝ → ℝ} (hL_nn : ∀ s, 0 ≤ L s)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    let q' := q / (q - 1)
    let C := (eLpNorm L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal *
      (ProbabilityTheory.beta (1 - (1 - γ) * q') (1 - (1 - α) * q')) ^ (1 / q')
    (∫⁻ s in Ioo u t, ENNReal.ofReal (L s) *
      ENNReal.ofReal ((t - s) ^ (-(1 - α)) * (s - u) ^ (-(1 - γ)))) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((t - u) ^ (-(1 - (α + γ - 1 / q)))) := by
  intro q' C
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'0 : 0 < q' := div_pos hq0 hq1
  have hpq : q.HolderConjugate q' := holderConjugate_div_sub_one hq
  let a_exp : ℝ := 1 - (1 - γ) * q'
  let b_exp : ℝ := 1 - (1 - α) * q'
  have ha_exp : 0 < a_exp := by
    have hγq : 1 < γ * q := (div_lt_iff₀ hq0).mp hγ
    have hlt : (1 - γ) * q' < 1 := by dsimp [q']; rw [← mul_div_assoc, div_lt_one hq1]; linarith
    linarith
  have hb_exp : 0 < b_exp := by
    have hαq : 1 < α * q := (div_lt_iff₀ hq0).mp hα
    have hlt : (1 - α) * q' < 1 := by dsimp [q']; rw [← mul_div_assoc, div_lt_one hq1]; linarith
    linarith
  have hbeta_nn : 0 ≤ ProbabilityTheory.beta a_exp b_exp :=
    div_nonneg (mul_nonneg (Real.Gamma_nonneg_of_nonneg ha_exp.le)
      (Real.Gamma_nonneg_of_nonneg hb_exp.le))
      (Real.Gamma_nonneg_of_nonneg (add_pos ha_exp hb_exp).le)
  have hC_nn : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hbeta_nn _)
  have hL_u : AEMeasurable L (volume.restrict (Ioo u t)) :=
    hL.aestronglyMeasurable.aemeasurable.mono_set hsub
  have hk_u : Measurable fun s : ℝ ↦ (t - s) ^ (-(1 - α)) * (s - u) ^ (-(1 - γ)) :=
    ((measurable_const.sub measurable_id).pow_const _).mul
      ((measurable_id.sub measurable_const).pow_const _)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume.restrict (Ioo u t)) hpq hL_u.ennreal_ofReal hk_u.ennreal_ofReal.aemeasurable
  let N_L : ℝ := (eLpNorm L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal
  have hLp_le : (∫⁻ s in Ioo u t, ENNReal.ofReal (L s) ^ q) ^ (1 / q) ≤ ENNReal.ofReal N_L := by
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    rw [ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hL.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_le_rpow ?_ (div_nonneg zero_le_one hq0.le)
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans_le
      (lintegral_mono_set hsub)
    rw [Real.eNorm_eq_ofReal (hL_nn s)]
  have hLq_eq : (∫⁻ s in Ioo u t,
      ENNReal.ofReal ((t - s) ^ (-(1 - α)) * (s - u) ^ (-(1 - γ))) ^ q') ^ (1 / q') =
      ENNReal.ofReal ((ProbabilityTheory.beta a_exp b_exp) ^ (1 / q') *
        (t - u) ^ (-(1 - (α + γ - 1 / q)))) := by
    have hcongr_q' : ∀ s ∈ Ioo u t,
        ENNReal.ofReal ((t - s) ^ (-(1 - α)) * (s - u) ^ (-(1 - γ))) ^ q' =
          ENNReal.ofReal ((t - s) ^ (b_exp - 1) * (s - u) ^ (a_exp - 1)) := by
      intro s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hsu : 0 < s - u := sub_pos.mpr hs.1
      rw [ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hsu.le _)) hq'0.le,
        Real.mul_rpow (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hsu.le _),
        ← Real.rpow_mul hts.le, ← Real.rpow_mul hsu.le]
      dsimp [a_exp, b_exp]; ring_nf
    have htu : 0 < t - u := sub_pos.mpr hut
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_q',
      setLIntegral_rpow_sub_mul_sub_rpow hut ha_exp hb_exp,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg htu.le _) hbeta_nn)
        (div_nonneg zero_le_one hq'0.le),
      Real.mul_rpow (Real.rpow_nonneg htu.le _) hbeta_nn, ← Real.rpow_mul htu.le, mul_comm]
    congr 3
    dsimp [a_exp, b_exp, q']; field_simp [hq0.ne', hq1.ne']; ring
  refine hholder.trans ?_
  calc
    (∫⁻ s in Ioo u t, ENNReal.ofReal (L s) ^ q) ^ (1 / q) *
        (∫⁻ s in Ioo u t,
          ENNReal.ofReal ((t - s) ^ (-(1 - α)) * (s - u) ^ (-(1 - γ))) ^ q') ^ (1 / q')
        ≤ ENNReal.ofReal N_L * ENNReal.ofReal ((ProbabilityTheory.beta a_exp b_exp) ^ (1 / q') *
            (t - u) ^ (-(1 - (α + γ - 1 / q)))) := by
      rw [← hLq_eq]; gcongr
    _ = ENNReal.ofReal C * ENNReal.ofReal ((t - u) ^ (-(1 - (α + γ - 1 / q)))) := by
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc, ENNReal.ofReal_mul hC_nn]

/-- **Shifted Beta–Hölder composition inequality for `ennrealSingularWeightOp`.**
For `1 < q`, `1 / q < α`, `1 / q < γ`, and nonnegative `L ∈ L^q(0, T)`, there exists a nonnegative
constant `C` depending only on `(T, α, γ, q, L)` such that for every shift `a ≥ 0`, every Lebesgue
a.e.-measurable `f : ℝ → ℝ≥0∞`, and every `t ∈ [0, T]`, composing the `α`-singular and `a`-shifted
`γ`-singular operators is bounded by `C` times the `(α + γ - 1 / q)`-singular operator at
`t - a`. -/
theorem ennrealSingularWeightOp_comp_shift_le {T α γ q : ℝ}
    (hq : 1 < q) (hα : 1 / q < α) (hγ : 1 / q < γ) {L : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    ∃ C ≥ 0, ∀ (a : ℝ), 0 ≤ a → ∀ (f : ℝ → ℝ≥0∞), AEMeasurable f volume →
      ∀ t ∈ Icc 0 T,
        ennrealSingularWeightOp α L (fun s ↦ ennrealSingularWeightOp γ L f (s - a)) t ≤
          ENNReal.ofReal C * ennrealSingularWeightOp (α + γ - 1 / q) L f (t - a) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let q' : ℝ := q / (q - 1)
  let a_exp : ℝ := 1 - (1 - γ) * q'
  let b_exp : ℝ := 1 - (1 - α) * q'
  have ha_exp : 0 < a_exp := by
    have hγq : 1 < γ * q := (div_lt_iff₀ hq0).mp hγ
    have hlt : (1 - γ) * q' < 1 := by dsimp [q']; rw [← mul_div_assoc, div_lt_one hq1]; linarith
    linarith
  have hb_exp : 0 < b_exp := by
    have hαq : 1 < α * q := (div_lt_iff₀ hq0).mp hα
    have hlt : (1 - α) * q' < 1 := by dsimp [q']; rw [← mul_div_assoc, div_lt_one hq1]; linarith
    linarith
  have hbeta_nn : 0 ≤ ProbabilityTheory.beta a_exp b_exp :=
    div_nonneg (mul_nonneg (Real.Gamma_nonneg_of_nonneg ha_exp.le)
      (Real.Gamma_nonneg_of_nonneg hb_exp.le))
      (Real.Gamma_nonneg_of_nonneg (add_pos ha_exp hb_exp).le)
  let C : ℝ := (eLpNorm L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal *
    (ProbabilityTheory.beta a_exp b_exp) ^ (1 / q')
  have hC_nn : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hbeta_nn _)
  refine ⟨C, hC_nn, fun a ha f hf t ht ↦ ?_⟩
  rcases le_or_gt (t - a) 0 with hta | hta
  · have hzero : ∀ s ∈ Ioo 0 t, ennrealSingularWeightOp γ L f (s - a) = 0 := fun s hs ↦
      ennrealSingularWeightOp_of_nonpos (by linarith [hs.2])
    rw [ennrealSingularWeightOp_def,
      setLIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ by rw [hzero s hs, mul_zero]),
      lintegral_zero]
    exact zero_le
  let μ₁ := volume.restrict (Ioo 0 t)
  let μ₂ := volume.restrict (Ioo 0 (t - a))
  have hL_meas : AEMeasurable L (volume.restrict (Ioo 0 T)) :=
    hL.aestronglyMeasurable.aemeasurable
  have hL₁ : AEMeasurable L μ₁ := hL_meas.mono_set (Ioo_subset_Ioo_right ht.2)
  have hL₂ : AEMeasurable L μ₂ := hL_meas.mono_set (Ioo_subset_Ioo_right (by linarith [ht.2]))
  let S_ind : Set (ℝ × ℝ) := {p | p.2 + a < p.1}
  have hS_meas : MeasurableSet S_ind :=
    (isOpen_lt (continuous_snd.add continuous_const) continuous_fst).measurableSet
  let F : ℝ → ℝ → ℝ≥0∞ := fun s τ ↦ S_ind.indicator
    (fun p ↦ ENNReal.ofReal (L p.1 / (t - p.1) ^ (1 - α)) *
      (ENNReal.ofReal (L p.2 / (p.1 - a - p.2) ^ (1 - γ)) * f p.2)) (s, τ)
  have hF_meas : AEMeasurable (Function.uncurry F) (μ₁.prod μ₂) := by
    have hk1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (1 - α) :=
      (measurable_const.sub measurable_fst).pow_const _
    have hk2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - a - p.2) ^ (1 - γ) :=
      ((measurable_fst.sub measurable_const).sub measurable_snd).pow_const _
    exact ((((hL₁.comp_fst.div hk1.aemeasurable).ennreal_ofReal).mul
      (((hL₂.comp_snd.div hk2.aemeasurable).ennreal_ofReal).mul
        hf.restrict.comp_snd))).indicator hS_meas
  have hLHS : ennrealSingularWeightOp α L (fun s ↦ ennrealSingularWeightOp γ L f (s - a)) t =
      ∫⁻ τ, ∫⁻ s, F s τ ∂μ₁ ∂μ₂ := by
    rw [ennrealSingularWeightOp_def, ← lintegral_lintegral_swap hF_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [ennrealSingularWeightOp_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hind : (fun τ ↦ F s τ) = (Iio (s - a)).indicator
        (fun τ ↦ ENNReal.ofReal (L s / (t - s) ^ (1 - α)) *
          (ENNReal.ofReal (L τ / (s - a - τ) ^ (1 - γ)) * f τ)) := by
      ext τ
      have hiff : τ + a < s ↔ τ < s - a := lt_sub_iff_add_lt.symm
      by_cases h : τ < s - a <;> simp [F, S_ind, h, hiff]
    rw [hind, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioo_inter_Iio,
      min_eq_right (sub_le_sub_right hs.2.le a)]
  rw [hLHS, ennrealSingularWeightOp_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
  have hsub_τ : Ioo (τ + a) t ⊆ Ioo 0 T :=
    fun s hs ↦ ⟨by linarith [hτ.1, hs.1, ha], hs.2.trans_le ht.2⟩
  have hL_τ : AEMeasurable L (volume.restrict (Ioo (τ + a) t)) := hL_meas.mono_set hsub_τ
  have hk_τ : Measurable fun s : ℝ ↦ (t - s) ^ (-(1 - α)) * (s - (τ + a)) ^ (-(1 - γ)) :=
    ((measurable_const.sub measurable_id).pow_const _).mul
      ((measurable_id.sub measurable_const).pow_const _)
  have hcongr : ∀ s ∈ Ioo 0 t, F s τ = (Ioi (τ + a)).indicator
      (fun s ↦ (ENNReal.ofReal (L s) *
          ENNReal.ofReal ((t - s) ^ (-(1 - α)) * (s - (τ + a)) ^ (-(1 - γ)))) *
        (ENNReal.ofReal (L τ) * f τ)) s := by
    intro s hs
    by_cases h : τ + a < s
    · simp only [F, S_ind, indicator, mem_ofPred_eq, mem_Ioi, h, ↓reduceIte]
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hsta : 0 < s - (τ + a) := sub_pos.mpr h
      rw [show s - a - τ = s - (τ + a) by ring, div_eq_mul_inv (L s), div_eq_mul_inv (L τ),
        ← Real.rpow_neg hts.le, ← Real.rpow_neg hsta.le,
        ENNReal.ofReal_mul (hL_nn s), ENNReal.ofReal_mul (hL_nn τ),
        ENNReal.ofReal_mul (Real.rpow_nonneg hts.le _)]
      ring
    · simp [F, S_ind, h]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_indicator measurableSet_Ioi,
    inter_comm, Ioo_inter_Ioi, max_eq_right (by linarith [hτ.1] : 0 ≤ τ + a),
    lintegral_mul_const'' _
      (f := fun s ↦ ENNReal.ofReal (L s) *
        ENNReal.ofReal ((t - s) ^ (-(1 - α)) * (s - (τ + a)) ^ (-(1 - γ))))
      (hL_τ.ennreal_ofReal.mul hk_τ.ennreal_ofReal.aemeasurable)]
  have hker_le := inner_kernel_holder_beta_le hq hα hγ (by linarith [hτ.2] : τ + a < t)
    hsub_τ hL_nn hL
  have htaτ : 0 < t - a - τ := sub_pos.mpr hτ.2
  rw [show t - (τ + a) = t - a - τ by ring] at hker_le
  rw [div_eq_mul_inv (L τ), ← Real.rpow_neg htaτ.le, ENNReal.ofReal_mul (hL_nn τ),
    show ENNReal.ofReal C * (ENNReal.ofReal (L τ) *
        ENNReal.ofReal ((t - a - τ) ^ (-(1 - (α + γ - 1 / q)))) * f τ) =
      (ENNReal.ofReal C * ENNReal.ofReal ((t - a - τ) ^ (-(1 - (α + γ - 1 / q))))) *
        (ENNReal.ofReal (L τ) * f τ) by ring]
  exact mul_le_mul_left hker_le _

/-- **Exponent-downgrade inequality for `ennrealSingularWeightOp`.**
When `α ≤ γ` and `t ≤ T`, increasing the kernel exponent from `α` to `γ` multiplies the operator
on `(0, t)` by at most `T ^ (γ - α)`. -/
theorem ennrealSingularWeightOp_mono_exponent_le {T α γ t : ℝ} (hαγ : α ≤ γ) (ht : t ≤ T)
    (L : ℝ → ℝ) (f : ℝ → ℝ≥0∞) :
    ennrealSingularWeightOp γ L f t ≤
      ENNReal.ofReal (T ^ (γ - α)) * ennrealSingularWeightOp α L f t := by
  rw [ennrealSingularWeightOp_def, ennrealSingularWeightOp_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have htsT : t - s ≤ T := by linarith [hs.1, ht]
  have hT_pos : 0 < T := lt_of_lt_of_le hts htsT
  rcases le_or_gt (L s) 0 with hLs | hLs
  · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hLs
      (Real.rpow_nonneg hts.le _)), zero_mul]
    exact zero_le
  · rw [← mul_assoc]
    refine mul_le_mul_left ?_ (f s)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hts.le, ← Real.rpow_neg hts.le,
      show -(1 - γ) = (γ - α) + -(1 - α) by ring, Real.rpow_add hts,
      mul_left_comm (T ^ (γ - α)), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hts.le htsT (sub_nonneg.mpr hαγ)) hLs.le)
      (Real.rpow_nonneg hts.le _)

/-- **Same-exponent shifted composition bound for `ennrealSingularWeightOp`.**
For `0 < T`, `ν ∈ (0, 1)`, `1 / ν < q`, and nonnegative `L ∈ L^q(0, T)`, there exists `C > 0`
depending only on `(T, ν, q, L)` such that composing `ennrealSingularWeightOp ν L` with an
`a`-shifted copy of itself is bounded on `[0, T]` by `C` times the `a`-shifted operator. -/
theorem ennrealSingularWeightOp_comp_shift_same_le {T ν q : ℝ}
    (hT : 0 < T) (hν : ν ∈ Ioo 0 1) (hq : 1 / ν < q) {L : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    ∃ C > 0, ∀ (a : ℝ), 0 ≤ a → ∀ (f : ℝ → ℝ≥0∞), AEMeasurable f volume →
      ∀ t ∈ Icc 0 T,
        ennrealSingularWeightOp ν L (fun s ↦ ennrealSingularWeightOp ν L f (s - a)) t ≤
          ENNReal.ofReal C * ennrealSingularWeightOp ν L f (t - a) := by
  have hq1 : 1 < q := (one_lt_one_div hν.1 hν.2).trans hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hνq : 1 / q < ν := by
    rw [div_lt_iff₀ hq0]
    exact ((div_lt_iff₀ hν.1).mp hq).trans_eq (mul_comm q ν)
  obtain ⟨C₀, hC₀_nn, hcomp⟩ := ennrealSingularWeightOp_comp_shift_le hq1 hνq hνq hL_nn hL
  let C : ℝ := C₀ * T ^ (ν - 1 / q) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ C₀ * T ^ (ν - 1 / q) := mul_nonneg hC₀_nn (Real.rpow_nonneg hT.le _)
    linarith
  refine ⟨C, hC_pos, fun a ha f hf t ht ↦ ?_⟩
  have hle1 := hcomp a ha f hf t ht
  have hle2 := ennrealSingularWeightOp_mono_exponent_le
    (T := T) (α := ν) (γ := ν + ν - 1 / q) (t := t - a) (by linarith) (by linarith [ht.2]) L f
  rw [show ν + ν - 1 / q - ν = ν - 1 / q by ring] at hle2
  refine hle1.trans ((mul_le_mul_right hle2 _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀_nn]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)) _

end BetaHolderComposition

/-! ### Section 3: $L^{q/(q-1)}$ boundedness of the singular weighted Volterra integral -/

section SingularWeightRegularity

/-- **Integrability and $L^{q/(q-1)}$ regularity of the weakly singular weighted integral.**
If `0 < T`, `β ∈ (0, 1)`, `1 / β < q`, `L ≥ 0` belongs to `L^q(0, T)`, and `g ≥ 0` belongs to
`L^{q/(q-1)}(0, T)`, then:
1. `L * g` is integrable on `(0, T)`;
2. for almost every `t ∈ [0, T]`, `s ↦ L s * g s / (t - s) ^ (1 - β)` is integrable on `(0, t)`;
3. `t ↦ ∫ s in Ioo 0 t, L s * g s / (t - s) ^ (1 - β)` belongs to `L^{q/(q-1)}(0, T)`. -/
theorem integrableOn_and_memLp_singularWeight {T β q : ℝ}
    (hT : 0 < T) (hβ : β ∈ Ioo 0 1) (hq : 1 / β < q) {L g : ℝ → ℝ}
    (hL_nn : ∀ s, 0 ≤ L s) (hg_nn : ∀ s, 0 ≤ g s)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun s ↦ L s * g s) (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        IntegrableOn (fun s ↦ L s * g s / (t - s) ^ (1 - β)) (Ioo 0 t) volume) ∧
      MemLp (fun t ↦ ∫ s in Ioo 0 t, L s * g s / (t - s) ^ (1 - β))
        (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ioo 0 T)) := by
  have hq1 : 1 < q := (one_lt_one_div hβ.1 hβ.2).trans hq
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  let q' : ℝ := q / (q - 1)
  have hq'1 : 1 < q' := by dsimp [q']; rw [one_lt_div hq_sub]; linarith
  have hq'0 : 0 < q' := zero_lt_one.trans hq'1
  have _ : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal q') 1 :=
    holderTriple_ofReal_conj hq1
  have hLg_int : IntegrableOn (fun s ↦ L s * g s) (Ioo 0 T) volume := hL.integrable_mul hg
  refine ⟨hLg_int, ?_⟩
  let u : ℝ → ℝ≥0∞ := (Ioo 0 T).indicator fun s ↦ ENNReal.ofReal (L s * g s)
  let v : ℝ → ℝ≥0∞ := (Ioo 0 T).indicator fun x ↦ ENNReal.ofReal (x ^ (β - 1))
  have hu_meas : AEMeasurable u volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr
      hLg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hv_meas : AEMeasurable v volume :=
    ((measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo).aemeasurable
  have hconv_eq : ∀ t ∈ Icc 0 T, (u ⋆ₗ[volume] v) t =
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (L s * g s / (t - s) ^ (1 - β)) := by
    intro t ht
    rw [lconvolution_def, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    rw [neg_add_eq_sub]
    by_cases hs : s ∈ Ioo 0 t
    · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have htsT : t - s ∈ Ioo 0 T := ⟨hts, by linarith [hs.1, ht.2]⟩
      simp only [u, v, indicator_of_mem hs, indicator_of_mem hsT, indicator_of_mem htsT]
      rw [← ENNReal.ofReal_mul (mul_nonneg (hL_nn s) (hg_nn s)), div_eq_mul_inv,
        ← Real.rpow_neg hts.le, show -(1 - β) = β - 1 by ring]
    · simp only [indicator_of_notMem hs]
      rcases le_or_gt s 0 with hs0 | hs0
      · simp [u, indicator_of_notMem (fun h : s ∈ Ioo 0 T ↦ not_lt_of_ge hs0 h.1)]
      · have hts0 : t - s ≤ 0 := sub_nonpos.mpr (not_lt.mp fun hst ↦ hs ⟨hs0, hst⟩)
        simp [v, indicator_of_notMem (fun h : t - s ∈ Ioo 0 T ↦ not_lt_of_ge hts0 h.1)]
  have hu_L1 : eLpNorm u 1 volume < ⊤ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, u]
    rw [lintegral_indicator measurableSet_Ioo]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans_lt hLg_int.2
    rw [Real.eNorm_eq_ofReal (mul_nonneg (hL_nn s) (hg_nn s))]
  have hv_Lq' : eLpNorm v (ENNReal.ofReal q') volume < ⊤ := by
    have hq'_ne0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'_ne0 ENNReal.ofReal_ne_top
      hv_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq'0.le]
    simp only [eNorm_eq_self]
    have hβq : 1 < β * q := ((div_lt_iff₀ hβ.1).mp hq).trans_eq (mul_comm q β)
    have hexp_gt : -1 < (β - 1) * q' := by
      dsimp [q']; rw [← mul_div_assoc, lt_div_iff₀ hq_sub]; linarith
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ ((β - 1) * q')) (Ioo 0 T) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr hexp_gt
    have hv_ind : (fun x ↦ v x ^ q') =
        (Ioo 0 T).indicator fun x ↦ ENNReal.ofReal (x ^ (β - 1)) ^ q' := by
      ext x; by_cases hx : x ∈ Ioo 0 T <;> simp [v, hx, ENNReal.zero_rpow_of_pos hq'0]
    rw [hv_ind, lintegral_indicator measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo (g := fun x ↦ ‖x ^ ((β - 1) * q')‖ₑ) fun x hx ↦ by
        dsimp only
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.1.le _) hq'0.le,
          ← Real.rpow_mul hx.1.le, Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)]]
    exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hq'0.le) hrpow_int.2.ne
  have hconv_meas : AEMeasurable (u ⋆ₗ[volume] v) volume :=
    aemeasurable_lconvolution hu_meas hv_meas
  have hconv_Lp : eLpNorm (u ⋆ₗ[volume] v) (ENNReal.ofReal q') volume < ⊤ :=
    (eLpNorm_lconvolution_le le_rfl (ENNReal.one_le_ofReal.mpr hq'1.le) (by simp)
      hu_meas hv_meas).trans_lt (ENNReal.mul_lt_top hu_L1 hv_Lq')
  have hconv_ae_lt_top : ∀ᵐ t ∂volume, (u ⋆ₗ[volume] v) t < ⊤ := by
    have hq'_ne0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'_ne0 ENNReal.ofReal_ne_top
      hconv_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq'0.le] at hconv_Lp
    simp only [eNorm_eq_self] at hconv_Lp
    have hrpow_lt : (∫⁻ t, ((u ⋆ₗ[volume] v) t) ^ q' ∂volume) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (div_pos zero_lt_one hq'0)] at hconv_Lp
      exact lt_irrefl _ hconv_Lp
    filter_upwards [ae_lt_top' (hconv_meas.pow_const q') hrpow_lt.ne] with t ht
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos hq'0] at ht
    exact lt_irrefl _ ht
  have hae_int_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IntegrableOn (fun s ↦ L s * g s / (t - s) ^ (1 - β)) (Ioo 0 t) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono Measure.restrict_le_self hconv_ae_lt_top] with t ht hfin
    have hLg_t : AEMeasurable (fun s ↦ L s * g s) (volume.restrict (Ioo 0 t)) :=
      (hLg_int.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right ht.2)).aemeasurable
    have hk_t : Measurable fun s : ℝ ↦ (t - s) ^ (1 - β) :=
      (measurable_const.sub measurable_id).pow_const _
    refine ⟨(hLg_t.div hk_t.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans_lt
      (hconv_eq t ht ▸ hfin)
    exact Real.eNorm_eq_ofReal
      (div_nonneg (mul_nonneg (hL_nn s) (hg_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
  refine ⟨hae_int_Icc, ?_⟩
  have hae_eq_toReal : (fun t ↦ ∫ s in Ioo 0 t, L s * g s / (t - s) ^ (1 - β)) =ᵐ[
      volume.restrict (Ioo 0 T)] fun t ↦ ((u ⋆ₗ[volume] v) t).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_int_Icc] with t ht hint_t
    have hnn_int : 0 ≤ ∫ s in Ioo 0 t, L s * g s / (t - s) ^ (1 - β) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg (hL_nn s) (hg_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hofReal : ENNReal.ofReal (∫ s in Ioo 0 t, L s * g s / (t - s) ^ (1 - β)) =
        (u ⋆ₗ[volume] v) t := by
      rw [hconv_eq t ⟨ht.1.le, ht.2.le⟩, ofReal_integral_eq_lintegral_ofReal hint_t]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact div_nonneg (mul_nonneg (hL_nn s) (hg_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    rw [← hofReal, ENNReal.toReal_ofReal hnn_int]
  have hmeas_toReal : AEStronglyMeasurable
      (fun t ↦ ((u ⋆ₗ[volume] v) t).toReal) (volume.restrict (Ioo 0 T)) :=
    hconv_meas.ennreal_toReal.aestronglyMeasurable.restrict
  rw [memLp_iff, eLpNorm_congr_ae hae_eq_toReal]
  have henorm_le : eLpNorm (fun t ↦ ((u ⋆ₗ[volume] v) t).toReal)
      (ENNReal.ofReal q') (volume.restrict (Ioo 0 T)) ≤
      eLpNorm (u ⋆ₗ[volume] v) (ENNReal.ofReal q') (volume.restrict (Ioo 0 T)) := by
    refine eLpNorm_mono_eNorm hmeas_toReal fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, eNorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  exact henorm_le.trans_lt
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hconv_Lp)

end SingularWeightRegularity

/-! ### Section 4: Uniform-constant and pointwise Lin–Yong singular Grönwall inequalities -/

section SingularGronwall

/-- Continuity of the primitive `t ↦ ∫ s in Ioo 0 t, f s` on `[0, T]` for `f ∈ L¹(0, T)`. -/
private lemma continuousOn_setIntegral_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 T) volume) :
    ContinuousOn (fun t ↦ ∫ s in Ioo 0 t, f s) (Icc 0 T) := by
  have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rw [uIcc_of_le hT]; exact hf.congr_set_ae Ioo_ae_eq_Icc.symm : IntegrableOn f (uIcc 0 T))
  rw [uIcc_of_le hT] at hpr
  refine hpr.congr fun t ht ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- Upgrading an a.e. upper bound on `(0, r)` (`0 < r`) to the right endpoint `r` for a function
continuous on `[0, r]`. -/
private lemma le_at_right_of_continuousOn_of_ae_Ioo {r B : ℝ} (hr : 0 < r) {U : ℝ → ℝ}
    (hcont : ContinuousOn U (Icc 0 r))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo 0 r), U t ≤ B) :
    U r ≤ B := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hcont.continuousWithinAt ⟨hr.le, le_rfl⟩) ((U r - B) / 2) (by linarith)
  let a₀ : ℝ := max 0 (r - δ / 2)
  have ha₀r : a₀ < r := max_lt hr (by linarith)
  have hnull : volume.restrict (Ioo 0 r) {t | ¬ U t ≤ B} = 0 := mem_ae_iff.mp hae
  rw [Measure.restrict_apply' measurableSet_Ioo] at hnull
  have hvol0 : volume (Ioo a₀ r) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    have ht_Ioo : t ∈ Ioo 0 r := ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
    have hdist : dist t r < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [le_max_right 0 (r - δ / 2), ht.1]
    have hu_close : |U t - U r| < (U r - B) / 2 := by
      simpa only [Real.dist_eq] using hδ ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ hdist
    exact ⟨not_le_of_gt (by linarith [(abs_lt.mp hu_close).1]), ht_Ioo⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol0
  exact not_le_of_gt ha₀r hvol0

/-- Finite-step iteration of `Y ≤ A + J_β Y` in `ℝ≥0∞`, eliminating the weak singularity into the
non-singular operator `J_1 Y` with constants depending only on `(T, β, q, L₀)`. -/
private lemma exists_ennreal_iter_nonSingular_bound {T β q : ℝ}
    (hT : 0 < T) (hβ : β ∈ Ioo 0 1) (hq : 1 / β < q) {L₀ : ℝ → ℝ}
    (hL₀_nn : ∀ t, 0 ≤ L₀ t) (hL₀_meas : AEMeasurable L₀ volume)
    (hL₀_memLp : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    ∃ D ≥ 0, ∃ M ≥ 0, ∀ {A Y : ℝ → ℝ≥0∞},
      AEMeasurable A volume → AEMeasurable Y volume →
      (∀ᵐ s ∂volume.restrict (Ioo 0 T),
        Y s ≤ A s + ennrealSingularWeightOp β L₀ Y s) →
      ∀ t ∈ Icc 0 T,
        ennrealSingularWeightOp β L₀ Y t ≤
          ENNReal.ofReal D * ennrealSingularWeightOp β L₀ A t +
            ENNReal.ofReal M * ennrealSingularWeightOp 1 L₀ Y t := by
  have hq1 : 1 < q := (one_lt_one_div hβ.1 hβ.2).trans hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hβq : 1 / q < β := by
    rw [div_lt_iff₀ hq0]; exact ((div_lt_iff₀ hβ.1).mp hq).trans_eq (mul_comm q β)
  let δ : ℝ := β - 1 / q
  have hδ : 0 < δ := sub_pos.mpr hβq
  let αseq : ℕ → ℝ := fun k ↦ β + (k : ℝ) * δ
  have hα_gt : ∀ k, 1 / q < αseq k := fun k ↦ by
    have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
    dsimp [αseq]; linarith
  have hα_ge_β : ∀ k, β ≤ αseq k := fun k ↦ by
    have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
    dsimp [αseq]; linarith
  have hiter_consts : ∀ k : ℕ, ∃ D ≥ 0, ∃ E ≥ 0,
      ∀ {A Y : ℝ → ℝ≥0∞}, AEMeasurable A volume → AEMeasurable Y volume →
        (∀ᵐ s ∂volume.restrict (Ioo 0 T),
          Y s ≤ A s + ennrealSingularWeightOp β L₀ Y s) →
        ∀ t ∈ Icc 0 T,
          ennrealSingularWeightOp β L₀ Y t ≤
            ENNReal.ofReal D * ennrealSingularWeightOp β L₀ A t +
              ENNReal.ofReal E * ennrealSingularWeightOp (αseq k) L₀ Y t := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, 1, zero_le_one, fun _ _ _ t _ ↦ by simp [αseq]⟩
    | succ k ih =>
      obtain ⟨D, hD, E, hE, hIH⟩ := ih
      obtain ⟨B, hB, hcomp⟩ := ennrealSingularWeightOp_comp_shift_le
        hq1 (hα_gt k) hβq hL₀_nn hL₀_memLp
      refine ⟨D + E * T ^ (αseq k - β),
        add_nonneg hD (mul_nonneg hE (Real.rpow_nonneg hT.le _)),
        E * B, mul_nonneg hE hB, fun {A Y} hA hY hineq_Y t ht ↦ ?_⟩
      have hae_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
          Y s ≤ A s + ennrealSingularWeightOp β L₀ Y s :=
        ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hineq_Y
      have hstep_Y : ennrealSingularWeightOp (αseq k) L₀ Y t ≤
          ennrealSingularWeightOp (αseq k) L₀ A t +
            ennrealSingularWeightOp (αseq k) L₀ (ennrealSingularWeightOp β L₀ Y) t :=
        (ennrealSingularWeightOp_mono_ae hae_t).trans_eq
          (ennrealSingularWeightOp_add hL₀_meas.restrict hA.restrict)
      have hA_down := ennrealSingularWeightOp_mono_exponent_le (hα_ge_β k) ht.2 L₀ A
      have hY_comp : ennrealSingularWeightOp (αseq k) L₀ (ennrealSingularWeightOp β L₀ Y) t ≤
          ENNReal.ofReal B * ennrealSingularWeightOp (αseq (k + 1)) L₀ Y t := by
        simpa only [sub_zero, show αseq k + β - 1 / q = αseq (k + 1) by
          dsimp [αseq, δ]; push_cast; ring] using hcomp 0 le_rfl Y hY t ht
      calc
        ennrealSingularWeightOp β L₀ Y t
            ≤ ENNReal.ofReal D * ennrealSingularWeightOp β L₀ A t +
                ENNReal.ofReal E * ennrealSingularWeightOp (αseq k) L₀ Y t :=
          hIH hA hY hineq_Y t ht
        _ ≤ ENNReal.ofReal D * ennrealSingularWeightOp β L₀ A t +
              ENNReal.ofReal E *
                (ENNReal.ofReal (T ^ (αseq k - β)) * ennrealSingularWeightOp β L₀ A t +
                  ENNReal.ofReal B * ennrealSingularWeightOp (αseq (k + 1)) L₀ Y t) := by
          gcongr; exact hstep_Y.trans (add_le_add hA_down hY_comp)
        _ = ENNReal.ofReal (D + E * T ^ (αseq k - β)) * ennrealSingularWeightOp β L₀ A t +
              ENNReal.ofReal (E * B) * ennrealSingularWeightOp (αseq (k + 1)) L₀ Y t := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hE,
            ← ENNReal.ofReal_mul hE, ← add_assoc, ← add_mul,
            ← ENNReal.ofReal_add hD (mul_nonneg hE (Real.rpow_nonneg hT.le _))]
  obtain ⟨m, hm_ge⟩ := exists_nat_ge ((1 - β) / δ)
  have hαm_ge_one : 1 ≤ αseq m := by
    have : 1 - β ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp hm_ge
    dsimp [αseq]; linarith
  obtain ⟨D_m, hD_m, E_m, hE_m, hiter_m⟩ := hiter_consts m
  refine ⟨D_m, hD_m, E_m * T ^ (αseq m - 1),
    mul_nonneg hE_m (Real.rpow_nonneg hT.le _), fun {A Y} hA hY hineq_Y t ht ↦ ?_⟩
  refine (hiter_m hA hY hineq_Y t ht).trans (add_le_add_right ?_ _)
  have hdown := ennrealSingularWeightOp_mono_exponent_le hαm_ge_one ht.2 L₀ Y
  exact (mul_le_mul_right hdown _).trans_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul hE_m])

/-- Classical Grönwall estimate on the continuous primitive `U t = ∫ s in Ioo 0 t, L s * y s`. -/
private lemma primitive_gronwall_le_of_ae_le {T M : ℝ} (hT : 0 < T) (hM_nn : 0 ≤ M)
    {L f y : ℝ → ℝ} (hL_nn : ∀ s, 0 ≤ L s) (hf_nn : ∀ s, 0 ≤ f s) (hy_nn : ∀ s, 0 ≤ y s)
    (hL_int : IntegrableOn L (Ioo 0 T) volume)
    (hLf_int : IntegrableOn (fun s ↦ L s * f s) (Ioo 0 T) volume)
    (hLy_int : IntegrableOn (fun s ↦ L s * y s) (Ioo 0 T) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      y t ≤ f t + M * ∫ s in Ioo 0 t, L s * y s) :
    ∀ r ∈ Icc 0 T,
      (∫ s in Ioo 0 r, L s * y s) ≤
        Real.exp (M * ∫ s in Ioo 0 T, L s) * ∫ s in Ioo 0 r, L s * f s := by
  let U : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 t, L s * y s
  have hU_nn : ∀ t, 0 ≤ U t := fun t ↦
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ mul_nonneg (hL_nn s) (hy_nn s)
  have hU_cont : ContinuousOn U (Icc 0 T) := continuousOn_setIntegral_Ioo hT.le hLy_int
  have hU_le_UT : ∀ t ∈ Icc 0 T, U t ≤ U T := fun t ht ↦
    setIntegral_mono_set hLy_int (ae_of_all _ fun s ↦ mul_nonneg (hL_nn s) (hy_nn s))
      (Ioo_subset_Ioo_right ht.2).eventuallySubset
  have hML_int : IntegrableOn (fun s ↦ M * L s) (Ioo 0 T) volume := hL_int.const_mul M
  have hLU_int : IntegrableOn (fun s ↦ (M * L s) * U s) (Ioo 0 T) volume := by
    refine Integrable.mono' (hML_int.const_mul (U T))
      (hML_int.aestronglyMeasurable.mul
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hML : 0 ≤ M * L s := mul_nonneg hM_nn (hL_nn s)
    rw [Real.norm_of_nonneg (mul_nonneg hML (hU_nn s)), mul_comm (U T)]
    exact mul_le_mul_of_nonneg_left (hU_le_UT s ⟨hs.1.le, hs.2.le⟩) hML
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  let C_r : ℝ := ∫ s in Ioo 0 r, L s * f s
  have hC_r_nn : 0 ≤ C_r :=
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ mul_nonneg (hL_nn s) (hf_nn s)
  have hU_step : ∀ t ∈ Ioo 0 r, U t ≤ C_r + ∫ s in Ioo 0 t, (M * L s) * U s := by
    intro t ht
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right (ht.2.le.trans hr.2)
    have hint1 := hLf_int.mono_set hsub_t
    have hint2 := hLU_int.mono_set hsub_t
    have hmono_int : U t ≤ (∫ s in Ioo 0 t, L s * f s) + ∫ s in Ioo 0 t, (M * L s) * U s := by
      rw [← integral_add hint1 hint2]
      refine integral_mono_ae (hLy_int.mono_set hsub_t) (hint1.add hint2) ?_
      filter_upwards [ae_mono (Measure.restrict_mono hsub_t le_rfl) hineq] with s hs
      calc
        L s * y s ≤ L s * (f s + M * U s) := mul_le_mul_of_nonneg_left hs (hL_nn s)
        _ = L s * f s + (M * L s) * U s := by ring
    have hCr_mono : (∫ s in Ioo 0 t, L s * f s) ≤ C_r :=
      setIntegral_mono_set (hLf_int.mono_set (Ioo_subset_Ioo_right hr.2))
        (ae_of_all _ fun s ↦ mul_nonneg (hL_nn s) (hf_nn s))
        (Ioo_subset_Ioo_right ht.2.le).eventuallySubset
    linarith
  have hae_gron := ae_le_mul_exp_of_ae_le_add_setIntegral hC_r_nn (ae_of_all _ hU_nn)
    ⟨U T, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      hU_le_UT t ⟨ht.1.le, ht.2.le.trans hr.2⟩⟩
    (hML_int.mono_set (Ioo_subset_Ioo_right hr.2))
    ((ae_restrict_mem measurableSet_Ioo).mono hU_step)
  have hae_E : ∀ᵐ t ∂volume.restrict (Ioo 0 r),
      U t ≤ Real.exp (M * ∫ s in Ioo 0 T, L s) * C_r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_gron] with t ht htle
    rw [mul_comm _ C_r]
    refine htle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_r_nn)
    have hmax : (∫ s in Ioo 0 t, max (M * L s) 0) = M * ∫ s in Ioo 0 t, L s := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
        max_eq_left (mul_nonneg hM_nn (hL_nn s))
    rw [hmax]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hL_int (ae_of_all _ hL_nn)
        (Ioo_subset_Ioo_right (ht.2.le.trans hr.2)).eventuallySubset) hM_nn
  exact le_at_right_of_continuousOn_of_ae_Ioo hr0
    (hU_cont.mono (Icc_subset_Icc_right hr.2)) hae_E

/-- **Uniform-constant Lin–Yong $L^q$-weighted weakly singular Grönwall inequality.**
For `β ∈ (0, 1)`, `1 / β < q`, and nonnegative `L ∈ L^q(0, T)`, there exists `K > 0` depending
**only** on `(T, β, q, L)` such that for all nonnegative `a, y ∈ L^{q/(q-1)}(0, T)` satisfying
`y t ≤ a t + ∫ s in Ioo 0 t, L s * y s / (t - s) ^ (1 - β)` a.e. on `[0, T]`, one has
`y t ≤ a t + K * ∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β)` a.e. on `[0, T]`. -/
theorem exists_uniform_weakly_singular_lq_gronwall {T β q : ℝ}
    (hβ : β ∈ Ioo 0 1) (hq : 1 / β < q) {L : ℝ → ℝ}
    (hL_nn : ∀ t, 0 ≤ L t)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    ∃ K > 0, ∀ {a y : ℝ → ℝ},
      (∀ t, 0 ≤ a t) → (∀ t, 0 ≤ y t) →
      MemLp a (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ioo 0 T)) →
      MemLp y (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        y t ≤ a t + ∫ s in Ioo 0 t, L s * y s / (t - s) ^ (1 - β)) →
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        y t ≤ a t + K * ∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β) := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ ?_⟩
    have hzero : volume.restrict (Icc 0 T) = 0 :=
      Measure.restrict_eq_zero.mpr <| measure_mono_null
        (fun x hx ↦ mem_singleton_iff.mpr (le_antisymm (hx.2.trans hT) hx.1))
        (measure_singleton 0)
    simp [hzero]
  have hq1 : 1 < q := (one_lt_one_div hβ.1 hβ.2).trans hq
  let L₀ : ℝ → ℝ := (Ioo 0 T).indicator L
  have hL₀_nn : ∀ t, 0 ≤ L₀ t := fun t ↦ indicator_nonneg (fun s _ ↦ hL_nn s) t
  have hL₀_memLp : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)) :=
    (memLp_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (indicator_of_mem hs L).symm)).mp hL
  have hL₀_meas : AEMeasurable L₀ volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr hL.aestronglyMeasurable.aemeasurable
  have hL_int : IntegrableOn L (Ioo 0 T) volume := by
    have : Fact (volume (Ioo 0 T) < ⊤) := ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact hL.integrable (ENNReal.one_le_ofReal.mpr hq1.le)
  obtain ⟨D_m, hD_m, M, hM_nn, hiter_m⟩ :=
    exists_ennreal_iter_nonSingular_bound hT hβ hq hL₀_nn hL₀_meas hL₀_memLp
  obtain ⟨C_same, hC_same_pos, hcomp_same⟩ :=
    ennrealSingularWeightOp_comp_shift_same_le hT hβ hq hL₀_nn hL₀_memLp
  let E_exp : ℝ := Real.exp (M * ∫ s in Ioo 0 T, L s)
  let K : ℝ := D_m + M * E_exp * T ^ (1 - β) * (1 + D_m * C_same) + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ M * E_exp * T ^ (1 - β) * (1 + D_m * C_same) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM_nn (Real.exp_pos _).le) (Real.rpow_nonneg hT.le _))
        (add_nonneg zero_le_one (mul_nonneg hD_m hC_same_pos.le))
    dsimp [K]; linarith
  refine ⟨K, hK_pos, fun {a y} ha_nn hy_nn ha hy hineq ↦ ?_⟩
  obtain ⟨_, hae_La_sing, hJa_memLp⟩ :=
    integrableOn_and_memLp_singularWeight hT hβ hq hL_nn ha_nn hL ha
  obtain ⟨hLy_int, hae_Ly_sing, _⟩ :=
    integrableOn_and_memLp_singularWeight hT hβ hq hL_nn hy_nn hL hy
  let A : ℝ → ℝ≥0∞ := (Ioo 0 T).indicator fun s ↦ ENNReal.ofReal (a s)
  let Y : ℝ → ℝ≥0∞ := (Ioo 0 T).indicator fun s ↦ ENNReal.ofReal (y s)
  have hA_meas : AEMeasurable A volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr
      ha.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hY_meas : AEMeasurable Y volume :=
    (aemeasurable_indicator_iff measurableSet_Ioo).mpr
      hy.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsub_ae : volume.restrict (Ioo 0 T) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have hineq_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Y t ≤ A t + ennrealSingularWeightOp β L₀ Y t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub_ae hineq,
      ae_mono hsub_ae hae_Ly_sing] with t ht htle hsing
    have hint_nn : 0 ≤ ∫ s in Ioo 0 t, L s * y s / (t - s) ^ (1 - β) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg (hL_nn s) (hy_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    rw [show Y t = ENNReal.ofReal (y t) by simp [Y, ht],
      show A t = ENNReal.ofReal (a t) by simp [A, ht],
      ennrealSingularWeightOp_indicator_Ioo_left ht.2.le,
      ennrealSingularWeightOp_indicator_Ioo_right ht.2.le,
      ← ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn hy_nn hsing,
      ← ENNReal.ofReal_add (ha_nn t) hint_nn]
    exact ENNReal.ofReal_le_ofReal htle
  let U : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 t, L s * y s
  have hJY_bound : ∀ t ∈ Icc 0 T,
      ennrealSingularWeightOp β L₀ Y t ≤
        ENNReal.ofReal D_m * ennrealSingularWeightOp β L₀ A t +
          ENNReal.ofReal M * ENNReal.ofReal (U t) := by
    intro t ht
    refine (hiter_m hA_meas hY_meas hineq_Ioo t ht).trans ?_
    have hLy_t : IntegrableOn (fun s ↦ L s * y s) (Ioo 0 t) volume :=
      hLy_int.mono_set (Ioo_subset_Ioo_right ht.2)
    have hJ1 : ennrealSingularWeightOp 1 L₀ Y t = ENNReal.ofReal (U t) := by
      rw [ennrealSingularWeightOp_indicator_Ioo_left ht.2,
        ennrealSingularWeightOp_indicator_Ioo_right ht.2, ennrealSingularWeightOp_def,
        ofReal_integral_eq_lintegral_ofReal hLy_t
          (ae_of_all _ fun s ↦ mul_nonneg (hL_nn s) (hy_nn s))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_self, Real.rpow_zero, div_one, ENNReal.ofReal_mul (hL_nn s)]
    rw [hJ1]
  let a_tilde : ℝ → ℝ := fun t ↦ a t + D_m * ∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β)
  have _ : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (q / (q - 1))) 1 :=
    holderTriple_ofReal_conj hq1
  have hLa_tilde_int : IntegrableOn (fun s ↦ L s * a_tilde s) (Ioo 0 T) volume :=
    hL.integrable_mul (ha.add (hJa_memLp.const_mul D_m))
  have ha_tilde_nn : ∀ t, 0 ≤ a_tilde t := fun t ↦
    add_nonneg (ha_nn t) <| mul_nonneg hD_m <|
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg (hL_nn s) (ha_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hU_nn : ∀ t, 0 ≤ U t := fun t ↦
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ mul_nonneg (hL_nn s) (hy_nn s)
  have hy_le_atilde : ∀ᵐ t ∂volume.restrict (Ioo 0 T), y t ≤ a_tilde t + M * U t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hineq_Ioo,
      ae_mono hsub_ae hae_La_sing] with t ht hineq_t hLa_t
    have hJA_t : ennrealSingularWeightOp β L₀ A t =
        ENNReal.ofReal (∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β)) := by
      rw [ennrealSingularWeightOp_indicator_Ioo_left ht.2.le,
        ennrealSingularWeightOp_indicator_Ioo_right ht.2.le,
        ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn ha_nn hLa_t]
    have htot := hineq_t.trans (add_le_add_right (hJY_bound t ⟨ht.1.le, ht.2.le⟩) (A t))
    have hJa_nn : 0 ≤ ∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg (hL_nn s) (ha_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    rw [show Y t = ENNReal.ofReal (y t) by simp [Y, ht],
      show A t = ENNReal.ofReal (a t) by simp [A, ht], hJA_t,
      ← ENNReal.ofReal_mul hD_m, ← ENNReal.ofReal_mul hM_nn, ← add_assoc,
      ← ENNReal.ofReal_add (ha_nn t) (mul_nonneg hD_m hJa_nn),
      ← ENNReal.ofReal_add (ha_tilde_nn t) (mul_nonneg hM_nn (hU_nn t))] at htot
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (ha_tilde_nn t) (mul_nonneg hM_nn (hU_nn t)))).mp htot
  have hU_gronwall := primitive_gronwall_le_of_ae_le hT hM_nn hL_nn ha_tilde_nn hy_nn
    hL_int hLa_tilde_int hLy_int hy_le_atilde
  have hLatilde_le : ∀ r ∈ Icc 0 T,
      ENNReal.ofReal (∫ s in Ioo 0 r, L s * a_tilde s) ≤
        ENNReal.ofReal (T ^ (1 - β) * (1 + D_m * C_same)) *
          ennrealSingularWeightOp β L₀ A r := by
    intro r hr
    have hsub_r : Ioo 0 r ⊆ Ioo 0 T := Ioo_subset_Ioo_right hr.2
    rw [ofReal_integral_eq_lintegral_ofReal (hLa_tilde_int.mono_set hsub_r)
      (ae_of_all _ fun s ↦ mul_nonneg (hL_nn s) (ha_tilde_nn s))]
    have hae_r : ∀ᵐ s ∂volume.restrict (Ioo 0 r),
        ENNReal.ofReal (L s * a_tilde s) =
          ENNReal.ofReal (L₀ s / (r - s) ^ ((1 : ℝ) - 1)) *
            (A s + ENNReal.ofReal D_m * ennrealSingularWeightOp β L₀ A s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (hsub_r.trans Ioo_subset_Icc_self) le_rfl) hae_La_sing]
        with s hs hLa_s
      have hsT : s ∈ Ioo 0 T := hsub_r hs
      have hJa_nn : 0 ≤ ∫ τ in Ioo 0 s, L τ * a τ / (s - τ) ^ (1 - β) :=
        setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
          div_nonneg (mul_nonneg (hL_nn τ) (ha_nn τ)) (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
      have hL₀s : L₀ s = L s := indicator_of_mem hsT L
      have hAs : A s = ENNReal.ofReal (a s) :=
        indicator_of_mem hsT (fun u ↦ ENNReal.ofReal (a u))
      rw [sub_self (1 : ℝ), Real.rpow_zero, div_one, hL₀s, hAs,
        ennrealSingularWeightOp_indicator_Ioo_left hsT.2.le,
        ennrealSingularWeightOp_indicator_Ioo_right hsT.2.le,
        ← ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn ha_nn hLa_s,
        ← ENNReal.ofReal_mul hD_m, ← ENNReal.ofReal_add (ha_nn s) (mul_nonneg hD_m hJa_nn),
        ← ENNReal.ofReal_mul (hL_nn s)]
    rw [lintegral_congr_ae hae_r, show (∫⁻ s in Ioo 0 r,
        ENNReal.ofReal (L₀ s / (r - s) ^ ((1 : ℝ) - 1)) *
          (A s + ENNReal.ofReal D_m * ennrealSingularWeightOp β L₀ A s)) =
        ennrealSingularWeightOp 1 L₀
          (fun s ↦ A s + ENNReal.ofReal D_m * ennrealSingularWeightOp β L₀ A s) r by
        rw [ennrealSingularWeightOp_def],
      ennrealSingularWeightOp_add hL₀_meas.restrict hA_meas.restrict,
      ennrealSingularWeightOp_const_mul ENNReal.ofReal_ne_top]
    have hterm1 := ennrealSingularWeightOp_mono_exponent_le hβ.2.le hr.2 L₀ A
    have hterm2_down := ennrealSingularWeightOp_mono_exponent_le hβ.2.le hr.2 L₀
      (ennrealSingularWeightOp β L₀ A)
    have hterm2_same : ennrealSingularWeightOp β L₀ (ennrealSingularWeightOp β L₀ A) r ≤
        ENNReal.ofReal C_same * ennrealSingularWeightOp β L₀ A r := by
      simpa only [sub_zero] using hcomp_same 0 le_rfl A hA_meas r hr
    calc
      ennrealSingularWeightOp 1 L₀ A r +
          ENNReal.ofReal D_m * ennrealSingularWeightOp 1 L₀ (ennrealSingularWeightOp β L₀ A) r
          ≤ ENNReal.ofReal (T ^ (1 - β)) * ennrealSingularWeightOp β L₀ A r +
              ENNReal.ofReal D_m * (ENNReal.ofReal (T ^ (1 - β)) *
                (ENNReal.ofReal C_same * ennrealSingularWeightOp β L₀ A r)) := by
        gcongr; exact hterm2_down.trans (mul_le_mul_right hterm2_same _)
      _ = ENNReal.ofReal (T ^ (1 - β) * (1 + D_m * C_same)) *
            ennrealSingularWeightOp β L₀ A r := by
        have hTpow_nn : 0 ≤ T ^ (1 - β) := Real.rpow_nonneg hT.le _
        rw [← mul_assoc (ENNReal.ofReal D_m), ← mul_assoc (ENNReal.ofReal D_m * _),
          ← ENNReal.ofReal_mul hD_m, ← ENNReal.ofReal_mul (mul_nonneg hD_m hTpow_nn),
          ← add_mul, ← ENNReal.ofReal_add hTpow_nn
            (mul_nonneg (mul_nonneg hD_m hTpow_nn) hC_same_pos.le)]
        congr 2; ring
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hineq_Ioo,
    ae_mono hsub_ae hae_La_sing] with r hr hineq_r hLa_r
  have hr_Icc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le⟩
  have hU_r_ofReal : ENNReal.ofReal (U r) ≤
      ENNReal.ofReal (E_exp * T ^ (1 - β) * (1 + D_m * C_same)) *
        ennrealSingularWeightOp β L₀ A r := by
    have h1 := ENNReal.ofReal_le_ofReal (hU_gronwall r hr_Icc)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
    refine h1.trans ((mul_le_mul_right (hLatilde_le r hr_Icc) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 2; ring
  have hYr_le : Y r ≤ A r + ENNReal.ofReal K * ennrealSingularWeightOp β L₀ A r := by
    refine hineq_r.trans ((add_le_add_right (hJY_bound r hr_Icc) (A r)).trans ?_)
    refine add_le_add_right ?_ (A r)
    refine (add_le_add_right (mul_le_mul_right hU_r_ofReal _) _).trans ?_
    have hE_nn : 0 ≤ E_exp * T ^ (1 - β) * (1 + D_m * C_same) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hT.le _))
        (add_nonneg zero_le_one (mul_nonneg hD_m hC_same_pos.le))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM_nn, ← add_mul,
      ← ENNReal.ofReal_add hD_m (mul_nonneg hM_nn hE_nn)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [K]; linarith)) _
  have hJA_r : ennrealSingularWeightOp β L₀ A r =
      ENNReal.ofReal (∫ s in Ioo 0 r, L s * a s / (r - s) ^ (1 - β)) := by
    rw [ennrealSingularWeightOp_indicator_Ioo_left hr.2.le,
      ennrealSingularWeightOp_indicator_Ioo_right hr.2.le,
      ofReal_setIntegral_eq_ennrealSingularWeightOp hL_nn ha_nn hLa_r]
  have hJa_nn : 0 ≤ ∫ s in Ioo 0 r, L s * a s / (r - s) ^ (1 - β) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (mul_nonneg (hL_nn s) (ha_nn s)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  rw [show Y r = ENNReal.ofReal (y r) by simp [Y, hr],
    show A r = ENNReal.ofReal (a r) by simp [A, hr], hJA_r,
    ← ENNReal.ofReal_mul hK_pos.le,
    ← ENNReal.ofReal_add (ha_nn r) (mul_nonneg hK_pos.le hJa_nn)] at hYr_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (ha_nn r) (mul_nonneg hK_pos.le hJa_nn))).mp hYr_le

/-- **Lin–Yong $L^q$-weighted weakly singular Grönwall inequality.**
If `β ∈ (0, 1)`, `1 / β < q`, `L, a, y` are nonnegative functions with `L ∈ L^q(0, T)` and
`a, y ∈ L^{q/(q-1)}(0, T)` satisfying
`y t ≤ a t + ∫ s in Ioo 0 t, L s * y s / (t - s) ^ (1 - β)` for almost every `t ∈ [0, T]`, then
there exists `K > 0` such that
`y t ≤ a t + K * ∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β)` for almost every `t ∈ [0, T]`. -/
theorem weakly_singular_lq_gronwall {T β q : ℝ} (hβ : β ∈ Ioo 0 1) (hq : 1 / β < q)
    {L a y : ℝ → ℝ} (hL_nn : ∀ t, 0 ≤ L t) (ha_nn : ∀ t, 0 ≤ a t) (hy_nn : ∀ t, 0 ≤ y t)
    (hL : MemLp L (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
    (ha : MemLp a (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ioo 0 T)))
    (hy : MemLp y (ENNReal.ofReal (q / (q - 1))) (volume.restrict (Ioo 0 T)))
    (hineq : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      y t ≤ a t + ∫ s in Ioo 0 t, L s * y s / (t - s) ^ (1 - β)) :
    ∃ K > 0, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      y t ≤ a t + K * ∫ s in Ioo 0 t, L s * a s / (t - s) ^ (1 - β) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_uniform_weakly_singular_lq_gronwall hβ hq hL_nn hL
  exact ⟨K, hK_pos, hK ha_nn hy_nn ha hy hineq⟩

end SingularGronwall

end Papers.arxiv_2306_11131
