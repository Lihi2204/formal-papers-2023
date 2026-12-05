module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Papers.arxiv_2309_00093.Kernels.PDE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Volterra Integral Operators in $L^2(0, 1)$

This module lifts the smooth Volterra backstepping kernels `kernelKa`, `kernelLa`, `kernelKb`,
and `kernelLb` to bounded linear Hilbert--Schmidt operators on $L^2(0, 1)$:

* General lower- and upper-triangular Hilbert--Schmidt integral operators `lowerVolterraCLM` and
  `upperVolterraCLM`, almost-everywhere interval-integral evaluations, and adjointness.
* Paper-specialized operators `volterraKaCLM`, `volterraLaCLM`, `volterraKbCLM`, `volterraLbCLM`
  and continuous linear equivalences `backsteppingEquivL2` and `observerBacksteppingEquivL2`.
* Hilbert--Schmidt and $L^2(0, 1)$ kernel norm bounds `norm_volterraKaCLM_le`,
  `norm_volterraLaCLM_le`, `norm_volterraKbCLM_le`, `norm_volterraLbCLM_le`, and
  `norm_kernelKaDerivXAtOneL2_le`.

## Main declarations

* `Papers.arxiv_2309_00093.lowerKernelFun`, `Papers.arxiv_2309_00093.upperKernelFun`,
  `Papers.arxiv_2309_00093.lowerVolterraCLM`, `Papers.arxiv_2309_00093.upperVolterraCLM`,
  `Papers.arxiv_2309_00093.adjoint_lowerVolterraCLM`
* `Papers.arxiv_2309_00093.volterraKaCLM`, `Papers.arxiv_2309_00093.volterraLaCLM`,
  `Papers.arxiv_2309_00093.volterraKbCLM`, `Papers.arxiv_2309_00093.volterraLbCLM`,
  `Papers.arxiv_2309_00093.backsteppingEquivL2`,
  `Papers.arxiv_2309_00093.observerBacksteppingEquivL2`
* `Papers.arxiv_2309_00093.norm_volterraKaCLM_le`,
  `Papers.arxiv_2309_00093.norm_volterraLaCLM_le`,
  `Papers.arxiv_2309_00093.norm_volterraKbCLM_le`,
  `Papers.arxiv_2309_00093.norm_volterraLbCLM_le`,
  `Papers.arxiv_2309_00093.kernelKaDerivXAtOneL2`,
  `Papers.arxiv_2309_00093.norm_kernelKaDerivXAtOneL2_le`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  * State and observer Volterra backstepping transformations (`\eqref{-18}`,
    `\eqref{inverse of transformation 1}`, `\eqref{transformationwv1}`):
    `volterraKaCLM`, `volterraLaCLM`, `volterraKbCLM`, `volterraLbCLM`, `backsteppingEquivL2`,
    `observerBacksteppingEquivL2`.
  * Kernel operator-norm bounds (`\label{bounds on k, l}`, `\eqref{29}`, `\eqref{30}`):
    `norm_volterraKaCLM_le`, `norm_volterraLaCLM_le`, `norm_volterraKbCLM_le`,
    `norm_volterraLbCLM_le`.
  * Boundary derivative kernel $L^2(0, 1)$ bound (`\label{bounds on k_x1}`, `\eqref{kx1bound}`):
    `kernelKaDerivXAtOneL2`, `norm_kernelKaDerivXAtOneL2_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace Papers.arxiv_2309_00093

private abbrev volIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureVolIoo : IsFiniteMeasure volIoo := ⟨by simp⟩

private theorem restrict_Ioo_eq_Ioc :
    volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

private theorem setIntegral_Ioo_eq_interval (f : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_Ioc]

private theorem intervalIntegral_volIoo_split_lower (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∫ y in Ioo (0 : ℝ) 1, (if y ≤ x then g y else 0) = ∫ y in (0 : ℝ)..x, g y := by
  rw [setIntegral_Ioo_eq_interval]
  let φ : ℝ → ℝ := fun y ↦ if y ≤ x then g y else 0
  have hφ_int : IntervalIntegrable φ volume 0 1 := by
    have hmeas : AEStronglyMeasurable φ (volume.restrict (Ioc 0 1)) :=
      ((hg.1.mono_set (by simp)).aestronglyMeasurable.indicator
        (measurableSet_Iic (a := x))).congr (.of_forall fun y ↦ by simp [φ, Set.indicator])
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg.norm).mono' hmeas
      (.of_forall fun y ↦ by dsimp [φ]; split_ifs <;> simp)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hφ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hx))))
    (hφ_int.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hx)) right_mem_uIcc))
  have hleft : ∫ y in (0 : ℝ)..x, φ y = ∫ y in (0 : ℝ)..x, g y := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hx.1.le] at hy
    exact ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h
  have hright : ∫ y in x..1, φ y = 0 := by
    have hz : ∀ᵐ y ∂volume, y ∈ Ι x 1 → φ y = 0 := by
      filter_upwards with y hy
      rw [uIoc_of_le hx.2.le] at hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy.1)
    rw [intervalIntegral.integral_congr_ae hz, intervalIntegral.integral_zero]
  change (∫ y in (0 : ℝ)..x, φ y) + ∫ y in x..1, φ y = ∫ y in (0 : ℝ)..1, φ y at hadj
  rw [← hadj, hleft, hright, add_zero]

private theorem intervalIntegral_volIoo_split_upper (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∫ y in Ioo (0 : ℝ) 1, (if x ≤ y then g y else 0) = ∫ y in x..1, g y := by
  rw [setIntegral_Ioo_eq_interval]
  let ψ : ℝ → ℝ := fun y ↦ if x ≤ y then g y else 0
  have hψ_int : IntervalIntegrable ψ volume 0 1 := by
    have hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 1)) :=
      ((hg.1.mono_set (by simp)).aestronglyMeasurable.indicator
        (measurableSet_Ici (a := x))).congr (.of_forall fun y ↦ by simp [ψ, Set.indicator])
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg.norm).mono' hmeas
      (.of_forall fun y ↦ by dsimp [ψ]; split_ifs <;> simp)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hψ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hx))))
    (hψ_int.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hx)) right_mem_uIcc))
  have hleft : ∫ y in (0 : ℝ)..x, ψ y = 0 := by
    have hz : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) x → ψ y = 0 := by
      filter_upwards [volume.ae_ne x] with y hy_ne hy
      rw [uIoc_of_le hx.1.le] at hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_of_le_of_ne hy.2 hy_ne))
    rw [intervalIntegral.integral_congr_ae hz, intervalIntegral.integral_zero]
  have hright : ∫ y in x..1, ψ y = ∫ y in x..1, g y := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hx.2.le] at hy
    exact ite_eq_left_iff.mpr fun h ↦ absurd hy.1.le h
  change (∫ y in (0 : ℝ)..x, ψ y) + ∫ y in x..1, ψ y = ∫ y in (0 : ℝ)..1, ψ y at hadj
  rw [← hadj, hleft, zero_add, hright]

private theorem ae_eq_prod_fst_slice_vol {f g : ℝ × ℝ → ℝ} (h : f =ᵐ[volIoo.prod volIoo] g) :
    ∀ᵐ p ∂(volIoo.prod volIoo), ∀ᵐ y ∂volIoo, f (p.1, y) = g (p.1, y) :=
  (Measure.quasiMeasurePreserving_fst (μ := volIoo) (ν := volIoo)).ae
    (Measure.ae_ae_of_ae_prod h)

private theorem ae_eq_prod_snd_slice_vol {f g : ℝ × ℝ → ℝ} (h : f =ᵐ[volIoo.prod volIoo] g) :
    ∀ᵐ p ∂(volIoo.prod volIoo), ∀ᵐ z ∂volIoo, f (z, p.2) = g (z, p.2) :=
  (Measure.quasiMeasurePreserving_snd (μ := volIoo) (ν := volIoo)).ae
    (Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volIoo)
        (ν := volIoo)).quasiMeasurePreserving.ae_eq_comp h))

/-! ### Section 5: $L^2(0, 1)$ Volterra operators, adjoints, inverses, and HS norm bounds -/

section L2Volterra

/-- Lower-triangular kernel truncation on $\mathbb{R}^2$: $K(x, y)$ if $y \le x$, else $0$. -/
@[expose]
def lowerKernelFun (K : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := if p.2 ≤ p.1 then K p.1 p.2 else 0

/-- Upper-triangular kernel truncation on $\mathbb{R}^2$: $K(x, y)$ if $x \le y$, else $0$. -/
@[expose]
def upperKernelFun (K : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := if p.1 ≤ p.2 then K p.1 p.2 else 0

private theorem memLp_lowerKernelFun {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) :
    MemLp (lowerKernelFun K) 2 (volIoo.prod volIoo) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK.continuousOn
  have hmeas : Measurable (lowerKernelFun K) :=
    Measurable.ite (measurableSet_le continuous_snd.measurable continuous_fst.measurable)
      hK.measurable measurable_const
  refine MemLp.mono' (memLp_const M) hmeas.aestronglyMeasurable ?_
  have hprod : volIoo.prod volIoo =
      (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
  rw [hprod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  dsimp [lowerKernelFun]
  split_ifs
  · exact hM p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  · simp [le_trans (norm_nonneg _) (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)]

private theorem memLp_upperKernelFun {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) :
    MemLp (upperKernelFun K) 2 (volIoo.prod volIoo) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK.continuousOn
  have hmeas : Measurable (upperKernelFun K) :=
    Measurable.ite (measurableSet_le continuous_fst.measurable continuous_snd.measurable)
      hK.measurable measurable_const
  refine MemLp.mono' (memLp_const M) hmeas.aestronglyMeasurable ?_
  have hprod : volIoo.prod volIoo =
      (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
  rw [hprod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  dsimp [upperKernelFun]
  split_ifs
  · exact hM p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  · simp [le_trans (norm_nonneg _) (hM (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)]

/-- $L^2((0, 1)^2)$ class of the lower-triangular Volterra kernel `K`. -/
def lowerKernelL2 (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
  (memLp_lowerKernelFun hK).toLp (lowerKernelFun K)

/-- $L^2((0, 1)^2)$ class of the upper-triangular Volterra kernel `K`. -/
def upperKernelL2 (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
  (memLp_upperKernelFun hK).toLp (upperKernelFun K)

private theorem coeFn_lowerKernelL2 {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) :
    (lowerKernelL2 K hK : ℝ × ℝ → ℝ) =ᵐ[volIoo.prod volIoo] lowerKernelFun K :=
  (memLp_lowerKernelFun hK).coeFn_toLp

private theorem coeFn_upperKernelL2 {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) :
    (upperKernelL2 K hK : ℝ × ℝ → ℝ) =ᵐ[volIoo.prod volIoo] upperKernelFun K :=
  (memLp_upperKernelFun hK).coeFn_toLp

/-- Lower Volterra Hilbert--Schmidt integral operator $u \mapsto \int_0^x K(x, y)\,u(y)\,dy$ on
$L^2(0, 1)$. -/
@[expose]
def lowerVolterraCLM (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  MeasureTheory.hilbertSchmidtIntegralCLM (lowerKernelL2 K hK)

/-- Upper Volterra Hilbert--Schmidt integral operator $u \mapsto \int_x^1 K(x, y)\,u(y)\,dy$ on
$L^2(0, 1)$. -/
@[expose]
def upperVolterraCLM (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  MeasureTheory.hilbertSchmidtIntegralCLM (upperKernelL2 K hK)

theorem lowerVolterraCLM_def (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    lowerVolterraCLM K hK = MeasureTheory.hilbertSchmidtIntegralCLM (lowerKernelL2 K hK) := rfl

theorem upperVolterraCLM_def (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    upperVolterraCLM K hK = MeasureTheory.hilbertSchmidtIntegralCLM (upperKernelL2 K hK) := rfl

/-- Almost-everywhere evaluation of `lowerVolterraCLM K hK u` on `(0, 1)`. -/
theorem coeFn_lowerVolterraCLM {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (lowerVolterraCLM K hK u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∫ y in (0 : ℝ)..x, K x y * u y := by
  have hK_ae := Measure.ae_ae_of_ae_prod (coeFn_lowerKernelL2 hK)
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (lowerKernelL2 K hK) u,
    hK_ae, ae_restrict_mem measurableSet_Ioo] with x hx hKx hxI
  dsimp only [lowerVolterraCLM]; rw [hx]
  have hint_prod : ∫ y, (lowerKernelL2 K hK : ℝ × ℝ → ℝ) (x, y) * (u : ℝ → ℝ) y ∂volIoo =
      ∫ y in Ioo (0 : ℝ) 1, (if y ≤ x then K x y * u y else 0) := by
    refine integral_congr_ae (hKx.mono fun y hy ↦ ?_)
    dsimp [lowerKernelFun] at hy
    dsimp only; rw [hy]; split_ifs <;> ring
  rw [hint_prod]
  have hu_int : IntervalIntegrable (fun y ↦ K x y * (u : ℝ → ℝ) y) volume 0 1 := by
    have hu_mem : MemLp (u : ℝ → ℝ) 2 (volume.restrict (Ioo 0 1)) := Lp.memLp u
    have hK_bd : ContinuousOn (fun y ↦ K x y) (Icc 0 1) :=
      (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_bd
    have hmul : MemLp (fun y ↦ K x y * (u : ℝ → ℝ) y) 2 (volume.restrict (Ioo 0 1)) :=
      MemLp.mono' (hu_mem.norm.const_mul M)
        ((hK.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable u))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right
              (hM y (Ioo_subset_Icc_self hy)) (abs_nonneg _))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (memLp_one_iff_integrable.1 (hmul.mono_exponent (by norm_num)))
  exact intervalIntegral_volIoo_split_lower (fun y ↦ K x y * u y) hu_int hxI

/-- Almost-everywhere evaluation of `upperVolterraCLM K hK u` on `(0, 1)`. -/
theorem coeFn_upperVolterraCLM {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (upperVolterraCLM K hK u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∫ y in x..1, K x y * u y := by
  have hK_ae := Measure.ae_ae_of_ae_prod (coeFn_upperKernelL2 hK)
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (upperKernelL2 K hK) u,
    hK_ae, ae_restrict_mem measurableSet_Ioo] with x hx hKx hxI
  dsimp only [upperVolterraCLM]; rw [hx]
  have hint_prod : ∫ y, (upperKernelL2 K hK : ℝ × ℝ → ℝ) (x, y) * (u : ℝ → ℝ) y ∂volIoo =
      ∫ y in Ioo (0 : ℝ) 1, (if x ≤ y then K x y * u y else 0) := by
    refine integral_congr_ae (hKx.mono fun y hy ↦ ?_)
    dsimp [upperKernelFun] at hy
    dsimp only; rw [hy]; split_ifs <;> ring
  rw [hint_prod]
  have hu_int : IntervalIntegrable (fun y ↦ K x y * (u : ℝ → ℝ) y) volume 0 1 := by
    have hu_mem : MemLp (u : ℝ → ℝ) 2 (volume.restrict (Ioo 0 1)) := Lp.memLp u
    have hK_bd : ContinuousOn (fun y ↦ K x y) (Icc 0 1) :=
      (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_bd
    have hmul : MemLp (fun y ↦ K x y * (u : ℝ → ℝ) y) 2 (volume.restrict (Ioo 0 1)) :=
      MemLp.mono' (hu_mem.norm.const_mul M)
        ((hK.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable u))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right
              (hM y (Ioo_subset_Icc_self hy)) (abs_nonneg _))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (memLp_one_iff_integrable.1 (hmul.mono_exponent (by norm_num)))
  exact intervalIntegral_volIoo_split_upper (fun y ↦ K x y * u y) hu_int hxI

/-- Hilbert-space adjoint of `lowerVolterraCLM K hK` is `upperVolterraCLM (fun x y ↦ K y x)`. -/
theorem adjoint_lowerVolterraCLM {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (hKT : Continuous (Function.uncurry fun x y ↦ K y x)) :
    ContinuousLinearMap.adjoint (lowerVolterraCLM K hK) =
      upperVolterraCLM (fun x y ↦ K y x) hKT := by
  rw [lowerVolterraCLM_def, MeasureTheory.adjoint_hilbertSchmidtIntegralCLM, upperVolterraCLM_def]
  congr 1
  refine MeasureTheory.adjointKernelL2_eq_iff.2 ?_
  have hswap := (Measure.measurePreserving_swap (μ := volIoo)
    (ν := volIoo)).quasiMeasurePreserving.ae_eq_comp (coeFn_lowerKernelL2 hK)
  filter_upwards [hswap, coeFn_upperKernelL2 hKT] with p hp1 hp2
  rw [hp2]; change (lowerKernelL2 K hK : ℝ × ℝ → ℝ) p.swap = _ at hp1
  rw [hp1]; simp [lowerKernelFun, upperKernelFun]

private theorem compKernelL2_lowerKernelL2 {K₁ K₂ K₃ : ℝ → ℝ → ℝ}
    (hK₁ : Continuous (Function.uncurry K₁)) (hK₂ : Continuous (Function.uncurry K₂))
    (hK₃ : Continuous (Function.uncurry K₃))
    (hcomp : ∀ x y : ℝ, 0 < y → y ≤ x → x < 1 → K₃ x y = ∫ z in y..x, K₁ x z * K₂ z y) :
    MeasureTheory.compKernelL2 (lowerKernelL2 K₁ hK₁) (lowerKernelL2 K₂ hK₂) =
      lowerKernelL2 K₃ hK₃ := by
  refine MeasureTheory.compKernelL2_eq_iff.2 ?_
  have h1 := ae_eq_prod_fst_slice_vol (coeFn_lowerKernelL2 hK₁)
  have h2 := ae_eq_prod_snd_slice_vol (coeFn_lowerKernelL2 hK₂)
  have h3 := coeFn_lowerKernelL2 hK₃
  have hprod : volIoo.prod volIoo =
      (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
  have hp_mem : ∀ᵐ p ∂(volIoo.prod volIoo), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [hprod]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [h1, h2, h3, hp_mem] with p hp1 hp2 hp3 hpI
  rw [hp3]
  have hint : ∫ z, (lowerKernelL2 K₁ hK₁ : ℝ × ℝ → ℝ) (p.1, z) *
      (lowerKernelL2 K₂ hK₂ : ℝ × ℝ → ℝ) (z, p.2) ∂volIoo =
      ∫ z in Ioo (0 : ℝ) 1, lowerKernelFun K₁ (p.1, z) * lowerKernelFun K₂ (z, p.2) := by
    refine integral_congr_ae ((hp1.and hp2).mono fun z ⟨hz1, hz2⟩ ↦ ?_)
    dsimp only; rw [hz1, hz2]
  rw [hint, setIntegral_Ioo_eq_interval]
  dsimp [lowerKernelFun]
  split_ifs with hyx
  · rw [hcomp p.1 p.2 hpI.2.1 hyx hpI.1.2]
    let fz : ℝ → ℝ := fun z ↦
      (if z ≤ p.1 then K₁ p.1 z else 0) * (if p.2 ≤ z then K₂ z p.2 else 0)
    have hfz_int : IntervalIntegrable fz volume 0 1 := by
      have hK₁_bd : ContinuousOn (fun z ↦ K₁ p.1 z) (Icc 0 1) :=
        (hK₁.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hK₂_bd : ContinuousOn (fun z ↦ K₂ z p.2) (Icc 0 1) :=
        (hK₂.comp (continuous_id.prodMk continuous_const)).continuousOn
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hK₁_bd
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hK₂_bd
      have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
      have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ 0 ⟨le_rfl, zero_le_one⟩)
      have hmeas : Measurable fz :=
        (Measurable.ite measurableSet_Iic
          (hK₁.comp (continuous_const.prodMk continuous_id)).measurable measurable_const).mul
          (Measurable.ite measurableSet_Ici
            (hK₂.comp (continuous_id.prodMk continuous_const)).measurable measurable_const)
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
      refine ((continuousOn_const :
        ContinuousOn (fun _ : ℝ ↦ M₁ * M₂) (Icc 0 1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hzIcc : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hz
      dsimp [fz]
      split_ifs
      · simpa [abs_mul] using mul_le_mul (hM₁ z hzIcc) (hM₂ z hzIcc) (abs_nonneg _) hM₁_nn
      · simpa using mul_nonneg hM₁_nn hM₂_nn
      · simpa using mul_nonneg hM₁_nn hM₂_nn
      · simpa using mul_nonneg hM₁_nn hM₂_nn
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hfz_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (Icc_subset_uIcc (Ioo_subset_Icc_self hpI.2))))
      (hfz_int.mono_set (uIcc_subset_uIcc
        (Icc_subset_uIcc (Ioo_subset_Icc_self hpI.2)) right_mem_uIcc))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hfz_int.mono_set (uIcc_subset_uIcc
        (Icc_subset_uIcc (Ioo_subset_Icc_self hpI.2))
        (Icc_subset_uIcc (Ioo_subset_Icc_self hpI.1))))
      (hfz_int.mono_set (uIcc_subset_uIcc
        (Icc_subset_uIcc (Ioo_subset_Icc_self hpI.1)) right_mem_uIcc))
    have h0y : ∫ z in (0 : ℝ)..p.2, fz z = 0 := by
      have hz : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) p.2 → fz z = 0 := by
        filter_upwards [volume.ae_ne p.2] with z hne hz
        rw [uIoc_of_le hpI.2.1.le] at hz
        simp [fz, not_le.mpr (lt_of_le_of_ne hz.2 hne)]
      rw [intervalIntegral.integral_congr_ae hz, intervalIntegral.integral_zero]
    have hx1 : ∫ z in p.1..1, fz z = 0 := by
      have hz : ∀ᵐ z ∂volume, z ∈ Ι p.1 1 → fz z = 0 := by
        filter_upwards with z hz
        rw [uIoc_of_le hpI.1.2.le] at hz
        simp [fz, not_le.mpr hz.1]
      rw [intervalIntegral.integral_congr_ae hz, intervalIntegral.integral_zero]
    have hyx_eq : ∫ z in p.2..p.1, fz z = ∫ z in p.2..p.1, K₁ p.1 z * K₂ z p.2 := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun z hz ↦ ?_)
      rw [uIoc_of_le hyx] at hz
      simp [fz, hz.2, hz.1.le]
    change (∫ z in (0 : ℝ)..p.2, fz z) + ∫ z in p.2..1, fz z = ∫ z in (0 : ℝ)..1, fz z at hadj1
    change (∫ z in p.2..p.1, fz z) + ∫ z in p.1..1, fz z = ∫ z in p.2..1, fz z at hadj2
    change ∫ z in (0 : ℝ)..1, fz z = ∫ z in p.2..p.1, K₁ p.1 z * K₂ z p.2
    linarith
  · have hz : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 →
        (if z ≤ p.1 then K₁ p.1 z else 0) * (if p.2 ≤ z then K₂ z p.2 else 0) = 0 := by
      filter_upwards with z _
      split_ifs with h1 h2
      · exact absurd (h2.trans h1) hyx
      · simp
      · simp
      · simp
    change ∫ z in (0 : ℝ)..1, (if z ≤ p.1 then K₁ p.1 z else 0) *
      (if p.2 ≤ z then K₂ z p.2 else 0) = 0
    rw [intervalIntegral.integral_congr_ae hz, intervalIntegral.integral_zero]

/-- Forward Volterra integral operator $(K^a u)(x) = \int_0^x k^a(c; x, y)\,u(y)\,dy$ on
$L^2(0, 1)$. -/
@[expose]
def volterraKaCLM (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  lowerVolterraCLM (kernelKa c) (contDiff_kernelKa c).continuous

/-- Inverse Volterra integral operator $(L^a u)(x) = \int_0^x \ell^a(c; x, y)\,u(y)\,dy$ on
$L^2(0, 1)$. -/
@[expose]
def volterraLaCLM (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  lowerVolterraCLM (kernelLa c) (contDiff_kernelLa c).continuous

/-- Observer forward Volterra integral operator $(K^b u)(x) = \int_x^1 k^b(c; x, y)\,u(y)\,dy$ on
$L^2(0, 1)$. -/
@[expose]
def volterraKbCLM (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  upperVolterraCLM (kernelKb c) (contDiff_kernelKb c).continuous

/-- Observer inverse Volterra integral operator $(L^b u)(x) = \int_x^1 \ell^b(c; x, y)\,u(y)\,dy$
on $L^2(0, 1)$. -/
@[expose]
def volterraLbCLM (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  upperVolterraCLM (kernelLb c) (contDiff_kernelLb c).continuous

theorem volterraKaCLM_def (c : ℝ) :
    volterraKaCLM c = lowerVolterraCLM (kernelKa c) (contDiff_kernelKa c).continuous := rfl

theorem volterraLaCLM_def (c : ℝ) :
    volterraLaCLM c = lowerVolterraCLM (kernelLa c) (contDiff_kernelLa c).continuous := rfl

theorem volterraKbCLM_def (c : ℝ) :
    volterraKbCLM c = upperVolterraCLM (kernelKb c) (contDiff_kernelKb c).continuous := rfl

theorem volterraLbCLM_def (c : ℝ) :
    volterraLbCLM c = upperVolterraCLM (kernelLb c) (contDiff_kernelLb c).continuous := rfl

/-- Adjoint relation $(K^a)^* = K^b$ on $L^2(0, 1)$. -/
theorem adjoint_volterraKaCLM (c : ℝ) :
    ContinuousLinearMap.adjoint (volterraKaCLM c) = volterraKbCLM c :=
  adjoint_lowerVolterraCLM (contDiff_kernelKa c).continuous (contDiff_kernelKb c).continuous

/-- Adjoint relation $(L^a)^* = L^b$ on $L^2(0, 1)$. -/
theorem adjoint_volterraLaCLM (c : ℝ) :
    ContinuousLinearMap.adjoint (volterraLaCLM c) = volterraLbCLM c :=
  adjoint_lowerVolterraCLM (contDiff_kernelLa c).continuous (contDiff_kernelLb c).continuous

/-- Algebraic composition $(I - K^a)(I + L^a) = I$ on $L^2(0, 1)$. -/
theorem id_sub_volterraKaCLM_comp_id_add_volterraLaCLM (c : ℝ) :
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) - volterraKaCLM c).comp
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) + volterraLaCLM c) =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hcomp_kl : (volterraKaCLM c).comp (volterraLaCLM c) =
      volterraLaCLM c - volterraKaCLM c := by
    rw [volterraKaCLM_def, volterraLaCLM_def, lowerVolterraCLM_def, lowerVolterraCLM_def,
      ← MeasureTheory.hilbertSchmidtIntegralCLM_compKernelL2]
    have hKsub : Continuous (Function.uncurry fun x y ↦ kernelLa c x y - kernelKa c x y) :=
      (contDiff_kernelLa c).continuous.sub (contDiff_kernelKa c).continuous
    have hker : MeasureTheory.compKernelL2
        (lowerKernelL2 (kernelKa c) (contDiff_kernelKa c).continuous)
        (lowerKernelL2 (kernelLa c) (contDiff_kernelLa c).continuous) =
        lowerKernelL2 (kernelLa c) (contDiff_kernelLa c).continuous -
          lowerKernelL2 (kernelKa c) (contDiff_kernelKa c).continuous := by
      have hsub := compKernelL2_lowerKernelL2 (contDiff_kernelKa c).continuous
        (contDiff_kernelLa c).continuous hKsub
        (K₃ := fun x y ↦ kernelLa c x y - kernelKa c x y)
        fun x y _ _ _ ↦ kernelLa_sub_kernelKa_eq_integral_ka_la c x y
      rw [hsub]
      refine Lp.ext ?_
      filter_upwards [coeFn_lowerKernelL2 hKsub,
        Lp.coeFn_sub (lowerKernelL2 (kernelLa c) (contDiff_kernelLa c).continuous)
          (lowerKernelL2 (kernelKa c) (contDiff_kernelKa c).continuous),
        coeFn_lowerKernelL2 (contDiff_kernelLa c).continuous,
        coeFn_lowerKernelL2 (contDiff_kernelKa c).continuous]
        with p hp1 hp2 hpL hpK
      rw [hp1, hp2, Pi.sub_apply, hpL, hpK]
      dsimp [lowerKernelFun]; split_ifs <;> ring
    rw [hker, map_sub]
  apply ContinuousLinearMap.ext; intro u
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, map_add]
  have hkl := congrArg (fun T : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ T u) hcomp_kl
  simp only [ContinuousLinearMap.comp_apply, sub_apply] at hkl
  rw [hkl]; abel

/-- Algebraic composition $(I + L^a)(I - K^a) = I$ on $L^2(0, 1)$. -/
theorem id_add_volterraLaCLM_comp_id_sub_volterraKaCLM (c : ℝ) :
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) + volterraLaCLM c).comp
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) - volterraKaCLM c) =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hcomp_lk : (volterraLaCLM c).comp (volterraKaCLM c) =
      volterraLaCLM c - volterraKaCLM c := by
    rw [volterraLaCLM_def, volterraKaCLM_def, lowerVolterraCLM_def, lowerVolterraCLM_def,
      ← MeasureTheory.hilbertSchmidtIntegralCLM_compKernelL2]
    have hKsub : Continuous (Function.uncurry fun x y ↦ kernelLa c x y - kernelKa c x y) :=
      (contDiff_kernelLa c).continuous.sub (contDiff_kernelKa c).continuous
    have hker : MeasureTheory.compKernelL2
        (lowerKernelL2 (kernelLa c) (contDiff_kernelLa c).continuous)
        (lowerKernelL2 (kernelKa c) (contDiff_kernelKa c).continuous) =
        lowerKernelL2 (kernelLa c) (contDiff_kernelLa c).continuous -
          lowerKernelL2 (kernelKa c) (contDiff_kernelKa c).continuous := by
      have hsub := compKernelL2_lowerKernelL2 (contDiff_kernelLa c).continuous
        (contDiff_kernelKa c).continuous hKsub
        (K₃ := fun x y ↦ kernelLa c x y - kernelKa c x y)
        fun x y _ _ _ ↦ kernelLa_sub_kernelKa_eq_integral_la_ka c x y
      rw [hsub]
      refine Lp.ext ?_
      filter_upwards [coeFn_lowerKernelL2 hKsub,
        Lp.coeFn_sub (lowerKernelL2 (kernelLa c) (contDiff_kernelLa c).continuous)
          (lowerKernelL2 (kernelKa c) (contDiff_kernelKa c).continuous),
        coeFn_lowerKernelL2 (contDiff_kernelLa c).continuous,
        coeFn_lowerKernelL2 (contDiff_kernelKa c).continuous]
        with p hp1 hp2 hpL hpK
      rw [hp1, hp2, Pi.sub_apply, hpL, hpK]
      dsimp [lowerKernelFun]; split_ifs <;> ring
    rw [hker, map_sub]
  apply ContinuousLinearMap.ext; intro u
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, map_sub]
  have hlk := congrArg (fun T : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ T u) hcomp_lk
  simp only [ContinuousLinearMap.comp_apply, sub_apply] at hlk
  rw [hlk]; abel

/-- Forward/inverse backstepping continuous linear equivalence on $L^2(0, 1)$, sending
$w \mapsto w - K^a w$ with inverse $\tilde{w} \mapsto \tilde{w} + L^a \tilde{w}$. -/
@[expose]
def backsteppingEquivL2 (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≃L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) where
  toLinearEquiv :=
    { toFun := fun w ↦ w - volterraKaCLM c w
      map_add' := fun u v ↦ by rw [map_add]; abel
      map_smul' := fun r u ↦ by rw [map_smul, RingHom.id_apply, smul_sub]
      invFun := fun w ↦ w + volterraLaCLM c w
      left_inv := fun w ↦ by
        have h := congrArg (fun T : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ T w)
          (id_add_volterraLaCLM_comp_id_sub_volterraKaCLM c)
        simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply,
          ContinuousLinearMap.id_apply] at h
        exact h
      right_inv := fun w ↦ by
        have h := congrArg (fun T : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ T w)
          (id_sub_volterraKaCLM_comp_id_add_volterraLaCLM c)
        simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
          ContinuousLinearMap.id_apply] at h
        exact h }
  continuous_toFun :=
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) -
      volterraKaCLM c).continuous
  continuous_invFun :=
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) +
      volterraLaCLM c).continuous

/-- Observer backstepping continuous linear equivalence on $L^2(0, 1)$, sending
$e^{\tilde{w}} \mapsto e^{\tilde{w}} - K^b e^{\tilde{w}}$ with inverse
$e^w \mapsto e^w + L^b e^w$. -/
@[expose]
def observerBacksteppingEquivL2 (c : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≃L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) where
  toLinearEquiv :=
    { toFun := fun w ↦ w - volterraKbCLM c w
      map_add' := fun u v ↦ by rw [map_add]; abel
      map_smul' := fun r u ↦ by rw [map_smul, RingHom.id_apply, smul_sub]
      invFun := fun w ↦ w + volterraLbCLM c w
      left_inv := fun w ↦ by
        have hadj : ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) +
              volterraLbCLM c).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) -
              volterraKbCLM c)) =
            ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
          rw [← adjoint_volterraLaCLM, ← adjoint_volterraKaCLM, ← ContinuousLinearMap.adjoint_id,
            ← map_add, ← map_sub, ← ContinuousLinearMap.adjoint_comp,
            id_sub_volterraKaCLM_comp_id_add_volterraLaCLM, ContinuousLinearMap.adjoint_id]
        have h := congrArg (fun T : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ T w) hadj
        simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply,
          ContinuousLinearMap.id_apply] at h
        exact h
      right_inv := fun w ↦ by
        have hadj : ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) -
              volterraKbCLM c).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) +
              volterraLbCLM c)) =
            ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
          rw [← adjoint_volterraLaCLM, ← adjoint_volterraKaCLM, ← ContinuousLinearMap.adjoint_id,
            ← map_add, ← map_sub, ← ContinuousLinearMap.adjoint_comp,
            id_add_volterraLaCLM_comp_id_sub_volterraKaCLM, ContinuousLinearMap.adjoint_id]
        have h := congrArg (fun T : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ T w) hadj
        simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
          ContinuousLinearMap.id_apply] at h
        exact h }
  continuous_toFun :=
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) -
      volterraKbCLM c).continuous
  continuous_invFun :=
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) +
      volterraLbCLM c).continuous

@[simp]
theorem backsteppingEquivL2_apply (c : ℝ) (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    backsteppingEquivL2 c w = w - volterraKaCLM c w := rfl

@[simp]
theorem backsteppingEquivL2_symm_apply (c : ℝ) (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (backsteppingEquivL2 c).symm w = w + volterraLaCLM c w := rfl

@[simp]
theorem observerBacksteppingEquivL2_apply (c : ℝ) (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    observerBacksteppingEquivL2 c w = w - volterraKbCLM c w := rfl

@[simp]
theorem observerBacksteppingEquivL2_symm_apply (c : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (observerBacksteppingEquivL2 c).symm w = w + volterraLbCLM c w := rfl

private theorem norm_sq_L2_prod_eq_integral (K : Lp ℝ 2 (volIoo.prod volIoo)) :
    ‖K‖ ^ 2 = ∫ p : ℝ × ℝ, (K p) ^ 2 ∂(volIoo.prod volIoo) := by
  have h := L2.inner_def (𝕜 := ℝ) K K
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp [sq]

private theorem norm_kernelL2_le_of_pointwise {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
      |K x y| ≤ c / 2 * x * Real.exp (c * (x ^ 2 - y ^ 2) / 4)) :
    ‖lowerKernelL2 K hK‖ ≤
      √(c * Real.pi / 8) *
        (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ^ ((1 : ℝ) / 2) := by
  have hprod : volIoo.prod volIoo =
      (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
  have hmem : ∀ᵐ p ∂(volIoo.prod volIoo), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [hprod]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  let f : ℝ → ℝ := fun x ↦ (c / 2) ^ 2 * Real.exp (c * x ^ 2 / 4) ^ 2
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(c * y ^ 2 / 4)) ^ 2
  have hf_int : Integrable f volIoo :=
    ((by fun_prop : Continuous f).continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg_int : Integrable g volIoo :=
    ((by fun_prop : Continuous g).continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfg_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (volIoo.prod volIoo) :=
    hf_int.mul_prod hg_int
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ (lowerKernelL2 K hK p) ^ 2) (volIoo.prod volIoo) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (lowerKernelL2 K hK)).integrable_sq
  have hmono : ∫ p : ℝ × ℝ, (lowerKernelL2 K hK p) ^ 2 ∂(volIoo.prod volIoo) ≤
      ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(volIoo.prod volIoo) := by
    refine integral_mono_ae hK_int hfg_int ?_
    filter_upwards [coeFn_lowerKernelL2 hK, hmem] with p hp hpm
    rw [hp]
    dsimp [lowerKernelFun]
    split_ifs with hyx
    · have hp1' : p.1 ≤ 1 := hpm.1.2.le
      have hp2 : 0 ≤ p.2 := hpm.2.1.le
      have h1 : |K p.1 p.2| ≤
          c / 2 * Real.exp (c * p.1 ^ 2 / 4) * Real.exp (-(c * p.2 ^ 2 / 4)) := by
        have h0 := hbd p.1 p.2 hp2 hyx hp1'
        have hexp : Real.exp (c * (p.1 ^ 2 - p.2 ^ 2) / 4) =
            Real.exp (c * p.1 ^ 2 / 4) * Real.exp (-(c * p.2 ^ 2 / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp] at h0
        calc |K p.1 p.2|
            ≤ c / 2 * p.1 * (Real.exp (c * p.1 ^ 2 / 4) * Real.exp (-(c * p.2 ^ 2 / 4))) := h0
          _ ≤ c / 2 * 1 * (Real.exp (c * p.1 ^ 2 / 4) * Real.exp (-(c * p.2 ^ 2 / 4))) := by
              gcongr
          _ = c / 2 * Real.exp (c * p.1 ^ 2 / 4) * Real.exp (-(c * p.2 ^ 2 / 4)) := by ring
      have hsq : (K p.1 p.2) ^ 2 ≤
          (c / 2 * Real.exp (c * p.1 ^ 2 / 4) * Real.exp (-(c * p.2 ^ 2 / 4))) ^ 2 := by
        rw [← sq_abs (K p.1 p.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [f, g, mul_pow, mul_assoc] using hsq
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hprod_mul : ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(volIoo.prod volIoo) =
      (∫ x, f x ∂volIoo) * (∫ y, g y ∂volIoo) :=
    MeasureTheory.integral_prod_mul f g
  have hf_val : ∫ x, f x ∂volIoo =
      (c / 2) ^ 2 * (√(Real.pi / (2 * c)) * Real.erfi √(c / 2)) := by
    rw [setIntegral_Ioo_eq_interval, show (fun x ↦ f x) =
      fun x ↦ (c / 2) ^ 2 * Real.exp (c * x ^ 2 / 4) ^ 2 from rfl,
      intervalIntegral.integral_const_mul, integral_exp_mul_sq_div_four_sq hc]
  have hg_val : ∫ y, g y ∂volIoo = √(Real.pi / (2 * c)) * TauCeti.Real.erf √(c / 2) := by
    rw [setIntegral_Ioo_eq_interval]; exact integral_exp_neg_mul_sq_div_four_sq hc
  have hsq_bound : ‖lowerKernelL2 K hK‖ ^ 2 ≤
      (c * Real.pi / 8) * (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) := by
    rw [norm_sq_L2_prod_eq_integral]
    refine hmono.trans_eq ?_
    rw [hprod_mul, hf_val, hg_val]
    have hsq_pi : √(Real.pi / (2 * c)) * √(Real.pi / (2 * c)) = Real.pi / (2 * c) := by
      rw [← sq, Real.sq_sqrt (by positivity)]
    calc (c / 2) ^ 2 * (√(Real.pi / (2 * c)) * Real.erfi √(c / 2)) *
          (√(Real.pi / (2 * c)) * TauCeti.Real.erf √(c / 2))
        = (c / 2) ^ 2 * (√(Real.pi / (2 * c)) * √(Real.pi / (2 * c))) *
            (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) := by ring
      _ = (c / 2) ^ 2 * (Real.pi / (2 * c)) *
            (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) := by rw [hsq_pi]
      _ = (c * Real.pi / 8) * (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) := by
          field_simp [hc.ne']; ring
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
  conv_rhs at hsqrt => rhs; rw [Real.sqrt_eq_rpow]
  exact hsqrt

/-- Hilbert--Schmidt operator-norm bound on `volterraKaCLM c` in terms of `erfi` and `erf`
for `c > 0`. -/
theorem norm_volterraKaCLM_le {c : ℝ} (hc : 0 < c) :
    ‖volterraKaCLM c‖ ≤
      √(c * Real.pi / 8) *
        (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ^ ((1 : ℝ) / 2) := by
  rw [volterraKaCLM_def, lowerVolterraCLM_def]
  exact (MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le _).trans
    (norm_kernelL2_le_of_pointwise (contDiff_kernelKa c).continuous hc
      fun _ _ hy hyx _ ↦ abs_kernelKa_le hc.le hy hyx)

/-- Hilbert--Schmidt operator-norm bound on `volterraLaCLM c` in terms of `erfi` and `erf`
for `c > 0`. -/
theorem norm_volterraLaCLM_le {c : ℝ} (hc : 0 < c) :
    ‖volterraLaCLM c‖ ≤
      √(c * Real.pi / 8) *
        (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ^ ((1 : ℝ) / 2) := by
  rw [volterraLaCLM_def, lowerVolterraCLM_def]
  exact (MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le _).trans
    (norm_kernelL2_le_of_pointwise (contDiff_kernelLa c).continuous hc
      fun _ _ hy hyx _ ↦ abs_kernelLa_le hc.le hy hyx)

/-- Hilbert–Schmidt norm bound on `volterraKbCLM c` for `c > 0`. -/
theorem norm_volterraKbCLM_le {c : ℝ} (hc : 0 < c) :
    ‖volterraKbCLM c‖ ≤
      √(c * Real.pi / 8) *
        (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ^ ((1 : ℝ) / 2) := by
  rw [← adjoint_volterraKaCLM, LinearIsometryEquiv.norm_map]
  exact norm_volterraKaCLM_le hc

/-- Hilbert–Schmidt norm bound on `volterraLbCLM c` for `c > 0`. -/
theorem norm_volterraLbCLM_le {c : ℝ} (hc : 0 < c) :
    ‖volterraLbCLM c‖ ≤
      √(c * Real.pi / 8) *
        (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ^ ((1 : ℝ) / 2) := by
  rw [← adjoint_volterraLaCLM, LinearIsometryEquiv.norm_map]
  exact norm_volterraLaCLM_le hc

/-- The function $y \mapsto \partial_x k^a(o_2; 1, y)$ as an element of $L^2(0, 1)$. -/
def kernelKaDerivXAtOneL2 (o₂ : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (((contDiff_pderivX (contDiff_kernelKa o₂)).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).toLp
    (fun y ↦ pderivX (kernelKa o₂) 1 y)

/-- Pointwise a.e. identification of `kernelKaDerivXAtOneL2 o₂` on `(0, 1)`. -/
theorem kernelKaDerivXAtOneL2_coeFn_ae (o₂ : ℝ) :
    (kernelKaDerivXAtOneL2 o₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun y ↦ pderivX (kernelKa o₂) 1 y :=
  (((contDiff_pderivX (contDiff_kernelKa o₂)).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).coeFn_toLp

/-- Explicit $L^2(0, 1)$ norm bound on $y \mapsto \partial_x k^a(o_2; 1, y)$ for `o₂ > 0`. -/
theorem norm_kernelKaDerivXAtOneL2_le {o₂ : ℝ} (ho₂ : 0 < o₂) :
    ‖kernelKaDerivXAtOneL2 o₂‖ ≤
      (o₂ / 2) * (1 + o₂ / 2) * Real.exp (o₂ / 4) *
        (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) ^ ((1 : ℝ) / 2) := by
  have hmem : MemLp (fun y ↦ pderivX (kernelKa o₂) 1 y) 2 volIoo :=
    ((contDiff_pderivX (contDiff_kernelKa o₂)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  let C : ℝ := o₂ / 2 * (1 + o₂ / 2) * Real.exp (o₂ / 4)
  have hC : 0 ≤ C := by positivity
  have hL2_sq : ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 =
      ∫ y in Ioo (0 : ℝ) 1, (kernelKaDerivXAtOneL2 o₂ y) ^ 2 := by
    have h := L2.inner_def (𝕜 := ℝ) (kernelKaDerivXAtOneL2 o₂) (kernelKaDerivXAtOneL2 o₂)
    rw [real_inner_self_eq_norm_sq] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [sq]
  have hRHS_int : Integrable (fun y ↦ C ^ 2 * Real.exp (-(o₂ * y ^ 2 / 4)) ^ 2) volIoo :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      C ^ 2 * Real.exp (-(o₂ * y ^ 2 / 4)) ^ 2).continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have hLHS_int : Integrable (fun y ↦ (kernelKaDerivXAtOneL2 o₂ y) ^ 2) volIoo := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (kernelKaDerivXAtOneL2 o₂)).integrable_sq
  have hmono : ∫ y in Ioo (0 : ℝ) 1, (kernelKaDerivXAtOneL2 o₂ y) ^ 2 ≤
      ∫ y in Ioo (0 : ℝ) 1, C ^ 2 * Real.exp (-(o₂ * y ^ 2 / 4)) ^ 2 := by
    refine integral_mono_ae hLHS_int hRHS_int ?_
    filter_upwards [hmem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    change (kernelKaDerivXAtOneL2 o₂ : ℝ → ℝ) y = pderivX (kernelKa o₂) 1 y at hy
    rw [hy]
    have hbd := abs_pderivX_kernelKa_at_one_le ho₂.le hyI.1.le hyI.2.le
    rw [← sq_abs (pderivX (kernelKa o₂) 1 y), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hRHS_val : ∫ y in Ioo (0 : ℝ) 1, C ^ 2 * Real.exp (-(o₂ * y ^ 2 / 4)) ^ 2 =
      C ^ 2 * (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) := by
    rw [setIntegral_Ioo_eq_interval, intervalIntegral.integral_const_mul,
      integral_exp_neg_mul_sq_div_four_sq ho₂]
  have hsq : ‖kernelKaDerivXAtOneL2 o₂‖ ^ 2 ≤
      C ^ 2 * (√(Real.pi / (2 * o₂)) * TauCeti.Real.erf √(o₂ / 2)) := by
    rw [hL2_sq]; exact hmono.trans_eq hRHS_val
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hsqrt
  conv_rhs at hsqrt => rhs; rw [Real.sqrt_eq_rpow]
  exact hsqrt

end L2Volterra

end Papers.arxiv_2309_00093

end
