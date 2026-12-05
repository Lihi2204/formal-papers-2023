module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Benslimane, Nazih Abderrazzak Gadhi,
   "Comments on "Necessary optimality conditions of an optimization problem governed by a double
   phase PDE"", arXiv:2312.09142, https://arxiv.org/abs/2312.09142. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09142.OperatorComparison
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Concrete Nontrivial Weak Solution Witness for the Pseudo-Double Phase Problem

This module constructs an explicit, nontrivial weak solution in the solution set `\psi(f)` of the
pseudo-double phase problem `\eqref{bbg}` from `arXiv:2312.09142` (Section 2, lines 231--245),
demonstrating non-vacuity of `IsWeakPseudoDoublePhaseSol` and `pseudoDoublePhaseSolSet` on a
genuine bounded domain:

- On `\Omega = (0, 1) \subset \mathbb{R}` (`n = 1`) with exponents `p = 3 > q = 2`, weight
  `\mu \equiv 1`, and source `f(x) = 4|1 - 2x| + 2`, the smooth profile `u(x) = x(1 - x)` belongs
  to `\mathcal{W}_0^{1,3}(\Omega) \setminus \{0\}` and satisfies
  `-\partial_x(|\partial_x u|\partial_x u + \partial_x u) = 4|1 - 2x| + 2` weakly against every test
  function `\varphi \in \mathcal{W}_0^{1,3}(\Omega)`.

## Main declarations

- `Papers.arxiv_2312_09142.exists_nontrivial_weakPseudoDoublePhaseSol_unitInterval`

## Source correspondence

- `main.tex`:
  - Lines 231--245: `exists_nontrivial_weakPseudoDoublePhaseSol_unitInterval`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_09142

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Explicit Nontrivial Weak Solution on `(0, 1)` (`main.tex` lines 231--245) -/

section Witness

private theorem unitInterval_flux_green
    (Omega : Opens (EuclideanSpace ℝ (Fin 1)))
    (K : Set (EuclideanSpace ℝ (Fin 1))) (hK_comp : IsCompact K)
    (hK_bound : ∀ x ∈ K, 0 ≤ x 0 ∧ x 0 ≤ 1)
    (hΩK : (Omega : Set (EuclideanSpace ℝ (Fin 1))) ⊆ K)
    (u_cl : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hdu_cl : ∀ y : EuclideanSpace ℝ (Fin 1), partialDeriv u_cl 0 y = 1 - 2 * y 0)
    (ψ : 𝓓(Omega, ℝ)) :
    (∑ i : Fin 1, ∫ x in Omega,
      (signedRpow 3 (partialDeriv u_cl i x) + (1 : ℝ) * signedRpow 2 (partialDeriv u_cl i x)) *
        partialDeriv (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) i x) =
    ∫ x in Omega, (4 * |1 - 2 * x 0| + 2) * (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x := by
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 fun i : Fin 1 ↦
      signedRpow 3 (partialDeriv u_cl i y) + (1 : ℝ) * signedRpow 2 (partialDeriv u_cl i y)
  let A0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ |1 - 2 * y 0| * (1 - 2 * y 0) + (1 - 2 * y 0)
  have hA_eq : A = A0 := by
    ext y i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [A, A0, hdu_cl, signedRpow_def]
    have h32 : (3 : ℝ) - 2 = (1 : ℝ) := by norm_num
    have h22 : (2 : ℝ) - 2 = (0 : ℝ) := by norm_num
    rw [h32, h22, Real.rpow_one, Real.rpow_zero]
    ring
  have hderiv_abs : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ |s| * s) (2 * |t|) t := by
    intro t
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hev : (fun s : ℝ ↦ |s| * s) =ᶠ[𝓝 t] fun s ↦ (-s) * s := by
        filter_upwards [eventually_lt_nhds hneg] with s hs
        rw [abs_of_neg hs]
      refine (((hasDerivAt_id t).neg.mul (hasDerivAt_id t)).congr_of_eventuallyEq
        hev).congr_deriv ?_
      simp [abs_of_neg hneg]
      ring
    · rw [hasDerivAt_iff_tendsto_slope]
      have hslope : slope (fun s : ℝ ↦ |s| * s) 0 = fun s ↦ |s| := by
        ext s
        rcases eq_or_ne s 0 with rfl | hs
        · simp [slope]
        · rw [slope_def_field]
          simp only [sub_zero, abs_zero, zero_mul]
          field_simp [hs]
      rw [hslope]
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · have hev : (fun s : ℝ ↦ |s| * s) =ᶠ[𝓝 t] fun s ↦ s * s := by
        filter_upwards [eventually_gt_nhds hpos] with s hs
        rw [abs_of_pos hs]
      refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_of_eventuallyEq
        hev).congr_deriv ?_
      simp [abs_of_pos hpos]
      ring
  have htot : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ |1 - 2 * y 0| * (1 - 2 * y 0) + (1 - 2 * y 0))
        (((2 * |1 - 2 * x 0| + 1) * (-2 : ℝ)) •
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0)) x := by
    intro x
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0) x :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - 2 * y 0)
        ((-2 : ℝ) •
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0)) x := by
      refine ((hasFDerivAt_const (1 : ℝ) x).sub (hp0.const_mul (2 : ℝ))).congr_fderiv ?_
      ext v
      simp
    refine (((hderiv_abs (1 - 2 * x 0)).comp_hasFDerivAt x hlin).add hlin).congr_fderiv ?_
    ext v
    simp
    ring
  have hvec : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt A0
        ((PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.pi fun _ : Fin 1 ↦
            ((2 * |1 - 2 * x 0| + 1) * (-2 : ℝ)) •
              (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0)))) x := by
    intro x
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 1 ↦ ℝ)).symm.hasFDerivAt.comp x ?_
    exact hasFDerivAt_pi.mpr fun _ ↦ htot x
  have hA_diff : ∀ x : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ A x := by
    intro x
    rw [hA_eq]
    exact (hvec x).differentiableAt
  have hA_cont : Continuous A := Differentiable.continuous hA_diff
  have hA_fderiv_loc : LocallyIntegrableOn (fderiv ℝ A) Omega volume := by
    have hbd : ∀ x ∈ K, ‖fderiv ℝ A x‖ ≤ 6 := by
      intro x hx
      rw [hA_eq, (hvec x).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, EuclideanSpace.norm_eq,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp only [ContinuousLinearMap.pi_apply, FunLike.coe_smul,
        Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_mul, abs_abs]
      have hx0 := hK_bound x hx
      have habs_x : |1 - 2 * x 0| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx0.1, hx0.2]
      have habs_c : |2 * |1 - 2 * x 0| + 1| ≤ 3 := by
        rw [abs_of_nonneg (by positivity)]
        linarith
      have hv : |v 0| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le v 0
      calc
        |2 * |1 - 2 * x 0| + 1| * |-2| * |v 0| ≤ 3 * 2 * ‖v‖ := by
          have h2 : |-2| = (2 : ℝ) := by norm_num
          rw [h2]
          gcongr
        _ = 6 * ‖v‖ := by ring
    have hintK : IntegrableOn (fderiv ℝ A) K volume := by
      have haes : AEStronglyMeasurable (fderiv ℝ A) (volume.restrict K) :=
        (measurable_fderiv ℝ A).aestronglyMeasurable
      refine IntegrableOn.of_bound hK_comp.measure_lt_top haes 6 ?_
      rw [ae_restrict_iff' hK_comp.measurableSet]
      exact ae_of_all _ hbd
    exact (hintK.mono_set hΩK).locallyIntegrableOn
  refine pseudoDoublePhaseOp_green_testFunction
    (fun x _ ↦ hA_diff x) hA_cont.continuousOn hA_fderiv_loc ?_ ψ
  intro x _
  rw [pseudoDoublePhaseOp_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hflux_eq :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        signedRpow 3 (partialDeriv u_cl 0 y) + (1 : ℝ) * signedRpow 2 (partialDeriv u_cl 0 y)) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ |1 - 2 * y 0| * (1 - 2 * y 0) + (1 - 2 * y 0) := by
    ext y
    simp only [hdu_cl, signedRpow_def]
    have h32 : (3 : ℝ) - 2 = (1 : ℝ) := by norm_num
    have h22 : (2 : ℝ) - 2 = (0 : ℝ) := by norm_num
    rw [h32, h22, Real.rpow_one, Real.rpow_zero]
    ring
  rw [hflux_eq, partialDeriv_def, (htot x).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, PiLp.single_apply,
    ite_true, smul_eq_mul]
  ring

private theorem unitInterval_isClosed_weakEq
    (Omega : Opens (EuclideanSpace ℝ (Fin 1)))
    (hΩ_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 1))), 0 < x 0 ∧ x 0 < 1)
    (hΩ_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))))
    (h3 : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)))
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal 3))
    (hweak_du : weakPartialDeriv u 0 =ᵐ[volume.restrict Omega] fun y ↦ 1 - 2 * y 0) :
    IsClosed
      {φw : TauCeti.W1p volume Omega (ENNReal.ofReal 3) |
        (∫ x in Omega,
          (signedRpow 3 (weakPartialDeriv u 0 x) +
            (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
            ((TauCeti.W1p.gradient φw x) 0)) =
        ∫ x in Omega, (4 * |1 - 2 * x 0| + 2) * (TauCeti.W1p.value φw x)} := by
  have := h3
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 4 * |1 - 2 * x 0| + 2
  have hflux_ae :
      (fun x ↦ signedRpow 3 (weakPartialDeriv u 0 x) +
        (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) =ᵐ[volume.restrict Omega]
      fun x ↦ |1 - 2 * x 0| * (1 - 2 * x 0) + (1 - 2 * x 0) := by
    filter_upwards [hweak_du] with x hx
    rw [hx, signedRpow_def, signedRpow_two]
    have h32 : (3 : ℝ) - 2 = (1 : ℝ) := by norm_num
    rw [h32, Real.rpow_one, one_mul]
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hflux_memLp : MemLp
      (fun x ↦ signedRpow 3 (weakPartialDeriv u 0 x) +
        (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x))
      (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Omega) := by
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ |1 - 2 * x 0| * (1 - 2 * x 0) + (1 - 2 * x 0)) := by
      have hp0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).continuous
      fun_prop
    have hmemK : MemLp
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ |1 - 2 * x 0| * (1 - 2 * x 0) + (1 - 2 * x 0))
        (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Omega) := by
      refine MemLp.of_bound hcont.aestronglyMeasurable 2 ?_
      rw [ae_restrict_iff' Omega.isOpen.measurableSet]
      refine ae_of_all _ fun x hx ↦ ?_
      have hx0 := hΩ_bound x hx
      rw [Real.norm_eq_abs]
      have habs1 : |1 - 2 * x 0| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx0.1, hx0.2]
      have habs2 : |(|1 - 2 * x 0| * (1 - 2 * x 0))| ≤ 1 := by
        rw [abs_mul, abs_abs]
        nlinarith [abs_nonneg (1 - 2 * x 0)]
      exact (abs_add_le _ _).trans (by linarith)
    exact hmemK.ae_eq hflux_ae.symm
  have hf_memLp : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Omega) := by
    have hcont : Continuous f := by
      have hp0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).continuous
      fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable 8 ?_
    rw [ae_restrict_iff' Omega.isOpen.measurableSet]
    refine ae_of_all _ fun x hx ↦ ?_
    have hx0 := hΩ_bound x hx
    rw [Real.norm_eq_abs, abs_le]
    simp only [f]
    have habs1 : |1 - 2 * x 0| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hx0.1, hx0.2], by linarith [hx0.1, hx0.2]⟩
    constructor <;> linarith [abs_nonneg (1 - 2 * x 0)]
  have hholder : ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal 3) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let Cmeas : ℝ :=
    ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal)).toReal
  let lhsFn : TauCeti.W1p volume Omega (ENNReal.ofReal 3) → ℝ := fun φw ↦
    ∫ x in Omega,
      (signedRpow 3 (weakPartialDeriv u 0 x) + (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
        ((TauCeti.W1p.gradient φw x) 0)
  let rhsFn : TauCeti.W1p volume Omega (ENNReal.ofReal 3) → ℝ := fun φw ↦
    ∫ x in Omega, f x * (TauCeti.W1p.value φw x)
  have hlhs_cont : Continuous lhsFn := by
    have hlin : IsLinearMap ℝ lhsFn := by
      refine ⟨fun a b ↦ ?_, fun c a ↦ ?_⟩
      · have hae : (fun x ↦
            (signedRpow 3 (weakPartialDeriv u 0 x) +
              (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
              ((TauCeti.W1p.gradient (a + b) x) 0)) =ᵐ[volume.restrict Omega]
            fun x ↦
              (signedRpow 3 (weakPartialDeriv u 0 x) +
                (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
                ((TauCeti.W1p.gradient a x) 0) +
              (signedRpow 3 (weakPartialDeriv u 0 x) +
                (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
                ((TauCeti.W1p.gradient b x) 0) := by
          filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient a)
            (TauCeti.W1p.gradient b)] with x hx
          rw [TauCeti.W1p.gradient_add, hx]
          simp only [Pi.add_apply, PiLp.add_apply]
          ring
        have hga : MemLp (fun x ↦ (TauCeti.W1p.gradient a x) 0) (ENNReal.ofReal 3)
            (volume.restrict Omega) :=
          (Lp.memLp (TauCeti.W1p.gradient a)).norm.mono'
            ((PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞)
              (fun _ : Fin 1 ↦ ℝ) 0).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable _))
            (ae_of_all _ fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient a x) 0)
        have hgb : MemLp (fun x ↦ (TauCeti.W1p.gradient b x) 0) (ENNReal.ofReal 3)
            (volume.restrict Omega) :=
          (Lp.memLp (TauCeti.W1p.gradient b)).norm.mono'
            ((PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞)
              (fun _ : Fin 1 ↦ ℝ) 0).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable _))
            (ae_of_all _ fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient b x) 0)
        dsimp only [lhsFn]
        rw [integral_congr_ae hae]
        exact integral_add (hflux_memLp.integrable_mul hga) (hflux_memLp.integrable_mul hgb)
      · have hae : (fun x ↦
            (signedRpow 3 (weakPartialDeriv u 0 x) +
              (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
              ((TauCeti.W1p.gradient (c • a) x) 0)) =ᵐ[volume.restrict Omega]
            fun x ↦ c *
              ((signedRpow 3 (weakPartialDeriv u 0 x) +
                (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
                ((TauCeti.W1p.gradient a x) 0)) := by
          have hgsmul : TauCeti.W1p.gradient (c • a) = c • TauCeti.W1p.gradient a := by
            simp [← TauCeti.W1p.gradientL_apply]
          filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient a)] with x hx
          rw [hgsmul, hx]
          simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        dsimp only [lhsFn]
        rw [integral_congr_ae hae, integral_const_mul, smul_eq_mul]
    refine (LinearMap.mkContinuousOfExistsBound (hlin.mk') ⟨2 * Cmeas, fun φw ↦ ?_⟩).continuous
    have hgaes : AEStronglyMeasurable (fun x ↦ (TauCeti.W1p.gradient φw x) 0)
        (volume.restrict Omega) :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞)
        (fun _ : Fin 1 ↦ ℝ) 0).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)
    have hgm : MemLp (fun x ↦ (TauCeti.W1p.gradient φw x) 0) (ENNReal.ofReal 3)
        (volume.restrict Omega) :=
      (Lp.memLp (TauCeti.W1p.gradient φw)).norm.mono' hgaes
        (ae_of_all _ fun x ↦ PiLp.norm_apply_le (TauCeti.W1p.gradient φw x) 0)
    have hpt : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))),
        ‖(signedRpow 3 (weakPartialDeriv u 0 x) + (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
          ((TauCeti.W1p.gradient φw x) 0)‖ ≤
        2 * ‖(TauCeti.W1p.gradient φw x) 0‖ := by
      rw [ae_restrict_iff' Omega.isOpen.measurableSet]
      filter_upwards [ae_restrict_iff' Omega.isOpen.measurableSet |>.mp hflux_ae] with x hx hxΩ
      have hx0 := hΩ_bound x hxΩ
      rw [norm_mul, hx hxΩ]
      have habs1 : |1 - 2 * x 0| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx0.1, hx0.2]
      have habs2 : |(|1 - 2 * x 0| * (1 - 2 * x 0))| ≤ 1 := by
        rw [abs_mul, abs_abs]
        nlinarith [abs_nonneg (1 - 2 * x 0)]
      have hbd2 : ‖|1 - 2 * x 0| * (1 - 2 * x 0) + (1 - 2 * x 0)‖ ≤ 2 := by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right hbd2 (norm_nonneg _)
    have h13 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by norm_num
    have hmeas_ne :
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    calc
      ‖lhsFn φw‖ ≤ ∫ x in Omega,
          ‖(signedRpow 3 (weakPartialDeriv u 0 x) +
            (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
            ((TauCeti.W1p.gradient φw x) 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Omega, 2 * ‖(TauCeti.W1p.gradient φw x) 0‖ :=
        integral_mono_ae (hflux_memLp.integrable_mul hgm).norm
          (((hgm.integrable (by norm_num)).norm).const_mul 2) hpt
      _ = 2 * ∫ x in Omega, ‖(TauCeti.W1p.gradient φw x) 0‖ := integral_const_mul _ _
      _ = 2 * (eLpNorm (fun x ↦ (TauCeti.W1p.gradient φw x) 0) 1
            (volume.restrict Omega)).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hgaes, ← eLpNorm_one_eq_lintegral_eNorm hgaes]
      _ ≤ 2 * (eLpNorm (fun x ↦ (TauCeti.W1p.gradient φw x) 0) (ENNReal.ofReal 3)
            (volume.restrict Omega) *
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal)).toReal := by
        gcongr
        · exact ENNReal.mul_ne_top hgm.eLpNorm_ne_top hmeas_ne
        · exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ h13 hgaes
      _ = 2 * Cmeas *
          (eLpNorm (fun x ↦ (TauCeti.W1p.gradient φw x) 0) (ENNReal.ofReal 3)
            (volume.restrict Omega)).toReal := by
        rw [ENNReal.toReal_mul]
        dsimp only [Cmeas]
        ring
      _ ≤ 2 * Cmeas * ‖TauCeti.W1p.gradient φw‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        refine eLpNorm_mono hgaes fun x ↦ ?_
        rw [Real.norm_eq_abs]
        exact PiLp.norm_apply_le (TauCeti.W1p.gradient φw x) 0
      _ ≤ 2 * Cmeas * ‖φw‖ := by
        gcongr
        exact TauCeti.W1p.norm_gradient_le φw
  have hrhs_cont : Continuous rhsFn := by
    have hlin : IsLinearMap ℝ rhsFn := by
      refine ⟨fun a b ↦ ?_, fun c a ↦ ?_⟩
      · have hae : (fun x ↦ f x * (TauCeti.W1p.value (a + b) x)) =ᵐ[volume.restrict Omega]
            fun x ↦ f x * (TauCeti.W1p.value a x) + f x * (TauCeti.W1p.value b x) := by
          have hvadd : TauCeti.W1p.value (a + b) = TauCeti.W1p.value a + TauCeti.W1p.value b := by
            simp [← TauCeti.W1p.valueL_apply]
          filter_upwards [Lp.coeFn_add (TauCeti.W1p.value a) (TauCeti.W1p.value b)] with x hx
          rw [hvadd, hx]
          simp only [Pi.add_apply]
          ring
        dsimp only [rhsFn]
        rw [integral_congr_ae hae]
        exact integral_add (hf_memLp.integrable_mul (Lp.memLp (TauCeti.W1p.value a)))
          (hf_memLp.integrable_mul (Lp.memLp (TauCeti.W1p.value b)))
      · have hae : (fun x ↦ f x * (TauCeti.W1p.value (c • a) x)) =ᵐ[volume.restrict Omega]
            fun x ↦ c * (f x * (TauCeti.W1p.value a x)) := by
          have hvsmul : TauCeti.W1p.value (c • a) = c • TauCeti.W1p.value a := by
            simp [← TauCeti.W1p.valueL_apply]
          filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value a)] with x hx
          rw [hvsmul, hx]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        dsimp only [rhsFn]
        rw [integral_congr_ae hae, integral_const_mul, smul_eq_mul]
    refine (LinearMap.mkContinuousOfExistsBound (hlin.mk') ⟨8 * Cmeas, fun φw ↦ ?_⟩).continuous
    have hvaes : AEStronglyMeasurable
        (TauCeti.W1p.value φw : EuclideanSpace ℝ (Fin 1) → ℝ) (volume.restrict Omega) :=
      Lp.aestronglyMeasurable _
    have hpt : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))),
        ‖f x * (TauCeti.W1p.value φw x)‖ ≤ 8 * ‖TauCeti.W1p.value φw x‖ := by
      rw [ae_restrict_iff' Omega.isOpen.measurableSet]
      refine ae_of_all _ fun x hxΩ ↦ ?_
      have hx0 := hΩ_bound x hxΩ
      rw [norm_mul]
      have hf8 : ‖f x‖ ≤ 8 := by
        rw [Real.norm_eq_abs, abs_le]
        simp only [f]
        have habs1 : |1 - 2 * x 0| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hx0.1, hx0.2], by linarith [hx0.1, hx0.2]⟩
        constructor <;> linarith [abs_nonneg (1 - 2 * x 0)]
      exact mul_le_mul_of_nonneg_right hf8 (norm_nonneg _)
    have h13 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by norm_num
    have hmeas_ne :
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    calc
      ‖rhsFn φw‖ ≤ ∫ x in Omega, ‖f x * (TauCeti.W1p.value φw x)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x in Omega, 8 * ‖TauCeti.W1p.value φw x‖ :=
        integral_mono_ae (hf_memLp.integrable_mul (Lp.memLp _)).norm
          ((((Lp.memLp (TauCeti.W1p.value φw)).integrable (by norm_num)).norm).const_mul 8) hpt
      _ = 8 * ∫ x in Omega, ‖TauCeti.W1p.value φw x‖ := integral_const_mul _ _
      _ = 8 * (eLpNorm (TauCeti.W1p.value φw : EuclideanSpace ℝ (Fin 1) → ℝ) 1
            (volume.restrict Omega)).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hvaes, ← eLpNorm_one_eq_lintegral_eNorm hvaes]
      _ ≤ 8 * (eLpNorm (TauCeti.W1p.value φw : EuclideanSpace ℝ (Fin 1) → ℝ) (ENNReal.ofReal 3)
            (volume.restrict Omega) *
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))) Set.univ) ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal 3).toReal)).toReal := by
        gcongr
        · exact ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hmeas_ne
        · exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ h13 hvaes
      _ = 8 * Cmeas * ‖TauCeti.W1p.value φw‖ := by
        rw [ENNReal.toReal_mul, ← Lp.norm_def]
        dsimp only [Cmeas]
        ring
      _ ≤ 8 * Cmeas * ‖φw‖ := by
        gcongr
        exact TauCeti.W1p.norm_value_le φw
  exact isClosed_eq hlhs_cont hrhs_cont

private theorem unitInterval_testFunction_mem
    (Omega : Opens (EuclideanSpace ℝ (Fin 1)))
    (K : Set (EuclideanSpace ℝ (Fin 1))) (hK_comp : IsCompact K)
    (hK_bound : ∀ x ∈ K, 0 ≤ x 0 ∧ x 0 ≤ 1)
    (hΩK : (Omega : Set (EuclideanSpace ℝ (Fin 1))) ⊆ K)
    (u_cl : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hdu_cl : ∀ y : EuclideanSpace ℝ (Fin 1), partialDeriv u_cl 0 y = 1 - 2 * y 0)
    (h3 : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)))
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal 3))
    (hweak_du : weakPartialDeriv u 0 =ᵐ[volume.restrict Omega] fun y ↦ 1 - 2 * y 0)
    (ψ : 𝓓(Omega, ℝ)) :
    TauCeti.W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal 3) ψ ∈
      {φw : TauCeti.W1p volume Omega (ENNReal.ofReal 3) |
        (∫ x in Omega,
          (signedRpow 3 (weakPartialDeriv u 0 x) +
            (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
            ((TauCeti.W1p.gradient φw x) 0)) =
        ∫ x in Omega, (4 * |1 - 2 * x 0| + 2) * (TauCeti.W1p.value φw x)} := by
  have := h3
  rw [Set.mem_ofPred_eq]
  have hgrad_ψ : TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal 3) ψ) =ᵐ[volume.restrict Omega]
      gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (ENNReal.ofReal 3) ψ
  have hval_ψ := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := ENNReal.ofReal 3) ψ
  have hlhs_eq :
      (∫ x in Omega,
        (signedRpow 3 (weakPartialDeriv u 0 x) + (1 : ℝ) * signedRpow 2 (weakPartialDeriv u 0 x)) *
          ((TauCeti.W1p.gradient
            (TauCeti.W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal 3) ψ) x) 0)) =
      ∑ i : Fin 1, ∫ x in Omega,
        (signedRpow 3 (partialDeriv u_cl i x) + (1 : ℝ) * signedRpow 2 (partialDeriv u_cl i x)) *
          partialDeriv (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) i x := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    refine integral_congr_ae ?_
    filter_upwards [hweak_du, hgrad_ψ] with x hx1 hx3
    have hweak_cl : weakPartialDeriv u 0 x = partialDeriv u_cl 0 x := by
      rw [hx1, hdu_cl]
    have hgrad_coord : (gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x) 0 =
        partialDeriv (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) 0 x := by
      have h1 := EuclideanSpace.inner_single_right (0 : Fin 1) (1 : ℝ)
        (gradient (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x)
      rw [gradient, InnerProductSpace.toDual_symm_apply] at h1
      rw [gradient]
      simpa [partialDeriv_def] using h1.symm
    rw [hweak_cl, hx3, hgrad_coord]
  have hrhs_eq :
      (∫ x in Omega, (4 * |1 - 2 * x 0| + 2) *
        (TauCeti.W1p.value
          (TauCeti.W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal 3) ψ) x)) =
      ∫ x in Omega, (4 * |1 - 2 * x 0| + 2) * (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ψ] with x hx
    rw [hx]
  rw [hlhs_eq, hrhs_eq]
  exact unitInterval_flux_green Omega K hK_comp hK_bound hΩK u_cl hdu_cl ψ

/-- The open unit interval `(0, 1)` realized as an open set in `EuclideanSpace ℝ (Fin 1)`. -/
def unitInterval1D : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | 0 < x 0 ∧ x 0 < 1},
    (isOpen_lt continuous_const
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).continuous).inter
      (isOpen_lt
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).continuous continuous_const)⟩

theorem unitInterval1D_def :
    (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1))) = {x | 0 < x 0 ∧ x 0 < 1} := by
  unfold unitInterval1D
  rfl

/-- Concrete non-vacuity witness (`main.tex` lines 231--245): on the bounded 1D domain
`\Omega = (0, 1) \subset \mathbb{R}` with exponents `p = 3 > q = 2`, weight `\mu \equiv 1`, and
source `f(x) = 4|1 - 2x| + 2`, the smooth profile `u(x) = x(1 - x)` belongs to
`\mathcal{W}_0^{1,3}(\Omega) \setminus \{0\}` and solves the pseudo-double phase problem
`-\partial_x(|\partial_x u|\partial_x u + \partial_x u) = 4|1 - 2x| + 2`, so
`u \in \psi(f)` (`pseudoDoublePhaseSolSet`). -/
theorem exists_nontrivial_weakPseudoDoublePhaseSol_unitInterval
    (h3 : Fact (1 ≤ ENNReal.ofReal (3 : ℝ))) :
    (pseudoDoublePhaseSolSet (Omega := unitInterval1D) 3 2 (fun _ ↦ 1)
      (fun x ↦ 4 * |1 - 2 * x 0| + 2)).Nonempty := by
  have := h3
  let Omega : Opens (EuclideanSpace ℝ (Fin 1)) := unitInterval1D
  let μ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 4 * |1 - 2 * x 0| + 2
  let u_cl : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 * (1 - x 0)
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  have hK_eq :
      K = (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) ''
        Icc (0 : ℝ) 1 := by
    ext x
    simp only [K, Set.mem_ofPred_eq, mem_image, mem_Icc]
    constructor
    · intro hx
      refine ⟨x.ofLp 0, hx, ?_⟩
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    · rintro ⟨t, ht, rfl⟩
      exact ht
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact isCompact_Icc.image
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id))
  have hΩK : (Omega : Set (EuclideanSpace ℝ (Fin 1))) ⊆ K := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hu_smooth : ContDiff ℝ 2 u_cl := by
    have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).contDiff
    exact hp0.mul (contDiff_const.sub hp0)
  obtain ⟨u_w1p, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Omega) (p := ENNReal.ofReal 3) isOpen_univ
      (hu_smooth.of_le (by norm_num)).contDiffOn hK_comp hΩK (subset_univ K)
  have hu_bdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 1))), u_cl x = 0 := by
    intro x hx
    have hxK : x ∈ K := hK_comp.isClosed.closure_subset_iff.mpr hΩK hx.1
    have hnot : ¬ (0 < x 0 ∧ x 0 < 1) := fun h ↦
      hx.2 (Omega.isOpen.interior_eq.symm ▸ h)
    rcases eq_or_lt_of_le hxK.1 with h0 | hpos
    · simp [u_cl, ← h0]
    · have h1 : x 0 = 1 := le_antisymm hxK.2 (not_lt.mp fun hlt ↦ hnot ⟨hpos, hlt⟩)
      simp [u_cl, h1]
  have hu_mem : u_w1p ∈ TauCeti.w1p0Submodule volume Omega (ENNReal.ofReal 3) :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofReal_ne_top
      (hK_comp.isBounded.subset hΩK) hu_smooth.continuous.continuousOn hu_bdry hu_val
  let u : TauCeti.W1p0 volume Omega (ENNReal.ofReal 3) := ⟨u_w1p, hu_mem⟩
  have hdu_cl : ∀ y : EuclideanSpace ℝ (Fin 1), partialDeriv u_cl 0 y = 1 - 2 * y 0 := by
    intro y
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0) y :=
      (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hd : HasFDerivAt u_cl
        ((1 - 2 * y 0) •
          (PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) 0)) y := by
      convert hp0.mul ((hasFDerivAt_const (1 : ℝ) y).sub hp0) using 2
      ext v
      simp [PiLp.proj_apply]
      ring
    rw [partialDeriv_def, hd.fderiv]
    simp [PiLp.proj_apply]
  have hweak_du : weakPartialDeriv u 0 =ᵐ[volume.restrict Omega] fun y ↦ 1 - 2 * y 0 := by
    filter_upwards [hu_grad] with y hy
    have hinner : ⟪gradient u_cl y, EuclideanSpace.single 0 1⟫_ℝ =
        fderiv ℝ u_cl y (EuclideanSpace.single 0 1) := by
      rw [gradient]
      exact InnerProductSpace.toDual_symm_apply
    rw [EuclideanSpace.inner_single_right, ← partialDeriv_def, hdu_cl] at hinner
    rw [weakPartialDeriv_def, hy]
    simpa using hinner
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval0 : TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal 3)) = 0 := by
      simp [h0, ← TauCeti.W1p.valueL_apply]
    have hae0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ u_cl y) =ᵐ[volume.restrict Omega] 0 := by
      filter_upwards [hu_val,
        Lp.coeFn_zero ℝ (ENNReal.ofReal 3)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1))))] with y h1 h2
      rw [← h1, hval0, h2]
    have hopen_nz : IsOpen ((Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩ {y | u_cl y ≠ 0}) :=
      Omega.isOpen.inter (isOpen_ne_fun hu_smooth.continuous continuous_const)
    let xhalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℝ)]
    have hxhalf_mem :
        xhalf ∈ (Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩ {y | u_cl y ≠ 0} := by
      refine ⟨?_, ?_⟩
      · change 0 < xhalf.ofLp 0 ∧ xhalf.ofLp 0 < 1
        simp [xhalf]
        norm_num
      · simp [u_cl, xhalf]
        norm_num
    have hpos_meas :
        0 < volume ((Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩ {y | u_cl y ≠ 0}) :=
      hopen_nz.measure_pos volume ⟨xhalf, hxhalf_mem⟩
    have hnull :
        volume ((Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩ {y | u_cl y ≠ 0}) = 0 := by
      rw [inter_comm, ← Measure.restrict_apply' Omega.isOpen.measurableSet]
      exact measure_mono_null (fun _ h ↦ h) (ae_iff.mp hae0)
    exact hpos_meas.ne' hnull
  rw [pseudoDoublePhaseSolSet_def]
  refine ⟨u, hu_ne, ?_⟩
  have hweak_closed : IsClosed
      {φw : TauCeti.W1p volume Omega (ENNReal.ofReal 3) |
        (∫ x in Omega,
          (signedRpow 3 (weakPartialDeriv u 0 x) + μ x * signedRpow 2 (weakPartialDeriv u 0 x)) *
            ((TauCeti.W1p.gradient φw x) 0)) =
        ∫ x in Omega, f x * (TauCeti.W1p.value φw x)} :=
    unitInterval_isClosed_weakEq Omega (fun _ hx ↦ hx) (hK_comp.isBounded.subset hΩK)
      ‹Fact (1 ≤ ENNReal.ofReal (3 : ℝ))› u hweak_du
  have htest : ∀ ψ : 𝓓(Omega, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal 3) ψ ∈
        {φw : TauCeti.W1p volume Omega (ENNReal.ofReal 3) |
          (∫ x in Omega,
            (signedRpow 3 (weakPartialDeriv u 0 x) + μ x * signedRpow 2 (weakPartialDeriv u 0 x)) *
              ((TauCeti.W1p.gradient φw x) 0)) =
          ∫ x in Omega, f x * (TauCeti.W1p.value φw x)} :=
    unitInterval_testFunction_mem Omega K hK_comp (fun _ hx ↦ hx) hΩK u_cl hdu_cl
      ‹Fact (1 ≤ ENNReal.ofReal (3 : ℝ))› u hweak_du
  rw [isWeakPseudoDoublePhaseSol_def]
  intro φ
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hmem_closed := TauCeti.w1p0Submodule_subset_of_isClosed hweak_closed htest
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 φ.2)
  simpa only [Set.mem_ofPred_eq, weakPartialDeriv_def] using hmem_closed

end Witness

end Papers.arxiv_2312_09142
