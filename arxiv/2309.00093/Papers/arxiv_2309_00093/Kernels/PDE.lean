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

public import Papers.arxiv_2309_00093.Kernels.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Goursat Uniqueness and Volterra Kernel Reciprocity

This module establishes $C^2$ Goursat uniqueness and Volterra kernel reciprocity under standard
Lean axioms:

* Uniqueness of $C^2$ solutions to the forward, inverse, and observer Goursat problems for
  `kernelKa`, `kernelLa`, and `kernelKb` on `triangleA` and `triangleB`.
* Variable-endpoint Leibniz differentiation `hasDerivAt_integral_right_param` and
  `hasDerivAt_integral_left_param` for smooth bivariate kernels.
* Pointwise Volterra reciprocity identities relating `(kernelKa c, kernelLa c)` and
  `(kernelKb c, kernelLb c)` on $\mathbb{R}^2$ via uniqueness for the wave equation.

## Main declarations

* `Papers.arxiv_2309_00093.eqOn_kernelKa_of_pde`, `eqOn_kernelLa_of_pde`, `eqOn_kernelKb_of_pde`
* `Papers.arxiv_2309_00093.kernelLa_sub_kernelKa_eq_integral_ka_la`,
  `kernelLa_sub_kernelKa_eq_integral_la_ka`
* `Papers.arxiv_2309_00093.kernelLb_sub_kernelKb_eq_integral_kb_lb`,
  `kernelLb_sub_kernelKb_eq_integral_lb_kb`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  `\label{Wellposedness}` (`\eqref{26}`), `\eqref{inverse systemab}`
  (`\eqref{inverse of transformation 1}`), and `\label{Wellposednesswv1}` (`\eqref{equation58}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace Papers.arxiv_2309_00093

/-! ### Section 3B: Characteristic coordinates and Goursat uniqueness on $T_a$ and $T_b$ -/

section GoursatUniqueness

private def charLift (u : ℝ → ℝ → ℝ) (ξ η : ℝ) : ℝ := u ((ξ + η) / 2) ((ξ - η) / 2)

private theorem charLift_hasDeriv_partials {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) U) {ξ η : ℝ}
    (hmem : ((ξ + η) / 2, (ξ - η) / 2) ∈ U) :
    HasDerivAt (fun s ↦ charLift u s η)
        ((1 / 2) * (pderivX u ((ξ + η) / 2) ((ξ - η) / 2) +
          pderivY u ((ξ + η) / 2) ((ξ - η) / 2))) ξ ∧
      HasDerivAt (fun t ↦ charLift u ξ t)
        ((1 / 2) * (pderivX u ((ξ + η) / 2) ((ξ - η) / 2) -
          pderivY u ((ξ + η) / 2) ((ξ - η) / 2))) η := by
  set x := (ξ + η) / 2; set y := (ξ - η) / 2
  have hf : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (x, y)) (x, y) :=
    ((hu.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
  have h10 := (pderivX_eq_fderiv hU (by norm_num) hu hmem).symm
  have h01 := (pderivY_eq_fderiv hU (by norm_num) hu hmem).symm
  have hξ : HasDerivAt (fun s ↦ ((s + η) / 2, (s - η) / 2)) ((1 / 2 : ℝ), (1 / 2 : ℝ)) ξ :=
    (((hasDerivAt_id' ξ).add_const η).div_const 2).prodMk
      (((hasDerivAt_id' ξ).sub_const η).div_const 2)
  have hη : HasDerivAt (fun t ↦ ((ξ + t) / 2, (ξ - t) / 2)) ((1 / 2 : ℝ), (-1 / 2 : ℝ)) η :=
    (((hasDerivAt_id' η).const_add ξ).div_const 2).prodMk
      (((hasDerivAt_id' η).const_sub ξ).div_const 2)
  constructor
  · refine (hf.comp_hasDerivAt ξ hξ).congr_deriv ?_
    have hvec : ((1 / 2 : ℝ), (1 / 2 : ℝ)) = (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> norm_num
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h10, h01]; ring
  · refine (hf.comp_hasDerivAt η hη).congr_deriv ?_
    have hvec : ((1 / 2 : ℝ), (-1 / 2 : ℝ)) = (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) -
        (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> norm_num
    rw [hvec, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h10, h01]; ring

private theorem sndFDeriv_pderivXX {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    pderivXX u x y = fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y) (1, 0) (1, 0) := by
  have hfd := (((hu.contDiffAt (hU.mem_nhds hxy)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hevX : (fun s ↦ pderivX u s y) =ᶠ[𝓝 x]
      fun s ↦ fderiv ℝ (Function.uncurry u) (s, y) (1, 0) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually_mem
      (hU.mem_nhds hxy)] with s hs using pderivX_eq_fderiv hU (by norm_num) hu hs
  have hdX := (hfd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk
    (hasDerivAt_const x (y : ℝ)))).clm_apply (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
  change HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry u) (s, y) (1, 0)) _ x at hdX
  simpa [pderivXX_def] using (hdX.congr_of_eventuallyEq hevX).deriv

private theorem sndFDeriv_pderivYY {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    pderivYY u x y = fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, y) (0, 1) (0, 1) := by
  have hfd := (((hu.contDiffAt (hU.mem_nhds hxy)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hevY : (fun t ↦ pderivY u x t) =ᶠ[𝓝 y]
      fun t ↦ fderiv ℝ (Function.uncurry u) (x, t) (0, 1) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hU.mem_nhds hxy)] with t ht using pderivY_eq_fderiv hU (by norm_num) hu ht
  have hdY := (hfd.comp_hasDerivAt y ((hasDerivAt_const y (x : ℝ)).prodMk
    (hasDerivAt_id' y))).clm_apply (hasDerivAt_const y ((0 : ℝ), (1 : ℝ)))
  change HasDerivAt (fun t ↦ fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) _ y at hdY
  simpa [pderivYY_def] using (hdY.congr_of_eventuallyEq hevY).deriv

private theorem charLift_mixed_deriv {u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) U) {ξ η : ℝ}
    (hmem : ((ξ + η) / 2, (ξ - η) / 2) ∈ U) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ charLift u s t) ξ)
      ((1 / 4) * (pderivXX u ((ξ + η) / 2) ((ξ - η) / 2) -
        pderivYY u ((ξ + η) / 2) ((ξ - η) / 2))) η := by
  set x := (ξ + η) / 2; set y := (ξ - η) / 2
  have hU_nb : ∀ᶠ t in 𝓝 η, ((ξ + t) / 2, (ξ - t) / 2) ∈ U :=
    (((continuous_const.add continuous_id).div_const 2).prodMk
      ((continuous_const.sub continuous_id).div_const 2)).continuousAt.eventually_mem
      (hU.mem_nhds hmem)
  have hev : (fun t ↦ deriv (fun s ↦ charLift u s t) ξ) =ᶠ[𝓝 η]
      fun t ↦ (1 / 2) * (fderiv ℝ (Function.uncurry u) ((ξ + t) / 2, (ξ - t) / 2) (1, 0) +
        fderiv ℝ (Function.uncurry u) ((ξ + t) / 2, (ξ - t) / 2) (0, 1)) := by
    filter_upwards [hU_nb] with t ht
    rw [(charLift_hasDeriv_partials hU hu ht).1.deriv,
      pderivX_eq_fderiv hU (by norm_num) hu ht, pderivY_eq_fderiv hU (by norm_num) hu ht]
  have hcont := hu.contDiffAt (hU.mem_nhds hmem)
  have hfd := ((hcont.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hη : HasDerivAt (fun t ↦ ((ξ + t) / 2, (ξ - t) / 2)) ((1 / 2 : ℝ), (-1 / 2 : ℝ)) η :=
    (((hasDerivAt_id' η).const_add ξ).div_const 2).prodMk
      (((hasDerivAt_id' η).const_sub ξ).div_const 2)
  have hcomp := hfd.comp_hasDerivAt η hη
  have hsum := ((hcomp.clm_apply (hasDerivAt_const η ((1 : ℝ), (0 : ℝ)))).fun_add
    (hcomp.clm_apply (hasDerivAt_const η ((0 : ℝ), (1 : ℝ))))).const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun t ↦ (1 / 2) *
    (fderiv ℝ (Function.uncurry u) ((ξ + t) / 2, (ξ - t) / 2) (1, 0) +
      fderiv ℝ (Function.uncurry u) ((ξ + t) / 2, (ξ - t) / 2) (0, 1))) _ η at hsum
  have hXX := sndFDeriv_pderivXX hU hu hmem
  have hYY := sndFDeriv_pderivYY hU hu hmem
  have hsym := (hcont.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hvec : ((1 / 2 : ℝ), (-1 / 2 : ℝ)) = (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) -
      (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> norm_num
  dsimp only [Function.comp_def]
  simp only [map_zero]
  rw [hvec, map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply,
    sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hXX, hYY, hsym]
  ring

private theorem goursat_zero_on_triangleA {u : ℝ → ℝ → ℝ} {c : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) U) (hsub : triangleA ⊆ U)
    (hpde : ∀ x y : ℝ, 0 < y → y < x → x < 1 →
      pderivYY u x y - pderivXX u x y + c * u x y = 0)
    (hbc0 : ∀ x ∈ Icc (0 : ℝ) 1, pderivY u x 0 = 0)
    (hbcd : ∀ x ∈ Icc (0 : ℝ) 1, u x x = 0) :
    EqOn (Function.uncurry u) 0 triangleA := by
  have hfd1 : ContinuousOn (fderiv ℝ (Function.uncurry u)) U :=
    hu.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ (Function.uncurry u))) U :=
    ((hu.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)).fderivWithin
      hU.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.congr fun r hr ↦ by
        rw [fderivWithin_fderivWithin_eq_of_mem_nhds (hU.mem_nhds hr)]
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) = fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      ext n; push_cast; ring
    rw [h1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hpde_closed :
      ∀ p ∈ triangleA, pderivYY u p.1 p.2 - pderivXX u p.1 p.2 + c * u p.1 p.2 = 0 := by
    intro p hp
    let F : ℝ × ℝ → ℝ := fun r ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) r (0, 1) (0, 1) -
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) r (1, 0) (1, 0) + c * Function.uncurry u r
    have hFc : ContinuousOn F U :=
      (((hfd2.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
        ((hfd2.clm_apply continuousOn_const).clm_apply continuousOn_const)).add
        (continuousOn_const.mul hu.continuousOn)
    have hval : ∀ r ∈ U, F r = pderivYY u r.1 r.2 - pderivXX u r.1 r.2 + c * u r.1 r.2 :=
      fun r hr ↦ by dsimp [F]; rw [sndFDeriv_pderivXX hU hu hr, sndFDeriv_pderivYY hU hu hr]; rfl
    let q : ℕ → ℝ × ℝ := fun n ↦
      ((1 - 1 / ((n : ℝ) + 2)) * p.1 + 1 / ((n : ℝ) + 2) * (2 / 3),
        (1 - 1 / ((n : ℝ) + 2)) * p.2 + 1 / ((n : ℝ) + 2) * (1 / 3))
    have hqin : ∀ n, q n ∈ triangleA ∧ 0 < (q n).2 ∧ (q n).2 < (q n).1 ∧ (q n).1 < 1 := fun n ↦ by
      have hα0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hα1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      exact ⟨⟨by dsimp [q]; nlinarith [hp.1], by dsimp [q]; nlinarith [hp.2.1],
        by dsimp [q]; nlinarith [hp.2.2]⟩,
        by dsimp [q]; nlinarith [hp.1], by dsimp [q]; nlinarith [hp.2.1],
        by dsimp [q]; nlinarith [hp.2.2]⟩
    have hqt : Tendsto q atTop (𝓝 p) := by
      have h1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝 ((1 - 0) * p.1 + 0 * (2 / 3))) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tend).mul_const p.1).add
          (hinv_tend.mul_const (2 / 3 : ℝ))
      have h2 : Tendsto (fun n ↦ (q n).2) atTop (𝓝 ((1 - 0) * p.2 + 0 * (1 / 3))) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tend).mul_const p.2).add
          (hinv_tend.mul_const (1 / 3 : ℝ))
      simpa using h1.prodMk_nhds h2
    have hlim := ((hFc p (hsub hp)).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hqt, Eventually.of_forall fun n ↦ hsub (hqin n).1⟩)
    have ht0 : Tendsto (fun n ↦ F (q n)) atTop (𝓝 0) := tendsto_const_nhds.congr fun n ↦ by
      have hq := hqin n; rw [hval (q n) (hsub hq.1)]
      exact (hpde (q n).1 (q n).2 hq.2.1 hq.2.2.1 hq.2.2.2).symm
    rw [← hval p (hsub hp)]
    exact tendsto_nhds_unique hlim ht0
  let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 2}
  have hD_tri : ∀ q ∈ D, ((q.1 + q.2) / 2, (q.1 - q.2) / 2) ∈ triangleA :=
    fun ⟨_, _⟩ ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩
  have hξ0 : ∀ s ∈ Icc (0 : ℝ) 2, deriv (fun ξ ↦ charLift u ξ 0) s = 0 := by
    intro s hs
    let g : ℝ → ℝ := fun ξ ↦ (1 / 2) * (fderiv ℝ (Function.uncurry u) (ξ / 2, ξ / 2) (1, 0) +
      fderiv ℝ (Function.uncurry u) (ξ / 2, ξ / 2) (0, 1))
    have hdiag : ∀ ξ ∈ Icc (0 : ℝ) 2, (ξ / 2, ξ / 2) ∈ triangleA :=
      fun ξ hξ ↦ ⟨by linarith [hξ.1], le_rfl, by linarith [hξ.2]⟩
    have heqg : ∀ ξ ∈ Icc (0 : ℝ) 2, deriv (fun z ↦ charLift u z 0) ξ = g ξ := fun ξ hξ ↦ by
      have hm := hsub (hdiag ξ hξ)
      have hp := (charLift_hasDeriv_partials hU hu (hsub (hD_tri (ξ, 0)
        ⟨le_rfl, hξ.1, by linarith [hξ.2]⟩))).1.deriv
      have h1 : (ξ + 0) / 2 = ξ / 2 := by ring
      have h2 : (ξ - 0) / 2 = ξ / 2 := by ring
      rw [h1, h2, pderivX_eq_fderiv hU (by norm_num) hu hm,
        pderivY_eq_fderiv hU (by norm_num) hu hm] at hp
      exact hp
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 2) :=
      continuousOn_const.mul
        (((hfd1.comp ((continuous_id.div_const 2).prodMk (continuous_id.div_const 2)).continuousOn
          fun ξ hξ ↦ hsub (hdiag ξ hξ)).clm_apply continuousOn_const).add
          ((hfd1.comp ((continuous_id.div_const 2).prodMk
            (continuous_id.div_const 2)).continuousOn fun ξ hξ ↦
              hsub (hdiag ξ hξ)).clm_apply continuousOn_const))
    let seq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * s + 1 / ((n : ℝ) + 2) * 1
    have hsmem : ∀ n, seq n ∈ Ioo (0 : ℝ) 2 := fun n ↦ by
      have hα0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hα1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      exact ⟨by dsimp [seq]; nlinarith [hs.1], by dsimp [seq]; nlinarith [hs.2]⟩
    have hst : Tendsto seq atTop (𝓝 s) := by
      have h1 : Tendsto seq atTop (𝓝 ((1 - 0) * s + 0 * 1)) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tend).mul_const s).add
          (hinv_tend.mul_const 1)
      simpa using h1
    have hlim := ((hg_cont s hs).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hst, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hsmem n)⟩)
    have hzero : Tendsto (fun n ↦ g (seq n)) atTop (𝓝 0) := tendsto_const_nhds.congr fun n ↦ by
      rw [← heqg (seq n) (Ioo_subset_Icc_self (hsmem n))]
      have hev : (fun z ↦ charLift u z 0) =ᶠ[𝓝 (seq n)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (hsmem n).1 (hsmem n).2] with z hz
        simpa [charLift] using hbcd (z / 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [hev.deriv_eq, deriv_const]
    rw [heqg s hs]
    exact tendsto_nhds_unique hlim hzero
  have hchar_deriv : ∀ s η, (s, η) ∈ D →
      deriv (fun ξ ↦ charLift u ξ η) s = (c / 4) * ∫ τ in (0 : ℝ)..η, charLift u s τ := by
    intro s η hD
    have hF_deriv : ∀ τ ∈ uIcc (0 : ℝ) η,
        HasDerivAt (fun t ↦ deriv (fun ξ ↦ charLift u ξ t) s) ((c / 4) * charLift u s τ) τ := by
      intro τ hτ
      rw [uIcc_of_le hD.1] at hτ
      have htri := hD_tri (s, τ) ⟨hτ.1, hτ.2.trans hD.2.1, by linarith [hD.2.2, hτ.2]⟩
      refine (charLift_mixed_deriv hU hu (hsub htri)).congr_deriv ?_
      have hp := hpde_closed _ htri
      change (1 / 4) * (pderivXX u ((s + τ) / 2) ((s - τ) / 2) -
        pderivYY u ((s + τ) / 2) ((s - τ) / 2)) = (c / 4) * u ((s + τ) / 2) ((s - τ) / 2)
      linarith
    have hF_int : IntervalIntegrable (fun τ ↦ (c / 4) * charLift u s τ) volume 0 η := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hD.1]
      exact continuousOn_const.mul (hu.continuousOn.comp
        (((continuous_const.add continuous_id).div_const 2).prodMk
          ((continuous_const.sub continuous_id).div_const 2)).continuousOn
        fun τ hτ ↦ hsub (hD_tri (s, τ) ⟨hτ.1, hτ.2.trans hD.2.1, by linarith [hD.2.2, hτ.2]⟩))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    rw [intervalIntegral.integral_const_mul, hξ0 s ⟨hD.1.trans hD.2.1, by linarith [hD.1, hD.2.2]⟩]
      at hftc
    linarith
  have hdiag_int : ∀ η ∈ Icc (0 : ℝ) 1,
      charLift u η η = (c / 2) * ∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ := by
    intro η hη
    have heq_diag : EqOn (fun t ↦ (c / 2) * ∫ τ in (0 : ℝ)..t, charLift u t τ)
        (fun t ↦ fderiv ℝ (Function.uncurry u) (t, 0) (1, 0)) (uIcc 0 η) := by
      intro t ht; rw [uIcc_of_le hη.1] at ht
      have htri : (t, 0) ∈ triangleA := ⟨le_rfl, ht.1, ht.2.trans hη.2⟩
      have hpart := (charLift_hasDeriv_partials hU hu (hsub (hD_tri (t, t)
        ⟨ht.1, le_rfl, by linarith [ht.2, hη.2]⟩))).1.deriv
      have ht1 : (t + t) / 2 = t := by ring
      have ht2 : (t - t) / 2 = 0 := by ring
      rw [ht1, ht2, hbc0 t ⟨ht.1, ht.2.trans hη.2⟩, add_zero,
        pderivX_eq_fderiv hU (by norm_num) hu (hsub htri),
        hchar_deriv t t ⟨ht.1, le_rfl, by linarith [ht.2, hη.2]⟩] at hpart
      linarith
    have hh_deriv : ∀ t ∈ uIcc (0 : ℝ) η,
        HasDerivAt (fun r ↦ charLift u r r) ((c / 2) * ∫ τ in (0 : ℝ)..t, charLift u t τ) t := by
      intro t ht; have htw := ht; rw [uIcc_of_le hη.1] at ht
      have htri : (t, 0) ∈ triangleA := ⟨le_rfl, ht.1, ht.2.trans hη.2⟩
      have hmap : (fun r : ℝ ↦ charLift u r r) = fun r : ℝ ↦ u r 0 :=
        funext fun r ↦ by simp only [charLift]; congr 1 <;> ring
      rw [hmap]
      exact (hasDerivAt_fst_of_contDiffOn hU (by norm_num) hu (hsub htri)).congr_deriv
        (heq_diag htw).symm
    have hh_int : IntervalIntegrable (fun t ↦ (c / 2) * ∫ τ in (0 : ℝ)..t, charLift u t τ)
        volume 0 η := by
      have hcont_f : ContinuousOn (fun t ↦ fderiv ℝ (Function.uncurry u) (t, 0) (1, 0))
          (uIcc 0 η) :=
        (hfd1.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ by
          rw [uIcc_of_le hη.1] at ht; exact hsub ⟨le_rfl, ht.1, ht.2.trans hη.2⟩).clm_apply
          continuousOn_const
      exact (hcont_f.congr heq_diag).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hh_int
    have h0 : charLift u 0 0 = 0 := by simpa [charLift] using hbcd 0 ⟨le_rfl, zero_le_one⟩
    rw [intervalIntegral.integral_const_mul, h0, sub_zero] at hftc
    exact hftc.symm
  have hrep : ∀ ξ η, (ξ, η) ∈ D →
      charLift u ξ η = (c / 2) * (∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ) +
        (c / 4) * (∫ s in η..ξ, ∫ τ in (0 : ℝ)..η, charLift u s τ) := by
    intro ξ η hD
    have heq_f : EqOn (fun s ↦ (c / 4) * ∫ τ in (0 : ℝ)..η, charLift u s τ)
        (fun s ↦ (1 / 2) * (fderiv ℝ (Function.uncurry u) ((s + η) / 2, (s - η) / 2) (1, 0) +
          fderiv ℝ (Function.uncurry u) ((s + η) / 2, (s - η) / 2) (0, 1))) (uIcc η ξ) := by
      intro s hs; rw [uIcc_of_le hD.2.1] at hs
      have hsD : (s, η) ∈ D := ⟨hD.1, hs.1, by linarith [hs.2, hD.2.2]⟩
      have htri := hD_tri (s, η) hsD
      dsimp only
      rw [← hchar_deriv s η hsD, (charLift_hasDeriv_partials hU hu (hsub htri)).1.deriv,
        pderivX_eq_fderiv hU (by norm_num) hu (hsub htri),
        pderivY_eq_fderiv hU (by norm_num) hu (hsub htri)]
    have hf_deriv : ∀ s ∈ uIcc η ξ,
        HasDerivAt (fun r ↦ charLift u r η) ((c / 4) * ∫ τ in (0 : ℝ)..η, charLift u s τ) s := by
      intro s hs; rw [uIcc_of_le hD.2.1] at hs
      have hsD : (s, η) ∈ D := ⟨hD.1, hs.1, by linarith [hs.2, hD.2.2]⟩
      have hp := (charLift_hasDeriv_partials hU hu (hsub (hD_tri (s, η) hsD))).1
      exact hp.congr_deriv (hp.deriv ▸ hchar_deriv s η hsD)
    have hf_int : IntervalIntegrable (fun s ↦ (c / 4) * ∫ τ in (0 : ℝ)..η, charLift u s τ)
        volume η ξ := by
      have hm : ContinuousOn (fun s : ℝ ↦ ((s + η) / 2, (s - η) / 2)) (uIcc η ξ) :=
        (((continuous_id.add continuous_const).div_const 2).prodMk
          ((continuous_id.sub continuous_const).div_const 2)).continuousOn
      have hcomp := hfd1.comp hm fun s hs ↦ by
        rw [uIcc_of_le hD.2.1] at hs
        exact hsub (hD_tri (s, η) ⟨hD.1, hs.1, by linarith [hs.2, hD.2.2]⟩)
      exact ((continuousOn_const.mul ((hcomp.clm_apply continuousOn_const).add
        (hcomp.clm_apply continuousOn_const))).congr heq_f).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_int
    rw [intervalIntegral.integral_const_mul, hdiag_int η ⟨hD.1, by linarith [hD.2.1, hD.2.2]⟩]
      at hftc
    linarith
  by_cases hc0 : c = 0
  · intro ⟨x, y⟩ hxy
    have hD : (x + y, x - y) ∈ D :=
      ⟨by linarith [hxy.2.1], by linarith [hxy.1], by linarith [hxy.2.2]⟩
    have hz := hrep (x + y) (x - y) hD
    simp only [hc0, zero_div, zero_mul, add_zero] at hz
    have heq : Function.uncurry u (x, y) = charLift u (x + y) (x - y) := by
      simp only [Function.uncurry_apply_pair, charLift]; congr 1 <;> ring
    rw [heq, hz]; rfl
  have hD_comp : IsCompact D :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := (2 : ℝ))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ)))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd).inter ((isClosed_le continuous_snd
      continuous_fst).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
    (by rintro ⟨ξ, η⟩ ⟨hη0, hηξ, hsum⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨hη0, by linarith⟩⟩)
  have hchar_cont : ContinuousOn (fun q : ℝ × ℝ ↦ charLift u q.1 q.2) D :=
    hu.continuousOn.comp (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)).continuousOn fun q hq ↦ hsub (hD_tri q hq)
  obtain ⟨M₀, hM₀⟩ := hD_comp.exists_bound_of_continuousOn hchar_cont
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ (0, 0) ⟨le_rfl, le_rfl, by norm_num⟩)
  have hpicard : ∀ k : ℕ, ∀ ξ η, (ξ, η) ∈ D →
      |charLift u ξ η| ≤ M₀ * (|c| * ξ) ^ k / (Nat.factorial k : ℝ) := by
    intro k; induction k with
    | zero => intro ξ η hD; simpa using hM₀ (ξ, η) hD
    | succ k ih =>
      intro ξ η hD
      have hξ0' : 0 ≤ ξ := hD.1.trans hD.2.1
      have hη1 : η ≤ 1 := by linarith [hD.2.1, hD.2.2]
      have hinner_t : ∀ t ∈ Icc (0 : ℝ) η,
          |∫ τ in (0 : ℝ)..t, charLift u t τ| ≤ M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ) := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        calc |∫ τ in (0 : ℝ)..t, charLift u t τ| ≤ ∫ τ in (0 : ℝ)..t, |charLift u t τ| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ ∫ _ in (0 : ℝ)..t, (M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)) :=
              intervalIntegral.integral_mono_on ht.1 (ContinuousOn.intervalIntegrable (by
                rw [uIcc_of_le ht.1]
                exact continuous_abs.comp_continuousOn (hchar_cont.comp
                  (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ by
                    simp only [id_eq]
                    exact ⟨hτ.1, hτ.2, by linarith [ht.2, hD.2.1, hD.2.2, hτ.2]⟩)))
                (continuous_const.intervalIntegrable 0 t) fun τ hτ ↦ ih t τ
                  ⟨hτ.1, hτ.2, by linarith [ht.2, hD.2.1, hD.2.2, hτ.2]⟩
          _ = t * (M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)) := by
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          _ ≤ 1 * (M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)) :=
              mul_le_mul_of_nonneg_right (ht.2.trans hη1) (by positivity)
          _ = M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ) := one_mul _
      have hint_cont1 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, charLift u t τ) (Icc 0 η) := by
        have hEq : EqOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, charLift u t τ)
            (fun t : ℝ ↦ (2 / c) * fderiv ℝ (Function.uncurry u) (t, 0) (1, 0)) (Icc 0 η) := by
          intro t ht
          have htri : (t, 0) ∈ triangleA := ⟨le_rfl, ht.1, ht.2.trans hη1⟩
          have hp := (charLift_hasDeriv_partials hU hu (hsub (hD_tri (t, t)
            ⟨ht.1, le_rfl, by linarith [ht.2, hη1]⟩))).1.deriv
          have ht1 : (t + t) / 2 = t := by ring
          have ht2 : (t - t) / 2 = 0 := by ring
          rw [ht1, ht2, hbc0 t ⟨ht.1, ht.2.trans hη1⟩, add_zero,
            pderivX_eq_fderiv hU (by norm_num) hu (hsub htri),
            hchar_deriv t t ⟨ht.1, le_rfl, by linarith [ht.2, hη1]⟩] at hp
          field_simp [hc0]; linarith
        have hm0 : ContinuousOn (fun t : ℝ ↦ (t, (0 : ℝ))) (Icc 0 η) :=
          (continuous_id.prodMk continuous_const).continuousOn
        exact (continuousOn_const.mul ((hfd1.comp hm0
          fun t ht ↦ hsub ⟨le_rfl, ht.1, ht.2.trans hη1⟩).clm_apply continuousOn_const)).congr hEq
      have h1_int : |∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ| ≤
          M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        have hpow : ∫ t in (0 : ℝ)..η, (M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)) =
            M₀ * |c| ^ k * η ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
          have heq : ∫ t in (0 : ℝ)..η, (M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)) =
              (M₀ * |c| ^ k / (Nat.factorial k : ℝ)) * ∫ t in (0 : ℝ)..η, t ^ k := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_pow]; ring
          rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
          push_cast
          field_simp [Nat.factorial_ne_zero k]
        calc |∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ|
            ≤ ∫ t in (0 : ℝ)..η, |∫ τ in (0 : ℝ)..t, charLift u t τ| :=
              intervalIntegral.abs_integral_le_integral_abs hD.1
          _ ≤ ∫ t in (0 : ℝ)..η, (M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)) :=
              intervalIntegral.integral_mono_on hD.1 (ContinuousOn.intervalIntegrable (by
                rw [uIcc_of_le hD.1]; exact continuous_abs.comp_continuousOn hint_cont1))
                ((by fun_prop : Continuous fun t : ℝ ↦
                  M₀ * (|c| * t) ^ k / (Nat.factorial k : ℝ)).intervalIntegrable 0 η) hinner_t
          _ = M₀ * |c| ^ k * η ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := hpow
          _ ≤ M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.1 hD.2.1 _) (by positivity))
                (by positivity)
      have hinner_s : ∀ s ∈ Icc η ξ,
          |∫ τ in (0 : ℝ)..η, charLift u s τ| ≤ M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ) := by
        intro s hs
        have hs0 : 0 ≤ s := hD.1.trans hs.1
        calc |∫ τ in (0 : ℝ)..η, charLift u s τ| ≤ ∫ τ in (0 : ℝ)..η, |charLift u s τ| :=
              intervalIntegral.abs_integral_le_integral_abs hD.1
          _ ≤ ∫ _ in (0 : ℝ)..η, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) :=
              intervalIntegral.integral_mono_on hD.1 (ContinuousOn.intervalIntegrable (by
                rw [uIcc_of_le hD.1]
                exact continuous_abs.comp_continuousOn (hchar_cont.comp
                  (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ by
                    simp only [id_eq]
                    exact ⟨hτ.1, hτ.2.trans hs.1, by linarith [hs.2, hD.2.2, hτ.2]⟩)))
                (continuous_const.intervalIntegrable 0 η) fun τ hτ ↦ ih s τ
                  ⟨hτ.1, hτ.2.trans hs.1, by linarith [hs.2, hD.2.2, hτ.2]⟩
          _ = η * (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) := by
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          _ ≤ 1 * (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) :=
              mul_le_mul_of_nonneg_right hη1 (by positivity)
          _ = M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ) := one_mul _
      have hint_cont2 : ContinuousOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..η, charLift u s τ) (Icc η ξ) := by
        have hEq : EqOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..η, charLift u s τ)
            (fun s : ℝ ↦ (2 / c) * (fderiv ℝ (Function.uncurry u)
              ((s + η) / 2, (s - η) / 2) (1, 0) +
              fderiv ℝ (Function.uncurry u) ((s + η) / 2, (s - η) / 2) (0, 1))) (Icc η ξ) := by
          intro s hs
          have hsD : (s, η) ∈ D := ⟨hD.1, hs.1, by linarith [hs.2, hD.2.2]⟩
          have htri := hD_tri (s, η) hsD
          have hp := (charLift_hasDeriv_partials hU hu (hsub htri)).1.deriv
          rw [pderivX_eq_fderiv hU (by norm_num) hu (hsub htri),
            pderivY_eq_fderiv hU (by norm_num) hu (hsub htri), hchar_deriv s η hsD] at hp
          field_simp [hc0]; linarith
        have hm : ContinuousOn (fun s : ℝ ↦ ((s + η) / 2, (s - η) / 2)) (Icc η ξ) :=
          (((continuous_id.add continuous_const).div_const 2).prodMk
            ((continuous_id.sub continuous_const).div_const 2)).continuousOn
        have hcomp := hfd1.comp hm fun s hs ↦
          hsub (hD_tri (s, η) ⟨hD.1, hs.1, by linarith [hs.2, hD.2.2]⟩)
        exact (continuousOn_const.mul ((hcomp.clm_apply continuousOn_const).add
          (hcomp.clm_apply continuousOn_const))).congr hEq
      have h2_int : |∫ s in η..ξ, ∫ τ in (0 : ℝ)..η, charLift u s τ| ≤
          M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        have hmono0 : ∫ s in η..ξ, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) ≤
            ∫ s in (0 : ℝ)..ξ, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) := by
          have hint0 : IntervalIntegrable (fun s : ℝ ↦ M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ))
              volume 0 ξ :=
            (by fun_prop : Continuous fun s : ℝ ↦
              M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)).intervalIntegrable 0 ξ
          have hsub_add := intervalIntegral.integral_add_adjacent_intervals
            (hint0.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hD.1, hD.2.1⟩)))
            (hint0.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hD.1, hD.2.1⟩) right_mem_uIcc))
          have hnn0 : 0 ≤ ∫ s in (0 : ℝ)..η, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) :=
            intervalIntegral.integral_nonneg hD.1 fun s hs ↦ by have hs0 : 0 ≤ s := hs.1; positivity
          linarith
        have hpow : ∫ s in (0 : ℝ)..ξ, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) =
            M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
          have heq : ∫ s in (0 : ℝ)..ξ, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) =
              (M₀ * |c| ^ k / (Nat.factorial k : ℝ)) * ∫ s in (0 : ℝ)..ξ, s ^ k := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_pow]; ring
          rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
          push_cast
          field_simp [Nat.factorial_ne_zero k]
        calc |∫ s in η..ξ, ∫ τ in (0 : ℝ)..η, charLift u s τ|
            ≤ ∫ s in η..ξ, |∫ τ in (0 : ℝ)..η, charLift u s τ| :=
              intervalIntegral.abs_integral_le_integral_abs hD.2.1
          _ ≤ ∫ s in η..ξ, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) :=
              intervalIntegral.integral_mono_on hD.2.1 (ContinuousOn.intervalIntegrable (by
                rw [uIcc_of_le hD.2.1]; exact continuous_abs.comp_continuousOn hint_cont2))
                ((by fun_prop : Continuous fun s : ℝ ↦
                  M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)).intervalIntegrable η ξ) hinner_s
          _ ≤ ∫ s in (0 : ℝ)..ξ, (M₀ * (|c| * s) ^ k / (Nat.factorial k : ℝ)) := hmono0
          _ = M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := hpow
      rw [hrep ξ η hD]
      calc |c / 2 * (∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ) +
              c / 4 * (∫ s in η..ξ, ∫ τ in (0 : ℝ)..η, charLift u s τ)|
          ≤ |c / 2 * (∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ)| +
              |c / 4 * (∫ s in η..ξ, ∫ τ in (0 : ℝ)..η, charLift u s τ)| := abs_add_le _ _
        _ = (|c| / 2) * |∫ t in (0 : ℝ)..η, ∫ τ in (0 : ℝ)..t, charLift u t τ| +
              (|c| / 4) * |∫ s in η..ξ, ∫ τ in (0 : ℝ)..η, charLift u s τ| := by
            rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ (|c| / 2) * (M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) +
              (|c| / 4) * (M₀ * |c| ^ k * ξ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by gcongr
        _ = (3 / 4 : ℝ) * (M₀ * (|c| * ξ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
            rw [mul_pow]; ring
        _ ≤ 1 * (M₀ * (|c| * ξ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
            gcongr; norm_num
        _ = M₀ * (|c| * ξ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := one_mul _
  intro ⟨x, y⟩ hxy
  have hD : (x + y, x - y) ∈ D :=
    ⟨by linarith [hxy.2.1], by linarith [hxy.1], by linarith [hxy.2.2]⟩
  have hten : Tendsto (fun k : ℕ ↦ M₀ * (|c| * (x + y)) ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 0) := by
    have h := (Real.summable_pow_div_factorial (|c| * (x + y))).tendsto_atTop_zero.const_mul M₀
    simpa [mul_div_assoc] using h
  have hz : charLift u (x + y) (x - y) = 0 := abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds hten
      (Eventually.of_forall fun k ↦ hpicard k _ _ hD))
  have heq : Function.uncurry u (x, y) = charLift u (x + y) (x - y) := by
    simp only [Function.uncurry_apply_pair, charLift]; congr 1 <;> ring
  rw [heq, hz]; rfl

private theorem pderiv_sub_on {A B : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hA : ContDiffOn ℝ 2 (Function.uncurry A) U) (hB : ContDiffOn ℝ 2 (Function.uncurry B) U)
    {x y : ℝ} (hxy : (x, y) ∈ U) :
    pderivY (fun s t ↦ A s t - B s t) x y = pderivY A x y - pderivY B x y ∧
      pderivXX (fun s t ↦ A s t - B s t) x y = pderivXX A x y - pderivXX B x y ∧
      pderivYY (fun s t ↦ A s t - B s t) x y = pderivYY A x y - pderivYY B x y := by
  have hX : ∀ s t, (s, t) ∈ U → pderivX (fun a b ↦ A a b - B a b) s t =
      pderivX A s t - pderivX B s t := fun s t hst ↦ by
    rw [pderivX_def]
    exact ((hasDerivAt_fst_pderivX hU (by norm_num) hA hst).fun_sub
      (hasDerivAt_fst_pderivX hU (by norm_num) hB hst)).deriv
  have hY : ∀ s t, (s, t) ∈ U → pderivY (fun a b ↦ A a b - B a b) s t =
      pderivY A s t - pderivY B s t := fun s t hst ↦ by
    rw [pderivY_def]
    exact ((hasDerivAt_snd_pderivY hU (by norm_num) hA hst).fun_sub
      (hasDerivAt_snd_pderivY hU (by norm_num) hB hst)).deriv
  have hnbX : ∀ᶠ s in 𝓝 x, (s, y) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (hU.mem_nhds hxy)
  have hnbY : ∀ᶠ t in 𝓝 y, (x, t) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hU.mem_nhds hxy)
  have diffX : ∀ {F : ℝ → ℝ → ℝ}, ContDiffOn ℝ 2 (Function.uncurry F) U →
      DifferentiableAt ℝ (fun s ↦ pderivX F s y) x := fun {F} hF ↦ by
    have hev : (fun s ↦ pderivX F s y) =ᶠ[𝓝 x]
        fun s ↦ fderiv ℝ (Function.uncurry F) (s, y) (1, 0) :=
      hnbX.mono fun s hs ↦ pderivX_eq_fderiv hU (by norm_num) hF hs
    have hfd := (((hF.contDiffAt (hU.mem_nhds hxy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd := (hfd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk
      (hasDerivAt_const x (y : ℝ)))).clm_apply (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
    change HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry F) (s, y) (1, 0)) _ x at hd
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have diffY : ∀ {F : ℝ → ℝ → ℝ}, ContDiffOn ℝ 2 (Function.uncurry F) U →
      DifferentiableAt ℝ (fun t ↦ pderivY F x t) y := fun {F} hF ↦ by
    have hev : (fun t ↦ pderivY F x t) =ᶠ[𝓝 y]
        fun t ↦ fderiv ℝ (Function.uncurry F) (x, t) (0, 1) :=
      hnbY.mono fun t ht ↦ pderivY_eq_fderiv hU (by norm_num) hF ht
    have hfd := (((hF.contDiffAt (hU.mem_nhds hxy)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd := (hfd.comp_hasDerivAt y ((hasDerivAt_const y (x : ℝ)).prodMk
      (hasDerivAt_id' y))).clm_apply (hasDerivAt_const y ((0 : ℝ), (1 : ℝ)))
    change HasDerivAt (fun t ↦ fderiv ℝ (Function.uncurry F) (x, t) (0, 1)) _ y at hd
    exact (hd.congr_of_eventuallyEq hev).differentiableAt
  have hevX : (fun s ↦ pderivX (fun a b ↦ A a b - B a b) s y) =ᶠ[𝓝 x]
      fun s ↦ pderivX A s y - pderivX B s y := hnbX.mono fun s hs ↦ hX s y hs
  have hevY : (fun t ↦ pderivY (fun a b ↦ A a b - B a b) x t) =ᶠ[𝓝 y]
      fun t ↦ pderivY A x t - pderivY B x t := hnbY.mono fun t ht ↦ hY x t ht
  refine ⟨hY x y hxy, ?_, ?_⟩
  · rw [pderivXX_def, hevX.deriv_eq, pderivXX_def, pderivXX_def]
    exact deriv_sub (diffX hA) (diffX hB)
  · rw [pderivYY_def, hevY.deriv_eq, pderivYY_def, pderivYY_def]
    exact deriv_sub (diffY hA) (diffY hB)

/-- Uniqueness of $C^2$ solutions to the forward Goursat BVP for `kernelKa c` on `triangleA`. -/
theorem eqOn_kernelKa_of_pde {K : ℝ → ℝ → ℝ} {c : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : ContDiffOn ℝ 2 (Function.uncurry K) U) (hsub : triangleA ⊆ U)
    (hpde : ∀ x y : ℝ, 0 < y → y < x → x < 1 →
      pderivYY K x y - pderivXX K x y + c * K x y = 0)
    (hbc0 : ∀ x ∈ Icc (0 : ℝ) 1, pderivY K x 0 = 0)
    (hbcd : ∀ x ∈ Icc (0 : ℝ) 1, K x x = -(1 / 2) * c * x) :
    EqOn (Function.uncurry K) (Function.uncurry (kernelKa c)) triangleA := by
  have hKa : ContDiffOn ℝ 2 (Function.uncurry (kernelKa c)) U :=
    (contDiff_kernelKa c).contDiffOn.of_le (by simp)
  have hDiff : ContDiffOn ℝ 2 (Function.uncurry fun s t ↦ K s t - kernelKa c s t) U := hK.sub hKa
  have hz := goursat_zero_on_triangleA hU hDiff hsub
    (fun x y hy hyx hx1 ↦ by
      obtain ⟨_, hXX, hYY⟩ := pderiv_sub_on hU hK hKa (hsub ⟨hy.le, hyx.le, hx1.le⟩)
      rw [hXX, hYY]; linarith [hpde x y hy hyx hx1, kernelKa_pde c x y])
    (fun x hx ↦ by
      obtain ⟨hY, _, _⟩ := pderiv_sub_on hU hK hKa (hsub ⟨le_rfl, hx.1, hx.2⟩)
      rw [hY, hbc0 x hx, kernelKa_bc_y_zero, sub_self])
    (fun x hx ↦ by rw [hbcd x hx, kernelKa_bc_diag, sub_self])
  intro p hp; exact sub_eq_zero.mp (hz hp)

/-- Uniqueness of $C^2$ solutions to the inverse Goursat BVP for `kernelLa c` on `triangleA`. -/
theorem eqOn_kernelLa_of_pde {L : ℝ → ℝ → ℝ} {c : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 2 (Function.uncurry L) U) (hsub : triangleA ⊆ U)
    (hpde : ∀ x y : ℝ, 0 < y → y < x → x < 1 →
      pderivXX L x y - pderivYY L x y + c * L x y = 0)
    (hbc0 : ∀ x ∈ Icc (0 : ℝ) 1, pderivY L x 0 = 0)
    (hbcd : ∀ x ∈ Icc (0 : ℝ) 1, L x x = -(1 / 2) * c * x) :
    EqOn (Function.uncurry L) (Function.uncurry (kernelLa c)) triangleA := by
  have hLa : ContDiffOn ℝ 2 (Function.uncurry (kernelLa c)) U :=
    (contDiff_kernelLa c).contDiffOn.of_le (by simp)
  have hDiff : ContDiffOn ℝ 2 (Function.uncurry fun s t ↦ L s t - kernelLa c s t) U := hL.sub hLa
  have hz := goursat_zero_on_triangleA hU hDiff hsub (c := -c)
    (fun x y hy hyx hx1 ↦ by
      obtain ⟨_, hXX, hYY⟩ := pderiv_sub_on hU hL hLa (hsub ⟨hy.le, hyx.le, hx1.le⟩)
      rw [hXX, hYY]; linarith [hpde x y hy hyx hx1, kernelLa_pde c x y])
    (fun x hx ↦ by
      obtain ⟨hY, _, _⟩ := pderiv_sub_on hU hL hLa (hsub ⟨le_rfl, hx.1, hx.2⟩)
      rw [hY, hbc0 x hx, kernelLa_bc_y_zero, sub_self])
    (fun x hx ↦ by rw [hbcd x hx, kernelLa_bc_diag, sub_self])
  intro p hp; exact sub_eq_zero.mp (hz hp)

/-- Uniqueness of $C^2$ solutions to the observer Goursat BVP for `kernelKb c` on `triangleB`. -/
theorem eqOn_kernelKb_of_pde {K : ℝ → ℝ → ℝ} {c : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : ContDiffOn ℝ 2 (Function.uncurry K) U) (hsub : triangleB ⊆ U)
    (hpde : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      pderivXX K x y - pderivYY K x y + c * K x y = 0)
    (hbc0 : ∀ y ∈ Icc (0 : ℝ) 1, pderivX K 0 y = 0)
    (hbcd : ∀ x ∈ Icc (0 : ℝ) 1, K x x = -(1 / 2) * c * x) :
    EqOn (Function.uncurry K) (Function.uncurry (kernelKb c)) triangleB := by
  let K' : ℝ → ℝ → ℝ := fun x y ↦ K y x
  let U' : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.2, p.1)) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_snd.prodMk continuous_fst)
  have hK' : ContDiffOn ℝ 2 (Function.uncurry K') U' :=
    hK.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ h ↦ h
  have heq := eqOn_kernelKa_of_pde hU' hK' (fun p hp ↦ hsub hp)
    (fun x y hy hyx hx1 ↦ hpde y x hy hyx hx1) hbc0 hbcd
  intro p hp; exact heq (x := (p.2, p.1)) hp

end GoursatUniqueness

/-! ### Section 4: Volterra reciprocity via the wave equation -/

section VolterraReciprocity

private theorem wave_eq_zero_of_bc {R : ℝ → ℝ → ℝ} (hR : ContDiff ℝ 2 (Function.uncurry R))
    (hpde : ∀ x y : ℝ, pderivXX R x y - pderivYY R x y = 0)
    (hbc0 : ∀ x : ℝ, pderivY R x 0 = 0) (hbcd : ∀ x : ℝ, R x x = 0) (x y : ℝ) : R x y = 0 := by
  have hderiv_mixed : ∀ ξ η : ℝ,
      deriv (fun t ↦ deriv (fun s ↦ charLift R s t) ξ) η = 0 := fun ξ η ↦ by
    have hm := charLift_mixed_deriv isOpen_univ hR.contDiffOn (mem_univ _) (ξ := ξ) (η := η)
    rw [hpde] at hm; simpa using hm.deriv
  have hderiv_ξ : ∀ ξ η : ℝ, deriv (fun s ↦ charLift R s η) ξ = 0 := fun ξ η ↦ by
    have hconst := is_const_of_deriv_eq_zero (fun t ↦
      (charLift_mixed_deriv isOpen_univ hR.contDiffOn (mem_univ _)
        (ξ := ξ) (η := t)).differentiableAt) (hderiv_mixed ξ) η 0
    have h0 : deriv (fun s ↦ charLift R s 0) ξ = 0 := by
      have heq : (fun s ↦ charLift R s 0) = fun _ ↦ (0 : ℝ) :=
        funext fun s ↦ by simpa only [charLift, add_zero, sub_zero] using hbcd (s / 2)
      rw [heq, deriv_const]
    exact hconst.trans h0
  have hchar_const : ∀ ξ η : ℝ, charLift R ξ η = charLift R η η := fun ξ η ↦
    is_const_of_deriv_eq_zero (fun s ↦
      (charLift_hasDeriv_partials isOpen_univ hR.contDiffOn (mem_univ _)
        (ξ := s) (η := η)).1.differentiableAt) (fun s ↦ hderiv_ξ s η) ξ η
  have hdiag_zero : ∀ η : ℝ, charLift R η η = 0 := by
    have hder : ∀ t : ℝ, deriv (fun r ↦ R r 0) t = 0 := fun t ↦ by
      have hp := (charLift_hasDeriv_partials isOpen_univ hR.contDiffOn (mem_univ _)
        (ξ := t) (η := t)).1.deriv
      have ht1 : (t + t) / 2 = t := by ring
      have ht2 : (t - t) / 2 = 0 := by ring
      rw [ht1, ht2, hbc0 t, add_zero, hderiv_ξ t t] at hp
      change pderivX R t 0 = 0
      linarith
    have hc := is_const_of_deriv_eq_zero (fun t ↦
      (hasDerivAt_fst_pderivX isOpen_univ (by norm_num) hR.contDiffOn
        (mem_univ (t, 0))).differentiableAt) hder
    intro η
    have hm : charLift R η η = R η 0 := by simp only [charLift]; congr 1 <;> ring
    rw [hm]; exact (hc η 0).trans (hbcd 0)
  have htot := (hchar_const (x + y) (x - y)).trans (hdiag_zero (x - y))
  have hm : R x y = charLift R (x + y) (x - y) := by simp only [charLift]; congr 1 <;> ring
  rw [hm, htot]

/-- Variable upper-endpoint Leibniz formula for a $C^\infty$ bivariate kernel. -/
theorem hasDerivAt_integral_right_param {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (a x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ z in a..x, φ x z) (φ x₀ x₀ + ∫ z in a..x₀, pderivX φ x₀ z) x₀ := by
  let G₁ : ℝ → ℝ := fun x ↦ ∫ z in a..x₀, φ x z
  let G₂ : ℝ → ℝ := fun x ↦ ∫ z in x₀..x, φ x₀ z
  let rem : ℝ → ℝ := fun x ↦ ∫ z in x₀..x, (φ x z - φ x₀ z)
  have hG₁ : HasDerivAt G₁ (∫ z in a..x₀, pderivX φ x₀ z) x₀ := by
    have hpar := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      (hφ.contDiffOn.of_le (by simp)) (subset_univ _) (x₀ := x₀) (a := a) (b := x₀)
    refine hpar.2.congr_deriv (intervalIntegral.integral_congr fun z _ ↦ ?_)
    exact (pderivX_eq_fderiv isOpen_univ (by simp) hφ.contDiffOn (mem_univ _)).symm
  have hG₂ : HasDerivAt G₂ (φ x₀ x₀) x₀ := by
    have hc : Continuous (fun z ↦ φ x₀ z) :=
      hφ.continuous.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x₀ x₀)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x₀)) hc.continuousAt
  have hrem : HasDerivAt rem 0 x₀ := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod
      (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
      (contDiff_pderivX hφ).continuous.continuousOn
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
      (hM (x₀, x₀) ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩)
    have hrem_bound : ∀ x ∈ Metric.closedBall x₀ 1, |rem x| ≤ M * ‖x - x₀‖ ^ 2 := by
      intro x hx
      have hdiff : ∀ z ∈ uIcc x₀ x, |φ x z - φ x₀ z| ≤ M * ‖x - x₀‖ := by
        intro z hz
        have hz1 : z ∈ Metric.closedBall x₀ 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
          rcases le_total x₀ x with hle | hle
          · rw [uIcc_of_le hle] at hz
            exact abs_sub_le_iff.mpr ⟨by linarith [hz.2, abs_le.mp hx |>.2],
              by linarith [hz.1, abs_le.mp hx |>.1]⟩
          · rw [uIcc_of_ge hle] at hz
            exact abs_sub_le_iff.mpr ⟨by linarith [hz.2, abs_le.mp hx |>.2],
              by linarith [hz.1, abs_le.mp hx |>.1]⟩
        have hderiv : ∀ s ∈ Metric.closedBall x₀ 1, DifferentiableAt ℝ (fun r ↦ φ r z) s :=
          fun s _ ↦ (hasDerivAt_fst_pderivX isOpen_univ (by simp) hφ.contDiffOn
            (mem_univ (s, z))).differentiableAt
        have hbd : ∀ s ∈ Metric.closedBall x₀ 1, ‖deriv (fun r ↦ φ r z) s‖ ≤ M :=
          fun s hs ↦ hM (s, z) ⟨hs, hz1⟩
        have hmvt := (convex_closedBall x₀ 1).norm_image_sub_le_of_norm_deriv_le hderiv hbd
          (Metric.mem_closedBall_self zero_le_one) hx
        simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
      have hint_norm : ‖rem x‖ ≤ (M * ‖x - x₀‖) * |x - x₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ by
          simpa [Real.norm_eq_abs] using hdiff z (uIoc_subset_uIcc hz)
      simpa [rem, Real.norm_eq_abs, sq, mul_assoc, mul_left_comm] using hint_norm
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.trans_isBigO ?_ (Asymptotics.isBigO_refl (fun x ↦ x - x₀) (𝓝 x₀))
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one,
      Metric.ball_mem_nhds x₀ (div_pos hc (add_pos_of_nonneg_of_pos hM_nn zero_lt_one))]
      with x hx1 hx2
    have hnorm := hrem_bound x hx1
    have hdist : ‖x - x₀‖ < c / (M + 1) := by simpa [dist_eq_norm] using hx2
    calc ‖rem x - rem x₀ - (x - x₀) • 0‖ = |rem x| := by simp [rem, Real.norm_eq_abs]
      _ ≤ M * ‖x - x₀‖ ^ 2 := hnorm
      _ ≤ (M + 1) * ‖x - x₀‖ * ‖x - x₀‖ := by
          have : 0 ≤ ‖x - x₀‖ ^ 2 := sq_nonneg _; nlinarith [norm_nonneg (x - x₀)]
      _ ≤ (M + 1) * (c / (M + 1)) * ‖x - x₀‖ := by gcongr
      _ = c * ‖x - x₀‖ := by field_simp [(by linarith : M + 1 ≠ 0)]
  have heq : (fun x ↦ ∫ z in a..x, φ x z) = fun x ↦ G₁ x + G₂ x + rem x := by
    ext x
    have hc₁ : Continuous (fun z ↦ φ x z) :=
      hφ.continuous.comp (continuous_const.prodMk continuous_id)
    have hc₂ : Continuous (fun z ↦ φ x₀ z) :=
      hφ.continuous.comp (continuous_const.prodMk continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc₁.intervalIntegrable a x₀ (μ := volume)) (hc₁.intervalIntegrable x₀ x (μ := volume))
    have hsub := intervalIntegral.integral_sub (hc₁.intervalIntegrable x₀ x (μ := volume))
      (hc₂.intervalIntegrable x₀ x (μ := volume))
    dsimp [G₁, G₂, rem]; linarith
  rw [heq]; exact ((hG₁.fun_add hG₂).fun_add hrem).congr_deriv (by ring)

/-- Variable lower-endpoint Leibniz formula for a $C^\infty$ bivariate kernel. -/
theorem hasDerivAt_integral_left_param {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (b y₀ : ℝ) :
    HasDerivAt (fun y ↦ ∫ z in y..b, φ y z) (-φ y₀ y₀ + ∫ z in y₀..b, pderivX φ y₀ z) y₀ := by
  have heq : (fun y ↦ ∫ z in y..b, φ y z) = fun y ↦ -(∫ z in b..y, φ y z) :=
    funext fun y ↦ intervalIntegral.integral_symm b y
  rw [heq]
  refine (hasDerivAt_integral_right_param hφ b y₀).neg.congr_deriv ?_
  rw [intervalIntegral.integral_symm y₀ b]; ring

private def volterraProd (K₁ K₂ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := ∫ z in y..x, K₁ x z * K₂ z y

private theorem contDiff_volterraProd {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : ContDiff ℝ ∞ (Function.uncurry K₁)) (hK₂ : ContDiff ℝ ∞ (Function.uncurry K₂)) :
    ContDiff ℝ ∞ (Function.uncurry (volterraProd K₁ K₂)) := by
  have heq : Function.uncurry (volterraProd K₁ K₂) = fun p : ℝ × ℝ ↦
      (p.1 - p.2) * ∫ t in (0 : ℝ)..1,
        K₁ p.1 (p.2 + t * (p.1 - p.2)) * K₂ (p.2 + t * (p.1 - p.2)) p.2 := by
    ext ⟨x, y⟩; dsimp [volterraProd]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hc := intervalIntegral.integral_comp_mul_add (fun z ↦ K₁ x z * K₂ z y) hne y
        (a := 0) (b := 1)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hc
      rw [show (fun t : ℝ ↦ K₁ x (y + t * (x - y)) * K₂ (y + t * (x - y)) y) =
          fun t : ℝ ↦ K₁ x ((x - y) * t + y) * K₂ ((x - y) * t + y) y from
        funext fun t ↦ by ring_nf, hc, mul_inv_cancel_left₀ hne]
  rw [heq]
  have hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
      K₁ q.1.1 (q.1.2 + q.2 * (q.1.1 - q.1.2)) *
        K₂ (q.1.2 + q.2 * (q.1.1 - q.1.2)) q.1.2) :=
    (hK₁.comp ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).add
      (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub
        (contDiff_snd.comp contDiff_fst)))))).mul
      (hK₂.comp (((contDiff_snd.comp contDiff_fst).add (contDiff_snd.mul
        ((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)))).prodMk
        (contDiff_snd.comp contDiff_fst)))
  exact (contDiff_fst.sub contDiff_snd).mul hf.parametric_intervalIntegral

private theorem volterraProd_wave_pde {K₁ K₂ : ℝ → ℝ → ℝ} {c₁ c₂ α : ℝ}
    (hK₁ : ContDiff ℝ ∞ (Function.uncurry K₁)) (hK₂ : ContDiff ℝ ∞ (Function.uncurry K₂))
    (hpde₁ : ∀ x z, pderivXX K₁ x z - pderivYY K₁ x z = c₁ * K₁ x z)
    (hpde₂ : ∀ z y, pderivXX K₂ z y - pderivYY K₂ z y = c₂ * K₂ z y)
    (hc : c₁ + c₂ = 0)
    (hdiag₁ : ∀ x, K₁ x x = α * x)
    (hdiag₂ : ∀ x, K₂ x x = α * x) (x y : ℝ) :
    pderivXX (volterraProd K₁ K₂) x y - pderivYY (volterraProd K₁ K₂) x y =
      2 * α * K₂ x y + 2 * α * K₁ x y := by
  have hφX : ∀ y', ContDiff ℝ ∞ (Function.uncurry (fun s z ↦ K₁ s z * K₂ z y')) := fun y' ↦
    (hK₁.comp (contDiff_fst.prodMk contDiff_snd)).mul
      (hK₂.comp (contDiff_snd.prodMk contDiff_const))
  have hφXX : ∀ y', ContDiff ℝ ∞ (Function.uncurry (fun s z ↦ pderivX K₁ s z * K₂ z y')) :=
    fun y' ↦ ((contDiff_pderivX hK₁).comp (contDiff_fst.prodMk contDiff_snd)).mul
      (hK₂.comp (contDiff_snd.prodMk contDiff_const))
  have hφY : ∀ x', ContDiff ℝ ∞ (Function.uncurry (fun t z ↦ K₁ x' z * K₂ z t)) := fun x' ↦
    (hK₁.comp (contDiff_const.prodMk contDiff_snd)).mul
      (hK₂.comp (contDiff_snd.prodMk contDiff_fst))
  have hφYY : ∀ x', ContDiff ℝ ∞ (Function.uncurry (fun t z ↦ K₁ x' z * pderivY K₂ z t)) :=
    fun x' ↦ (hK₁.comp (contDiff_const.prodMk contDiff_snd)).mul
      ((contDiff_pderivY hK₂).comp (contDiff_snd.prodMk contDiff_fst))
  have hX1 : ∀ s, pderivX (volterraProd K₁ K₂) s y =
      K₁ s s * K₂ s y + ∫ z in y..s, pderivX K₁ s z * K₂ z y := fun s ↦ by
    have hd := hasDerivAt_integral_right_param (hφX y) y s
    have hp : ∀ z, pderivX (fun s' z' ↦ K₁ s' z' * K₂ z' y) s z =
        pderivX K₁ s z * K₂ z y := fun z ↦ by
      rw [pderivX_def]
      exact ((hasDerivAt_fst_pderivX isOpen_univ (by simp) hK₁.contDiffOn
        (mem_univ (s, z))).mul_const (K₂ z y)).deriv
    simpa [pderivX_def, volterraProd, hp] using hd.deriv
  have hXX : pderivXX (volterraProd K₁ K₂) x y =
      (α * K₂ x y + K₁ x x * pderivX K₂ x y + pderivX K₁ x x * K₂ x y) +
        ∫ z in y..x, pderivXX K₁ x z * K₂ z y := by
    have hdK₂ := hasDerivAt_fst_pderivX isOpen_univ (by simp) hK₂.contDiffOn (mem_univ (x, y))
    have hdiag_d : HasDerivAt (fun s ↦ K₁ s s * K₂ s y)
        (α * K₂ x y + K₁ x x * pderivX K₂ x y) x := by
      have hfun : (fun s ↦ K₁ s s * K₂ s y) = fun s ↦ α * s * K₂ s y :=
        funext fun s ↦ by rw [hdiag₁ s]
      rw [hfun]
      exact (((hasDerivAt_id' x).const_mul α).fun_mul hdK₂).congr_deriv (by rw [hdiag₁ x]; ring)
    have hint_d := hasDerivAt_integral_right_param (hφXX y) y x
    have hp : ∀ z, pderivX (fun s' z' ↦ pderivX K₁ s' z' * K₂ z' y) x z =
        pderivXX K₁ x z * K₂ z y := fun z ↦ by
      rw [pderivX_def, pderivXX_def]
      exact ((hasDerivAt_fst_pderivX isOpen_univ (by simp) (contDiff_pderivX hK₁).contDiffOn
        (mem_univ (x, z))).mul_const (K₂ z y)).deriv
    rw [pderivXX_def, funext hX1, (hdiag_d.fun_add hint_d).deriv]
    simp only [hp]; ring
  have hY1 : ∀ t, pderivY (volterraProd K₁ K₂) x t =
      -(K₁ x t * K₂ t t) + ∫ z in t..x, K₁ x z * pderivY K₂ z t := fun t ↦ by
    have hd := hasDerivAt_integral_left_param (hφY x) x t
    have hp : ∀ z, pderivX (fun t' z' ↦ K₁ x z' * K₂ z' t') t z =
        K₁ x z * pderivY K₂ z t := fun z ↦ by
      rw [pderivX_def]
      exact ((hasDerivAt_snd_pderivY isOpen_univ (by simp) hK₂.contDiffOn
        (mem_univ (z, t))).const_mul (K₁ x z)).deriv
    simpa [pderivY_def, volterraProd, hp] using hd.deriv
  have hYY : pderivYY (volterraProd K₁ K₂) x y =
      (-(pderivY K₁ x y * K₂ y y + K₁ x y * α) - K₁ x y * pderivY K₂ y y) +
        ∫ z in y..x, K₁ x z * pderivYY K₂ z y := by
    have hdK₁ := hasDerivAt_snd_pderivY isOpen_univ (by simp) hK₁.contDiffOn (mem_univ (x, y))
    have hdiag_d : HasDerivAt (fun t ↦ -(K₁ x t * K₂ t t))
        (-(pderivY K₁ x y * K₂ y y + K₁ x y * α)) y := by
      have hfun : (fun t ↦ -(K₁ x t * K₂ t t)) = fun t ↦ -(K₁ x t * (α * t)) :=
        funext fun t ↦ by rw [hdiag₂ t]
      rw [hfun]
      exact (hdK₁.fun_mul ((hasDerivAt_id' y).const_mul α)).neg.congr_deriv
        (by rw [hdiag₂ y]; ring)
    have hint_d := hasDerivAt_integral_left_param (hφYY x) x y
    have hp : ∀ z, pderivX (fun t' z' ↦ K₁ x z' * pderivY K₂ z' t') y z =
        K₁ x z * pderivYY K₂ z y := fun z ↦ by
      rw [pderivX_def, pderivYY_def]
      exact ((hasDerivAt_snd_pderivY isOpen_univ (by simp) (contDiff_pderivY hK₂).contDiffOn
        (mem_univ (z, y))).const_mul (K₁ x z)).deriv
    rw [pderivYY_def, funext hY1, (hdiag_d.fun_add hint_d).deriv]
    simp only [hp]; ring
  have hibp : ∫ z in y..x, (pderivXX K₁ x z * K₂ z y - K₁ x z * pderivYY K₂ z y) =
      (pderivY K₁ x x * K₂ x y - K₁ x x * pderivX K₂ x y) -
        (pderivY K₁ x y * K₂ y y - K₁ x y * pderivX K₂ y y) := by
    have hderiv_z : ∀ z ∈ uIcc y x,
        HasDerivAt (fun r ↦ pderivY K₁ x r * K₂ r y - K₁ x r * pderivX K₂ r y)
          (pderivYY K₁ x z * K₂ z y - K₁ x z * pderivXX K₂ z y) z := fun z _ ↦ by
      have hK1z := hasDerivAt_snd_pderivY isOpen_univ (by simp) hK₁.contDiffOn (mem_univ (x, z))
      have hY1z := hasDerivAt_snd_pderivY isOpen_univ (by simp) (contDiff_pderivY hK₁).contDiffOn
        (mem_univ (x, z))
      have hK2z := hasDerivAt_fst_pderivX isOpen_univ (by simp) hK₂.contDiffOn (mem_univ (z, y))
      have hX2z := hasDerivAt_fst_pderivX isOpen_univ (by simp) (contDiff_pderivX hK₂).contDiffOn
        (mem_univ (z, y))
      exact ((hY1z.fun_mul hK2z).fun_sub (hK1z.fun_mul hX2z)).congr_deriv (by
        change pderivYY K₁ x z * K₂ z y + pderivY K₁ x z * pderivX K₂ z y -
          (pderivY K₁ x z * pderivX K₂ z y + K₁ x z * pderivXX K₂ z y) = _
        ring)
    have heq_int : ∫ z in y..x, (pderivXX K₁ x z * K₂ z y - K₁ x z * pderivYY K₂ z y) =
        ∫ z in y..x, (pderivYY K₁ x z * K₂ z y - K₁ x z * pderivXX K₂ z y) :=
      intervalIntegral.integral_congr fun z _ ↦ by
        have h1 := hpde₁ x z; have h2 := hpde₂ z y
        calc pderivXX K₁ x z * K₂ z y - K₁ x z * pderivYY K₂ z y
            = (pderivYY K₁ x z + c₁ * K₁ x z) * K₂ z y -
                K₁ x z * (pderivXX K₂ z y - c₂ * K₂ z y) := by rw [← h1, ← h2]; ring
          _ = pderivYY K₁ x z * K₂ z y - K₁ x z * pderivXX K₂ z y +
                (c₁ + c₂) * K₁ x z * K₂ z y := by ring
          _ = pderivYY K₁ x z * K₂ z y - K₁ x z * pderivXX K₂ z y := by rw [hc]; ring
    have hc_int : IntervalIntegrable
        (fun z ↦ pderivYY K₁ x z * K₂ z y - K₁ x z * pderivXX K₂ z y) volume y x :=
      (((contDiff_pderivY (contDiff_pderivY hK₁)).continuous.comp
        (continuous_const.prodMk continuous_id)).mul (hK₂.continuous.comp
        (continuous_id.prodMk continuous_const))).sub ((hK₁.continuous.comp
        (continuous_const.prodMk continuous_id)).mul ((contDiff_pderivX
        (contDiff_pderivX hK₂)).continuous.comp (continuous_id.prodMk continuous_const)))
        |>.intervalIntegrable y x
    rw [heq_int]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_z hc_int
  have hint_sub : (∫ z in y..x, pderivXX K₁ x z * K₂ z y) -
      (∫ z in y..x, K₁ x z * pderivYY K₂ z y) =
      ∫ z in y..x, (pderivXX K₁ x z * K₂ z y - K₁ x z * pderivYY K₂ z y) := by
    have hci1 : IntervalIntegrable (fun z ↦ pderivXX K₁ x z * K₂ z y) volume y x :=
      (((contDiff_pderivX (contDiff_pderivX hK₁)).continuous.comp
        (continuous_const.prodMk continuous_id)).mul
        (hK₂.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable y x
    have hci2 : IntervalIntegrable (fun z ↦ K₁ x z * pderivYY K₂ z y) volume y x :=
      ((hK₁.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((contDiff_pderivY (contDiff_pderivY hK₂)).continuous.comp
          (continuous_id.prodMk continuous_const))).intervalIntegrable y x
    exact (intervalIntegral.integral_sub hci1 hci2).symm
  have hdiag_deriv : ∀ {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K))
      (hd : ∀ r, K r r = α * r) (r : ℝ), pderivX K r r + pderivY K r r = α := fun {K} hK hd r ↦ by
    let diag : ℝ → ℝ × ℝ := fun s ↦ (s, s)
    let hpair : HasDerivAt diag ((1 : ℝ), (1 : ℝ)) r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_id' r)
    have hcomp : HasDerivAt (fun s : ℝ ↦ Function.uncurry K (s, s))
        (fderiv ℝ (Function.uncurry K) (r, r) ((1 : ℝ), (1 : ℝ))) r := by
      have hKfd : HasFDerivAt (Function.uncurry K)
          (fderiv ℝ (Function.uncurry K) (r, r)) (diag r) :=
        (hK.differentiable (by simp) (r, r)).hasFDerivAt
      have hf : HasFDerivAt (fun s : ℝ ↦ Function.uncurry K (diag s))
          ((fderiv ℝ (Function.uncurry K) (r, r)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (1 : ℝ)))) r :=
        hKfd.comp r hpair.hasFDerivAt
      simpa [diag] using hf.hasDerivAt
    have hfun : (fun s ↦ Function.uncurry K (s, s)) = fun s ↦ α * s :=
      funext fun s ↦ by simpa using hd s
    have hder := hcomp.deriv
    rw [hfun] at hder
    have hvec : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, ← pderivX_eq_fderiv isOpen_univ (by simp) hK.contDiffOn (mem_univ _),
      ← pderivY_eq_fderiv isOpen_univ (by simp) hK.contDiffOn (mem_univ _)] at hder
    simpa using hder.symm
  have hd_K1 := hdiag_deriv hK₁ hdiag₁ x
  have hd_K2 := hdiag_deriv hK₂ hdiag₂ y
  rw [hXX, hYY]
  linear_combination hint_sub + hibp + K₂ x y * hd_K1 + K₁ x y * hd_K2

private theorem reciprocity_of_pde {c : ℝ} {K₁ K₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ}
    (hK₁ : ContDiff ℝ ∞ (Function.uncurry K₁)) (hK₂ : ContDiff ℝ ∞ (Function.uncurry K₂))
    (hpde₁ : ∀ x z, pderivXX K₁ x z - pderivYY K₁ x z = c₁ * K₁ x z)
    (hpde₂ : ∀ z y, pderivXX K₂ z y - pderivYY K₂ z y = c₂ * K₂ z y)
    (hc : c₁ + c₂ = 0) (hbc0₂ : ∀ z, pderivY K₂ z 0 = 0)
    (hdiag₁ : ∀ x, K₁ x x = -(c / 2) * x)
    (hdiag₂ : ∀ x, K₂ x x = -(c / 2) * x)
    (hdiff : ∀ s t, pderivXX (fun a b ↦ kernelLa c a b - kernelKa c a b) s t -
      pderivYY (fun a b ↦ kernelLa c a b - kernelKa c a b) s t = -c * K₂ s t - c * K₁ s t)
    (x y : ℝ) :
    kernelLa c x y - kernelKa c x y = ∫ z in y..x, K₁ x z * K₂ z y := by
  let R : ℝ → ℝ → ℝ := fun s t ↦ kernelLa c s t - kernelKa c s t - volterraProd K₁ K₂ s t
  have hV : ContDiff ℝ ∞ (Function.uncurry (volterraProd K₁ K₂)) := contDiff_volterraProd hK₁ hK₂
  have hSub : ContDiff ℝ ∞ (Function.uncurry (fun s t ↦ kernelLa c s t - kernelKa c s t)) :=
    (contDiff_kernelLa c).sub (contDiff_kernelKa c)
  have hR : ContDiff ℝ 2 (Function.uncurry R) := (hSub.sub hV).of_le (by simp)
  have hpdeR : ∀ s t, pderivXX R s t - pderivYY R s t = 0 := fun s t ↦ by
    obtain ⟨_, h1X, h1Y⟩ := pderiv_sub_on isOpen_univ (hSub.contDiffOn.of_le (m := 2) (by norm_num))
      (hV.contDiffOn.of_le (m := 2) (by norm_num)) (mem_univ (s, t))
    have hw := volterraProd_wave_pde hK₁ hK₂ hpde₁ hpde₂ hc hdiag₁ hdiag₂ s t
    change pderivXX (fun a b ↦ (kernelLa c a b - kernelKa c a b) - volterraProd K₁ K₂ a b) s t -
      pderivYY (fun a b ↦ (kernelLa c a b - kernelKa c a b) - volterraProd K₁ K₂ a b) s t = 0
    rw [h1X, h1Y]
    linarith [hdiff s t]
  have hbc0R : ∀ s, pderivY R s 0 = 0 := fun s ↦ by
    obtain ⟨h1, _, _⟩ := pderiv_sub_on isOpen_univ (hSub.contDiffOn.of_le (m := 2) (by norm_num))
      (hV.contDiffOn.of_le (m := 2) (by norm_num)) (mem_univ (s, 0))
    obtain ⟨h2, _, _⟩ := pderiv_sub_on isOpen_univ
      ((contDiff_kernelLa c).contDiffOn.of_le (m := 2) (by norm_num))
      ((contDiff_kernelKa c).contDiffOn.of_le (m := 2) (by norm_num)) (mem_univ (s, 0))
    have hYv : pderivY (volterraProd K₁ K₂) s 0 = 0 := by
      have hφY : ContDiff ℝ ∞ (Function.uncurry (fun t z ↦ K₁ s z * K₂ z t)) :=
        (hK₁.comp (contDiff_const.prodMk contDiff_snd)).mul
          (hK₂.comp (contDiff_snd.prodMk contDiff_fst))
      have hd := hasDerivAt_integral_left_param hφY s 0
      have hp : ∀ z, pderivX (fun t' z' ↦ K₁ s z' * K₂ z' t') 0 z = 0 := fun z ↦ by
        rw [pderivX_def]
        have h2d := (hasDerivAt_snd_pderivY isOpen_univ (by simp) hK₂.contDiffOn
          (mem_univ (z, 0))).const_mul (K₁ s z)
        simpa [hbc0₂ z] using h2d.deriv
      have h00 : K₂ 0 0 = 0 := by simpa using hdiag₂ 0
      simpa [pderivY_def, volterraProd, hp, h00] using hd.deriv
    change pderivY (fun a b ↦ (kernelLa c a b - kernelKa c a b) - volterraProd K₁ K₂ a b) s 0 = 0
    rw [h1]
    change pderivY (fun a b ↦ kernelLa c a b - kernelKa c a b) s 0 -
      pderivY (volterraProd K₁ K₂) s 0 = 0
    rw [h2, kernelLa_bc_y_zero, kernelKa_bc_y_zero, hYv]; ring
  have hbcdR : ∀ s, R s s = 0 := fun s ↦ by
    dsimp [R, volterraProd]; rw [intervalIntegral.integral_same, kernelLa_bc_diag, kernelKa_bc_diag]
    ring
  have h0 := wave_eq_zero_of_bc hR hpdeR hbc0R hbcdR x y
  dsimp [R, volterraProd] at h0; linarith

/-- Pointwise Volterra reciprocity:
$\ell^a(c; x, y) - k^a(c; x, y) = \int_y^x k^a(c; x, z)\,\ell^a(c; z, y)\,dz$. -/
theorem kernelLa_sub_kernelKa_eq_integral_ka_la (c x y : ℝ) :
    kernelLa c x y - kernelKa c x y = ∫ z in y..x, kernelKa c x z * kernelLa c z y :=
  reciprocity_of_pde (contDiff_kernelKa c) (contDiff_kernelLa c)
    (fun u v ↦ by linarith [kernelKa_pde c u v]) (fun u v ↦ by linarith [kernelLa_pde c u v])
    (add_neg_cancel c) (kernelLa_bc_y_zero c)
    (fun u ↦ by rw [kernelKa_bc_diag]; ring) (fun u ↦ by rw [kernelLa_bc_diag]; ring)
    (fun s t ↦ by
      obtain ⟨_, hX, hY⟩ := pderiv_sub_on isOpen_univ
        ((contDiff_kernelLa c).contDiffOn.of_le (m := 2) (by norm_num))
        ((contDiff_kernelKa c).contDiffOn.of_le (m := 2) (by norm_num)) (mem_univ (s, t))
      rw [hX, hY]; linarith [kernelLa_pde c s t, kernelKa_pde c s t]) x y

/-- Symmetric Volterra reciprocity:
$\ell^a(c; x, y) - k^a(c; x, y) = \int_y^x \ell^a(c; x, z)\,k^a(c; z, y)\,dz$. -/
theorem kernelLa_sub_kernelKa_eq_integral_la_ka (c x y : ℝ) :
    kernelLa c x y - kernelKa c x y = ∫ z in y..x, kernelLa c x z * kernelKa c z y :=
  reciprocity_of_pde (contDiff_kernelLa c) (contDiff_kernelKa c)
    (fun u v ↦ by linarith [kernelLa_pde c u v]) (fun u v ↦ by linarith [kernelKa_pde c u v])
    (neg_add_cancel c) (kernelKa_bc_y_zero c)
    (fun u ↦ by rw [kernelLa_bc_diag]; ring) (fun u ↦ by rw [kernelKa_bc_diag]; ring)
    (fun s t ↦ by
      obtain ⟨_, hX, hY⟩ := pderiv_sub_on isOpen_univ
        ((contDiff_kernelLa c).contDiffOn.of_le (m := 2) (by norm_num))
        ((contDiff_kernelKa c).contDiffOn.of_le (m := 2) (by norm_num)) (mem_univ (s, t))
      rw [hX, hY]; linarith [kernelLa_pde c s t, kernelKa_pde c s t]) x y

/-- Observer Volterra reciprocity:
$\ell^b(c; x, y) - k^b(c; x, y) = \int_x^y k^b(c; x, z)\,\ell^b(c; z, y)\,dz$. -/
theorem kernelLb_sub_kernelKb_eq_integral_kb_lb (c x y : ℝ) :
    kernelLb c x y - kernelKb c x y = ∫ z in x..y, kernelKb c x z * kernelLb c z y := by
  simpa only [kernelLb_def, kernelKb_def, mul_comm] using
    kernelLa_sub_kernelKa_eq_integral_la_ka c y x

/-- Symmetric observer Volterra reciprocity:
$\ell^b(c; x, y) - k^b(c; x, y) = \int_x^y \ell^b(c; x, z)\,k^b(c; z, y)\,dz$. -/
theorem kernelLb_sub_kernelKb_eq_integral_lb_kb (c x y : ℝ) :
    kernelLb c x y - kernelKb c x y = ∫ z in x..y, kernelLb c x z * kernelKb c z y := by
  simpa only [kernelLb_def, kernelKb_def, mul_comm] using
    kernelLa_sub_kernelKa_eq_integral_ka_la c y x

end VolterraReciprocity

end Papers.arxiv_2309_00093

end
