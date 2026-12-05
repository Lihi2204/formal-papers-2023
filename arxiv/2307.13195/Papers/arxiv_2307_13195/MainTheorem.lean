module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.BacksteppingTransform
public import Papers.arxiv_2307_13195.InverseKernel
public import Papers.arxiv_2307_13195.TargetStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2307_13195.CascadeVolterra

/-!
# Exponential Stabilization of Coupled Hyperbolic PDE Ensembles (Theorem 1)

This module formalizes the main closed-loop stabilization theorem (`\label{main_theorem}`,
Theorem 1) of `arXiv:2307.13195v1`, together with the spatial $L^2_{x,y}$ norm equivalence of
the direct and inverse Volterra backstepping transformations, the lifting of scalar 3D prism
kernels (`IsScalarKernelPDESolution`) to $E = L^2([0, 1]; \mathbb{R})$ operator-valued kernels
(`IsKernelPDESolution`), and the concrete $L^2([0, 1]; \mathbb{R})$ specializations.

## Main declarations

* `jointSpatialNorm_backsteppingBeta_le`, `jointSpatialNorm_inverse_le`: spatial $L^2_{x,y}$
  equivalence bounds for the direct and inverse backstepping transformations (Section 4, lines
  545–584).
* `ensembleBackstepping_expStable`: Theorem 1, closed-loop exponential
  stability in `jointSpatialNorm` on any real Hilbert space $E$.
* `isKernelPDESolution_of_isScalarKernelPDESolution`: lifts a $C^1$ scalar 3D kernel solution
  $(k, \tilde{k})$ of eqs. (29)–(32) to an $E = L^2([0, 1]; \mathbb{R})$ solution of
  `IsKernelPDESolution` (eqs. (25)–(28)).
* `ensembleL2Backstepping_expStable`, `ensembleL2ScalarBackstepping_expStable`: concrete
  $E = L^2([0, 1]; \mathbb{R})$ realizations of Theorem 1 with multiplication operator
  $\boldsymbol{L}(x)$ and Hilbert–Schmidt integral operator $\boldsymbol{\Theta}(x)$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 3 (`\label{mkeq1}`–`\label{mkbound2}`, lines 364–393; Theorem 1 `\label{main_theorem}`,
    lines 403–423): `isKernelPDESolution_of_isScalarKernelPDESolution`,
    `ensembleBackstepping_expStable`.
  - Section 4 (lines 514–589): `jointSpatialNorm_backsteppingBeta_le`,
    `jointSpatialNorm_inverse_le`, `ensembleBackstepping_expStable`.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2307_13195

/-! ### 1. Spatial $L^2_{x,y}$ Norm Equivalence Helpers -/

section SpatialEquivalence

private def projTriDomainMain (p : ℝ × ℝ) : ℝ × ℝ :=
  let x' := max 0 (min 1 p.1)
  (x', max 0 (min x' p.2))

private lemma continuous_projTriDomainMain : Continuous projTriDomainMain := by
  unfold projTriDomainMain
  fun_prop

private lemma projTriDomainMain_mem (p : ℝ × ℝ) : projTriDomainMain p ∈ triDomain :=
  mem_triDomain_iff.2 ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_left _ p.2),
    max_le zero_le_one (min_le_left 1 p.1)⟩

private lemma projTriDomainMain_of_mem {p : ℝ × ℝ} (hp : p ∈ triDomain) :
    projTriDomainMain p = p := by
  rcases hp with ⟨h0, hξx, hx1⟩
  have hx' : max 0 (min 1 p.1) = p.1 := by
    rw [min_eq_right hx1, max_eq_right (h0.trans hξx)]
  simp [projTriDomainMain, hx', min_eq_right hξx, max_eq_right h0]

private lemma exists_extension_triDomainMain {F : Type*} [TopologicalSpace F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f triDomain) :
    ∃ g : ℝ × ℝ → F, Continuous g ∧ ∀ p ∈ triDomain, g p = f p :=
  ⟨f ∘ projTriDomainMain, hf.comp_continuous continuous_projTriDomainMain projTriDomainMain_mem,
    fun p hp ↦ by simp [projTriDomainMain_of_mem hp]⟩

private lemma exists_extension_unitIccMain {F : Type*} [TopologicalSpace F] {f : ℝ → F}
    (hf : ContinuousOn f unitIcc) :
    ∃ g : ℝ → F, Continuous g ∧ ∀ x ∈ unitIcc, g x = f x := by
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨fun x ↦ f (proj x),
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (proj x).2, ?_⟩
  intro x hx
  simp [proj, Set.projIcc_of_mem zero_le_one hx]

private lemma sq_integral_unitIcc_le_integral_sq {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) :
    (∫ x in (0 : ℝ)..1, f x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  set A : ℝ := ∫ x in (0 : ℝ)..1, f x
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (f x - A) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hf_int : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hf2_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h2A_int : IntervalIntegrable (fun x ↦ 2 * A * f x) volume 0 1 :=
    hf_int.const_mul (2 * A)
  have hsub_eq : (fun x ↦ (f x - A) ^ 2) = fun x ↦ f x ^ 2 - 2 * A * f x + A ^ 2 := by
    ext x; ring
  rw [hsub_eq, intervalIntegral.integral_add (hf2_int.sub h2A_int) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2_int h2A_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hnn
  have hA_eq : ∫ x in (0 : ℝ)..1, f x = A := rfl
  rw [hA_eq] at hnn
  linarith

private lemma jointSpatialNorm_volterra_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ} {u : ℝ → E} {v : ℝ → ℝ} {s K : ℝ}
    (hs : |s| ≤ 1) (hK : 0 ≤ K)
    (hk : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain)
    (hkTilde : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain)
    (hu : ContinuousOn u unitIcc) (hv : ContinuousOn v unitIcc)
    (hbound : ∀ p ∈ triDomain, ‖mkAugmented (k p.1 p.2) (kTilde p.1 p.2)‖ ≤ K) :
    jointSpatialNorm u
        (fun x ↦ v x + s * ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)) ≤
      (1 + K) * jointSpatialNorm u v := by
  obtain ⟨kExtU, hkExtU, hkExt_eq⟩ := exists_extension_triDomainMain hk
  obtain ⟨kTExtU, hkTExtU, hkTExt_eq⟩ := exists_extension_triDomainMain hkTilde
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_extension_unitIccMain hu
  obtain ⟨vExt, hvExt, hvExt_eq⟩ := exists_extension_unitIccMain hv
  let vOut : ℝ → ℝ :=
    fun x ↦ v x + s * ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)
  let I : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ)
  let IExt : ℝ → ℝ :=
    fun x ↦ ∫ ξ in (0 : ℝ)..x, (⟪kExtU (x, ξ), uExt ξ⟫_ℝ + kTExtU (x, ξ) * vExt ξ)
  have hIExt_cont : Continuous IExt := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_id
    exact ((hkExtU.comp (continuous_fst.prodMk continuous_snd)).inner
      (huExt.comp continuous_snd)).add
      ((hkTExtU.comp (continuous_fst.prodMk continuous_snd)).mul (hvExt.comp continuous_snd))
  have hI_eq : EqOn I IExt unitIcc := fun x hx ↦ by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hx.1] at hξ
    have hp : (x, ξ) ∈ triDomain := ⟨hξ.1, hξ.2, hx.2⟩
    have hξ1 : ξ ∈ unitIcc := ⟨hξ.1, hξ.2.trans hx.2⟩
    rw [hkExt_eq (x, ξ) hp, hkTExt_eq (x, ξ) hp, huExt_eq ξ hξ1, hvExt_eq ξ hξ1]
  have hI_cont : ContinuousOn I unitIcc := hIExt_cont.continuousOn.congr hI_eq
  have hvOut_cont : ContinuousOn vOut unitIcc := hv.add (continuousOn_const.mul hI_cont)
  let wNorm : ℝ → ℝ := fun x ↦ ‖mkAugmented (u x) (v x)‖
  let gNorm : ℝ → ℝ := fun x ↦ ‖mkAugmented (u x) (vOut x)‖
  have hwNorm_eq : wNorm = fun x ↦ Real.sqrt (‖u x‖ ^ 2 + (v x) ^ 2) := by
    ext x; dsimp [wNorm]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_mkAugmented_sq]
  have hgNorm_eq : gNorm = fun x ↦ Real.sqrt (‖u x‖ ^ 2 + (vOut x) ^ 2) := by
    ext x; dsimp [gNorm]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_mkAugmented_sq]
  have hwNorm_cont : ContinuousOn wNorm unitIcc := by
    rw [hwNorm_eq]; exact ((hu.norm.pow 2).add (hv.pow 2)).sqrt
  have hgNorm_cont : ContinuousOn gNorm unitIcc := by
    rw [hgNorm_eq]; exact ((hu.norm.pow 2).add (hvOut_cont.pow 2)).sqrt
  set A : ℝ := ∫ x in (0 : ℝ)..1, wNorm x
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hpt : ∀ x ∈ unitIcc, gNorm x ≤ wNorm x + K * A := by
    intro x hx
    have hsum_aug : mkAugmented (u x) (vOut x) =
        mkAugmented (u x) (v x) + mkAugmented (0 : E) (s * I x) := by
      rw [mkAugmented_add, add_zero]
    have hnorm_rhs : ‖mkAugmented (0 : E) (s * I x)‖ = |s * I x| := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_mkAugmented_sq, norm_zero,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    have hs_le : |s * I x| ≤ |I x| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_eq (one_mul _)
    have hI_le : |I x| ≤ K * A := by
      have hintegrand_cont :
          ContinuousOn (fun ξ ↦ ⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ) (Icc 0 x) := by
        have hk_x : ContinuousOn (fun ξ ↦ k x ξ) (Icc 0 x) :=
          hk.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
        have hkT_x : ContinuousOn (fun ξ ↦ kTilde x ξ) (Icc 0 x) :=
          hkTilde.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
        exact (hk_x.inner (hu.mono (Icc_subset_Icc_right hx.2))).add
          (hkT_x.mul (hv.mono (Icc_subset_Icc_right hx.2)))
      have hnorm_int : ‖I x‖ ≤ ∫ ξ in (0 : ℝ)..x, ‖⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
      have hmono_x : (∫ ξ in (0 : ℝ)..x, ‖⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ‖) ≤
          ∫ ξ in (0 : ℝ)..x, K * wNorm ξ := by
        refine intervalIntegral.integral_mono_on hx.1
          (hintegrand_cont.norm.intervalIntegrable_of_Icc hx.1)
          ((continuousOn_const.mul
            (hwNorm_cont.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1)
          fun ξ hξ ↦ ?_
        have haug : ⟪k x ξ, u ξ⟫_ℝ + kTilde x ξ * v ξ =
            ⟪mkAugmented (k x ξ) (kTilde x ξ), mkAugmented (u ξ) (v ξ)⟫_ℝ :=
          (inner_mkAugmented (k x ξ) (u ξ) (kTilde x ξ) (v ξ)).symm
        rw [haug, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩) (norm_nonneg _))
      have hmono_1 : (∫ ξ in (0 : ℝ)..x, K * wNorm ξ) ≤ ∫ ξ in (0 : ℝ)..1, K * wNorm ξ := by
        have hdiff_nn : 0 ≤ ∫ ξ in x..1, K * wNorm ξ :=
          intervalIntegral.integral_nonneg hx.2 fun ξ _ ↦ mul_nonneg hK (norm_nonneg _)
        have h0x : IntervalIntegrable (fun ξ ↦ K * wNorm ξ) volume 0 x :=
          (continuousOn_const.mul
            (hwNorm_cont.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
        have hx1 : IntervalIntegrable (fun ξ ↦ K * wNorm ξ) volume x 1 :=
          (continuousOn_const.mul
            (hwNorm_cont.mono (Icc_subset_Icc_left hx.1))).intervalIntegrable_of_Icc hx.2
        have hadd := intervalIntegral.integral_add_adjacent_intervals h0x hx1
        linarith
      rw [intervalIntegral.integral_const_mul] at hmono_x
      rw [intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := 1)] at hmono_1
      rw [Real.norm_eq_abs] at hnorm_int
      have hmono_1' : K * (∫ ξ in (0 : ℝ)..x, wNorm ξ) ≤ K * A := by
        simpa [intervalIntegral.integral_const_mul] using hmono_1
      exact hnorm_int.trans (hmono_x.trans hmono_1')
    calc gNorm x = ‖mkAugmented (u x) (v x) + mkAugmented (0 : E) (s * I x)‖ := by
          dsimp [gNorm]; rw [hsum_aug]
      _ ≤ wNorm x + ‖mkAugmented (0 : E) (s * I x)‖ := norm_add_le _ _
      _ = wNorm x + |s * I x| := by rw [hnorm_rhs]
      _ ≤ wNorm x + K * A := add_le_add_right (hs_le.trans hI_le) _
  have hsq_pt : ∀ x ∈ unitIcc, gNorm x ^ 2 ≤ wNorm x ^ 2 + 2 * K * A * wNorm x + (K * A) ^ 2 := by
    intro x hx
    have hg0 : 0 ≤ gNorm x := norm_nonneg _
    have hptx := hpt x hx
    nlinarith [norm_nonneg (mkAugmented (u x) (v x)), hK, hA_nn]
  have hw2_int : IntervalIntegrable (fun x ↦ wNorm x ^ 2) volume 0 1 :=
    (hwNorm_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2_int : IntervalIntegrable (fun x ↦ gNorm x ^ 2) volume 0 1 :=
    (hgNorm_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h2KA_int : IntervalIntegrable (fun x ↦ 2 * K * A * wNorm x) volume 0 1 :=
    (hwNorm_cont.intervalIntegrable_of_Icc zero_le_one).const_mul (2 * K * A)
  have hmono_int : (∫ x in (0 : ℝ)..1, gNorm x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (wNorm x ^ 2 + 2 * K * A * wNorm x + (K * A) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hg2_int
      ((hw2_int.add h2KA_int).add intervalIntegrable_const) hsq_pt
  rw [intervalIntegral.integral_add (hw2_int.add h2KA_int) intervalIntegrable_const,
    intervalIntegral.integral_add hw2_int h2KA_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono_int
  have hA_eq : ∫ x in (0 : ℝ)..1, wNorm x = A := rfl
  rw [hA_eq] at hmono_int
  have hjens : A ^ 2 ≤ ∫ x in (0 : ℝ)..1, wNorm x ^ 2 :=
    sq_integral_unitIcc_le_integral_sq hwNorm_cont
  have hK_coef : 0 ≤ 2 * K + K ^ 2 := by positivity
  have hcombine : (∫ x in (0 : ℝ)..1, gNorm x ^ 2) ≤
      (1 + K) ^ 2 * ∫ x in (0 : ℝ)..1, wNorm x ^ 2 := by
    have hrhs : (∫ x in (0 : ℝ)..1, wNorm x ^ 2) + 2 * K * A * A + (K * A) ^ 2 =
        (∫ x in (0 : ℝ)..1, wNorm x ^ 2) + (2 * K + K ^ 2) * A ^ 2 := by ring
    have hmul : (2 * K + K ^ 2) * A ^ 2 ≤ (2 * K + K ^ 2) * ∫ x in (0 : ℝ)..1, wNorm x ^ 2 :=
      mul_le_mul_of_nonneg_left hjens hK_coef
    linarith
  have hsqrt := Real.sqrt_le_sqrt hcombine
  have hg_sq : jointSpatialNorm u vOut ^ 2 = ∫ x in (0 : ℝ)..1, gNorm x ^ 2 := by
    rw [jointSpatialNorm_sq]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [gNorm]; rw [norm_mkAugmented_sq]
  have hw_sq : jointSpatialNorm u v ^ 2 = ∫ x in (0 : ℝ)..1, wNorm x ^ 2 := by
    rw [jointSpatialNorm_sq]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [wNorm]; rw [norm_mkAugmented_sq]
  have hw_int_nn : 0 ≤ ∫ x in (0 : ℝ)..1, wNorm x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [← hg_sq, ← hw_sq, Real.sqrt_sq (jointSpatialNorm_nonneg _ _),
    Real.sqrt_mul (sq_nonneg (1 + K)), Real.sqrt_sq (by linarith),
    Real.sqrt_sq (jointSpatialNorm_nonneg _ _)] at hsqrt
  exact hsqrt

/-- Spatial $L^2_{x,y}$ boundedness of the backstepping transformation (`arXiv:2307.13195v1`,
Section 4, eq. (56)): $\|\gamma[t]\|_{x,y} \le (1 + K) \|w[t]\|_{x,y}$. -/
theorem jointSpatialNorm_backsteppingBeta_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (hk : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain)
    (hkTilde : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain)
    (hbound : ∀ p ∈ triDomain, ‖mkAugmented (k p.1 p.2) (kTilde p.1 p.2)‖ ≤ K)
    {t : ℝ} (hu : ContinuousOn (u t) unitIcc) (hv : ContinuousOn (v t) unitIcc) :
    jointSpatialNorm (u t) (backsteppingBeta k kTilde u v t) ≤
      (1 + K) * jointSpatialNorm (u t) (v t) := by
  have h := jointSpatialNorm_volterra_bound (s := -1) (by norm_num) hK hk hkTilde hu hv hbound
  have hfn : (fun x ↦ v t x + (-1 : ℝ) * ∫ ξ in (0 : ℝ)..x,
      (⟪k x ξ, u t ξ⟫_ℝ + kTilde x ξ * v t ξ)) = backsteppingBeta k kTilde u v t := by
    ext x; rw [backsteppingBeta_apply]; ring
  rwa [hfn] at h

/-- Spatial $L^2_{x,y}$ boundedness of the inverse backstepping transformation
(`arXiv:2307.13195v1`, Section 4, eq. (57)): $\|w[t]\|_{x,y} \le (1 + L) \|\gamma[t]\|_{x,y}$. -/
theorem jointSpatialNorm_inverse_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k l : ℝ → ℝ → E} {kTilde lTilde : ℝ → ℝ → ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hl : ContinuousOn (fun p : ℝ × ℝ ↦ l p.1 p.2) triDomain)
    (hlTilde : ContinuousOn (fun p : ℝ × ℝ ↦ lTilde p.1 p.2) triDomain)
    (hbound : ∀ p ∈ triDomain, ‖mkAugmented (l p.1 p.2) (lTilde p.1 p.2)‖ ≤ L)
    {t : ℝ} (hu : ContinuousOn (u t) unitIcc) (hv : ContinuousOn (v t) unitIcc)
    (hinv : ∀ x ∈ unitIcc,
      v t x = backsteppingBeta k kTilde u v t x +
        ∫ ξ in (0 : ℝ)..x, (⟪l x ξ, u t ξ⟫_ℝ + lTilde x ξ * backsteppingBeta k kTilde u v t ξ))
    (hk : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain)
    (hkTilde : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain) :
    jointSpatialNorm (u t) (v t) ≤
      (1 + L) * jointSpatialNorm (u t) (backsteppingBeta k kTilde u v t) := by
  obtain ⟨kExtU, hkExtU, hkExt_eq⟩ := exists_extension_triDomainMain hk
  obtain ⟨kTExtU, hkTExtU, hkTExt_eq⟩ := exists_extension_triDomainMain hkTilde
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_extension_unitIccMain hu
  obtain ⟨vExt, hvExt, hvExt_eq⟩ := exists_extension_unitIccMain hv
  let I : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u t ξ⟫_ℝ + kTilde x ξ * v t ξ)
  let IExt : ℝ → ℝ :=
    fun x ↦ ∫ ξ in (0 : ℝ)..x, (⟪kExtU (x, ξ), uExt ξ⟫_ℝ + kTExtU (x, ξ) * vExt ξ)
  have hIExt_cont : Continuous IExt := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_id
    exact ((hkExtU.comp (continuous_fst.prodMk continuous_snd)).inner
      (huExt.comp continuous_snd)).add
      ((hkTExtU.comp (continuous_fst.prodMk continuous_snd)).mul (hvExt.comp continuous_snd))
  have hI_cont : ContinuousOn I unitIcc := hIExt_cont.continuousOn.congr fun x hx ↦ by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hx.1] at hξ
    have hp : (x, ξ) ∈ triDomain := ⟨hξ.1, hξ.2, hx.2⟩
    have hξ1 : ξ ∈ unitIcc := ⟨hξ.1, hξ.2.trans hx.2⟩
    rw [hkExt_eq (x, ξ) hp, hkTExt_eq (x, ξ) hp, huExt_eq ξ hξ1, hvExt_eq ξ hξ1]
  have hβ_cont : ContinuousOn (backsteppingBeta k kTilde u v t) unitIcc := by
    have hβ_eq : backsteppingBeta k kTilde u v t = fun x ↦ v t x - I x := by
      ext x; rw [backsteppingBeta_apply]
    rw [hβ_eq]; exact hv.sub hI_cont
  have hbd := jointSpatialNorm_volterra_bound (s := 1) (by norm_num) hL hl hlTilde hu hβ_cont
    hbound
  have hcongr : jointSpatialNorm (u t) (v t) =
      jointSpatialNorm (u t)
        (fun x ↦ backsteppingBeta k kTilde u v t x +
          1 * ∫ ξ in (0 : ℝ)..x,
            (⟪l x ξ, u t ξ⟫_ℝ + lTilde x ξ * backsteppingBeta k kTilde u v t ξ)) := by
    rw [jointSpatialNorm_def, jointSpatialNorm_def]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [one_mul, hinv x hx]
  rwa [hcongr]

end SpatialEquivalence

/-! ### 2. Main Exponential Stabilization Theorem (Theorem 1 `\label{main_theorem}`) -/

/-- **Theorem 1** of `arXiv:2307.13195v1`: for any real Hilbert space
$E$, continuous uniformly coercive positive operator $\boldsymbol{L}(x)$ with bounded
self-adjoint inverse $\boldsymbol{L}_{\mathrm{inv}}(x)$, continuous bounded coupling
$\boldsymbol{\Theta}(x)$ with adjoint $\boldsymbol{\Theta}^t(x)$, positive $C^1$ transport speed
$\mu(x)$, continuous profile $W(x)$, and $C^1$ backstepping kernels $(k, \tilde{k})$ solving
`IsKernelPDESolution` (eqs. (25)–(28)), every $C^1$ closed-loop solution $(u, v)$ under the
backstepping control law `backsteppingFeedback` is exponentially stable in `jointSpatialNorm`. -/
theorem ensembleBackstepping_expStable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L_op L_deriv Theta Theta_t L_inv : ℝ → E →L[ℝ] E} {W Xi : ℝ → E}
    {mu mu_deriv : ℝ → ℝ} {q : E}
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (h_kern : IsKernelPDESolution L_op L_deriv Theta_t W Xi mu mu_deriv q k kTilde)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    (hL_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_op x b⟫_ℝ = ⟪L_op x a, b⟫_ℝ)
    (hL_deriv : ∀ x ∈ unitIcc, HasDerivAt L_op (L_deriv x) x)
    (hL_inv_cont : ContinuousOn L_inv unitIcc)
    (hL_inv_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_inv x b⟫_ℝ = ⟪L_inv x a, b⟫_ℝ)
    (hL_inv_op : ∀ x ∈ unitIcc, ∀ a : E, L_inv x (L_op x a) = a)
    {c_Linv : ℝ} (hc_Linv : 0 < c_Linv)
    (hL_inv_coercive : ∀ x ∈ unitIcc, ∀ a : E, c_Linv * ‖a‖ ^ 2 ≤ ⟪a, L_inv x a⟫_ℝ)
    (hTheta_cont : ContinuousOn Theta unitIcc)
    (hTheta_adj : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, Theta x b⟫_ℝ = ⟪Theta_t x a, b⟫_ℝ)
    (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hmu_deriv : ∀ x ∈ unitIcc, HasDerivAt mu (mu_deriv x) x)
    (hW_cont : ContinuousOn W unitIcc) :
    ∃ C > 0, ∃ τ > 0,
      ∀ {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)},
        IsOpen V → Ici (0 : ℝ) ×ˢ unitIcc ⊆ V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V →
        IsOriginalEnsembleSystem L_op Theta W Xi mu q
          (backsteppingFeedback k kTilde u v) u v →
        ∀ t ≥ 0,
          jointSpatialNorm (u t) (v t) ≤
            C * jointSpatialNorm (u 0) (v 0) * Real.exp (-τ * t) := by
  have hk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain :=
    hk_c1.continuousOn.mono hU_sub
  have hkT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain :=
    hkTilde_c1.continuousOn.mono hU_sub
  obtain ⟨kappa, C_op, hkap_cont, hC_cont, hkap_eq, hC_eq,
      ⟨M_kappa, _, hM_kappa⟩, ⟨M_C, _, hM_C⟩⟩ :=
    exists_cascadeKernel_and_cascadeOp hk_cont hkT_cont hW_cont
  obtain ⟨M_W, hM_W⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hW_cont
  obtain ⟨M_Theta, hM_Theta⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hTheta_cont
  obtain ⟨B_Linv, hB_Linv⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hL_inv_cont
  set M_Linv : ℝ := max B_Linv 1
  have hM_Linv : 0 < M_Linv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ :=
    isCompact_unitIcc.exists_isMinOn nonempty_unitIcc hmu_cont
  obtain ⟨xmax, _, hxmax⟩ :=
    isCompact_unitIcc.exists_isMaxOn nonempty_unitIcc hmu_cont
  have hm_mu : 0 < mu xmin := hmu_pos xmin hxmin_mem
  have hmu_bounds : ∀ x ∈ unitIcc, mu xmin ≤ mu x ∧ mu x ≤ mu xmax := fun x hx ↦
    ⟨hxmin hx, hxmax hx⟩
  obtain ⟨C0, hC0, τ, hτ, htarget_exp⟩ :=
    targetSystem_expStable (q := q) hM_W hM_kappa hM_Theta hM_C hL_inv_cont hL_inv_sa hL_inv_op
      (fun x hx ↦ (hB_Linv x hx).trans (le_max_left _ _)) hM_Linv hc_Linv hL_inv_coercive
      hmu_cont hm_mu hmu_bounds
  obtain ⟨l, lTilde, hl_cont, hlT_cont, hinv_id, _⟩ :=
    exists_unique_inverseBacksteppingKernel hk_cont hkT_cont
  have hkstar_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖mkAugmented (k p.1 p.2) (kTilde p.1 p.2)‖)
      triDomain := by
    have heq : (fun p : ℝ × ℝ ↦ ‖mkAugmented (k p.1 p.2) (kTilde p.1 p.2)‖) =
        fun p ↦ Real.sqrt (‖k p.1 p.2‖ ^ 2 + (kTilde p.1 p.2) ^ 2) := by
      ext p; rw [← Real.sqrt_sq (norm_nonneg _), norm_mkAugmented_sq]
    rw [heq]; exact ((hk_cont.norm.pow 2).add (hkT_cont.pow 2)).sqrt
  have hlstar_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖mkAugmented (l p.1 p.2) (lTilde p.1 p.2)‖)
      triDomain := by
    have heq : (fun p : ℝ × ℝ ↦ ‖mkAugmented (l p.1 p.2) (lTilde p.1 p.2)‖) =
        fun p ↦ Real.sqrt (‖l p.1 p.2‖ ^ 2 + (lTilde p.1 p.2) ^ 2) := by
      ext p; rw [← Real.sqrt_sq (norm_nonneg _), norm_mkAugmented_sq]
    rw [heq]; exact ((hl_cont.norm.pow 2).add (hlT_cont.pow 2)).sqrt
  obtain ⟨BK, hBK⟩ := isCompact_triDomain.exists_bound_of_continuousOn hkstar_cont
  obtain ⟨BL, hBL⟩ := isCompact_triDomain.exists_bound_of_continuousOn hlstar_cont
  set K : ℝ := max BK 0
  set L : ℝ := max BL 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hK_bd : ∀ p ∈ triDomain, ‖mkAugmented (k p.1 p.2) (kTilde p.1 p.2)‖ ≤ K := fun p hp ↦
    (le_abs_self _).trans ((hBK p hp).trans (le_max_left _ _))
  have hL_bd : ∀ p ∈ triDomain, ‖mkAugmented (l p.1 p.2) (lTilde p.1 p.2)‖ ≤ L := fun p hp ↦
    (le_abs_self _).trans ((hBL p hp).trans (le_max_left _ _))
  refine ⟨(1 + L) * C0 * (1 + K), by positivity, τ, hτ,
    fun {u v V} hV hV_sub hu_c1 hv_c1 h_orig t ht ↦ ?_⟩
  have htarget := backstepping_transforms_to_target hV hV_sub hU hU_sub h_orig hu_c1 hv_c1
    h_kern hk_c1 hkTilde_c1 hL_sa hL_deriv hTheta_adj hmu_deriv hkap_cont hkap_eq hC_eq
  obtain ⟨V_dom, hV_dom_open, hV_dom_sub, hV_dom_V, hbeta_cd⟩ :=
    exists_open_contDiffOn_backsteppingBeta hV hV_sub hU hU_sub hu_c1 hv_c1 hk_c1 hkTilde_c1
  have hu_cd_dom : ContDiffOn ℝ 1 (Function.uncurry u) V_dom := hu_c1.mono hV_dom_V
  have hu_t : ContinuousOn (u t) unitIcc :=
    hu_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hV_sub ⟨ht, hx⟩
  have hv_t : ContinuousOn (v t) unitIcc :=
    hv_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hV_sub ⟨ht, hx⟩
  have hu_0 : ContinuousOn (u 0) unitIcc :=
    hu_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hV_sub ⟨le_rfl, hx⟩
  have hv_0 : ContinuousOn (v 0) unitIcc :=
    hv_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hV_sub ⟨le_rfl, hx⟩
  have h_inv_t := jointSpatialNorm_inverse_le (k := k) (kTilde := kTilde) hL_nn hl_cont hlT_cont
    hL_bd hu_t hv_t
    (fun x hx ↦ by
      simpa only [backsteppingBeta_apply] using hinv_id (u t) (v t) hu_t hv_t x hx)
    hk_cont hkT_cont
  have h_dir_0 := jointSpatialNorm_backsteppingBeta_le hK_nn hk_cont hkT_cont hK_bd hu_0 hv_0
  have h_exp := htarget_exp hV_dom_open hV_dom_sub hu_cd_dom hbeta_cd htarget t ht
  calc jointSpatialNorm (u t) (v t)
      ≤ (1 + L) * jointSpatialNorm (u t) (backsteppingBeta k kTilde u v t) := h_inv_t
    _ ≤ (1 + L) * (C0 * jointSpatialNorm (u 0) (backsteppingBeta k kTilde u v 0) *
          Real.exp (-τ * t)) :=
        mul_le_mul_of_nonneg_left h_exp (by linarith)
    _ ≤ (1 + L) * (C0 * ((1 + K) * jointSpatialNorm (u 0) (v 0)) * Real.exp (-τ * t)) := by
        gcongr
    _ = ((1 + L) * C0 * (1 + K)) * jointSpatialNorm (u 0) (v 0) * Real.exp (-τ * t) := by ring

/-! ### 3. Lifting Scalar 3D Kernels to $E = L^2([0, 1]; \mathbb{R})$ -/

section ScalarToL2

private lemma embedContinuousUnitIcc_add {f g : ℝ → ℝ}
    (hf : ContinuousOn f unitIcc) (hg : ContinuousOn g unitIcc) :
    embedContinuousUnitIcc f hf + embedContinuousUnitIcc g hg =
      embedContinuousUnitIcc (fun y ↦ f y + g y) (hf.add hg) := by
  ext1
  filter_upwards [Lp.coeFn_add (embedContinuousUnitIcc f hf) (embedContinuousUnitIcc g hg),
    coeFn_embedContinuousUnitIcc f hf, coeFn_embedContinuousUnitIcc g hg,
    coeFn_embedContinuousUnitIcc (fun y ↦ f y + g y) (hf.add hg)] with y ha h1 h2 h3
  rw [ha, Pi.add_apply, h1, h2, h3]

private lemma embedContinuousUnitIcc_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f unitIcc) (hg : ContinuousOn g unitIcc) :
    embedContinuousUnitIcc f hf - embedContinuousUnitIcc g hg =
      embedContinuousUnitIcc (fun y ↦ f y - g y) (hf.sub hg) := by
  ext1
  filter_upwards [Lp.coeFn_sub (embedContinuousUnitIcc f hf) (embedContinuousUnitIcc g hg),
    coeFn_embedContinuousUnitIcc f hf, coeFn_embedContinuousUnitIcc g hg,
    coeFn_embedContinuousUnitIcc (fun y ↦ f y - g y) (hf.sub hg)] with y hs h1 h2 h3
  rw [hs, Pi.sub_apply, h1, h2, h3]

private lemma embedContinuousUnitIcc_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) :
    c • embedContinuousUnitIcc f hf =
      embedContinuousUnitIcc (fun y ↦ c * f y) (continuousOn_const.mul hf) := by
  ext1
  filter_upwards [Lp.coeFn_smul c (embedContinuousUnitIcc f hf),
    coeFn_embedContinuousUnitIcc f hf,
    coeFn_embedContinuousUnitIcc (fun y ↦ c * f y) (continuousOn_const.mul hf)] with y hs h1 h2
  rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2]

/-- Totalized lift of a 3D scalar kernel $k(x, \xi, y)$ to $E = L^2([0, 1]; \mathbb{R})$ slices. -/
noncomputable def liftScalarKernel (k : ℝ → ℝ → ℝ → ℝ) (x ξ : ℝ) : EnsembleL2 := by
  classical
  exact if h : ContinuousOn (k x ξ) unitIcc then embedContinuousUnitIcc (k x ξ) h else 0

theorem liftScalarKernel_eq_embed {k : ℝ → ℝ → ℝ → ℝ} {x ξ : ℝ}
    (h : ContinuousOn (k x ξ) unitIcc) :
    liftScalarKernel k x ξ = embedContinuousUnitIcc (k x ξ) h := by
  classical
  rw [liftScalarKernel, dite_eq_left h]

theorem coeFn_liftScalarKernel {k : ℝ → ℝ → ℝ → ℝ} {x ξ : ℝ}
    (h : ContinuousOn (k x ξ) unitIcc) :
    (liftScalarKernel k x ξ : ℝ → ℝ) =ᵐ[unitIccMeasure] k x ξ := by
  rw [liftScalarKernel_eq_embed h]
  exact coeFn_embedContinuousUnitIcc (k x ξ) h

private lemma exists_liftScalarKernel_open_contDiffOn
    {k : ℝ → ℝ → ℝ → ℝ} {U3 : Set ((ℝ × ℝ) × ℝ)} (hU3 : IsOpen U3)
    (hU3_sub : triDomain ×ˢ unitIcc ⊆ U3)
    (hk_c1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) U3) :
    ∃ U2 : Set (ℝ × ℝ), IsOpen U2 ∧ triDomain ⊆ U2 ∧
      ContDiffOn ℝ 1 (Function.uncurry (liftScalarKernel k)) U2 ∧
      ∀ p ∈ U2, ContinuousOn (k p.1 p.2) unitIcc ∧
        ∃ (hx_cont : ContinuousOn (fun y ↦
          fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) (p, y) ((1, 0), 0)) unitIcc)
          (hxi_cont : ContinuousOn (fun y ↦
          fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) (p, y) ((0, 1), 0)) unitIcc),
        HasDerivAt (fun s ↦ liftScalarKernel k s p.2)
          (embedContinuousUnitIcc _ hx_cont) p.1 ∧
        HasDerivAt (fun s ↦ liftScalarKernel k p.1 s)
          (embedContinuousUnitIcc _ hxi_cont) p.2 := by
  classical
  obtain ⟨U2, U1, hU2, _, hsub2, hsub1, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_triDomain isCompact_unitIcc hU3 hU3_sub
  let kf : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ k q.1.1 q.1.2 q.2
  let D1k : ℝ × ℝ → ℝ → ℝ := fun p y ↦ fderiv ℝ kf (p, y) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))
  let D2k : ℝ × ℝ → ℝ → ℝ := fun p y ↦ fderiv ℝ kf (p, y) (((0 : ℝ), (1 : ℝ)), (0 : ℝ))
  have hkf_fd : ContinuousOn (fderiv ℝ kf) U3 :=
    (hk_c1.continuousOn_fderivWithin hU3.uniqueDiffOn le_rfl).congr
      fun q hq ↦ (fderivWithin_of_isOpen hU3 hq).symm
  have hD1_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ D1k q.1 q.2) (U2 ×ˢ U1) :=
    ((hkf_fd.mono hprod_sub).clm_apply continuousOn_const)
  have hD2_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ D2k q.1 q.2) (U2 ×ˢ U1) :=
    ((hkf_fd.mono hprod_sub).clm_apply continuousOn_const)
  have hk_slice_cont : ∀ p ∈ U2, ContinuousOn (k p.1 p.2) unitIcc := fun p hp ↦
    hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ hprod_sub ⟨hp, hsub1 hy⟩
  have hD1_slice_cont : ∀ p ∈ U2, ContinuousOn (D1k p) unitIcc := fun p hp ↦
    hD1_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hp, hsub1 hy⟩
  have hD2_slice_cont : ∀ p ∈ U2, ContinuousOn (D2k p) unitIcc := fun p hp ↦
    hD2_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hp, hsub1 hy⟩
  let Lk : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] EnsembleL2 := fun p ↦
    if hp : p ∈ U2 then
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (embedContinuousUnitIcc (D1k p) (hD1_slice_cont p hp))) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (embedContinuousUnitIcc (D2k p) (hD2_slice_cont p hp)))
    else 0
  have hLk_cont : ContinuousOn Lk U2 := by
    rw [Metric.continuousOn_iff]
    intro p₀ hp₀ ε hε
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hU2 p₀ hp₀
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall p₀ (r₀ / 2)
    have hB₀_sub : B₀ ⊆ U2 := fun p hp ↦ hball₀ (lt_of_le_of_lt hp (half_lt_self hr₀))
    have hunif1 :=
      ((isCompact_closedBall p₀ (r₀ / 2)).prod isCompact_unitIcc).uniformContinuousOn_of_continuous
        (hD1_cont.mono fun q hq ↦ ⟨hB₀_sub hq.1, hsub1 hq.2⟩)
    have hunif2 :=
      ((isCompact_closedBall p₀ (r₀ / 2)).prod isCompact_unitIcc).uniformContinuousOn_of_continuous
        (hD2_cont.mono fun q hq ↦ ⟨hB₀_sub hq.1, hsub1 hq.2⟩)
    obtain ⟨δ1, hδ1, hδ1_u⟩ := Metric.uniformContinuousOn_iff.1 hunif1 (ε / 4) (by positivity)
    obtain ⟨δ2, hδ2, hδ2_u⟩ := Metric.uniformContinuousOn_iff.1 hunif2 (ε / 4) (by positivity)
    refine ⟨min (r₀ / 2) (min δ1 δ2), lt_min (half_pos hr₀) (lt_min hδ1 hδ2), fun p hp hdist ↦ ?_⟩
    have hp_B : p ∈ B₀ := (hdist.trans_le (min_le_left _ _)).le
    have hp₀_B : p₀ ∈ B₀ := Metric.mem_closedBall_self (half_pos hr₀).le
    have hp_d1 : dist p p₀ < δ1 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hp_d2 : dist p p₀ < δ2 := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [dist_eq_norm]
    dsimp [Lk]
    rw [dite_eq_left hp, dite_eq_left hp₀]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_).trans_lt
      (by linarith : ε / 4 + ε / 4 < ε)
    have hsub :
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (embedContinuousUnitIcc (D1k p) (hD1_slice_cont p hp)) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (embedContinuousUnitIcc (D2k p) (hD2_slice_cont p hp))) -
         ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (embedContinuousUnitIcc (D1k p₀) (hD1_slice_cont p₀ hp₀)) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (embedContinuousUnitIcc (D2k p₀) (hD2_slice_cont p₀ hp₀)))) h =
        h.1 • embedContinuousUnitIcc (fun y ↦ D1k p y - D1k p₀ y)
          ((hD1_slice_cont p hp).sub (hD1_slice_cont p₀ hp₀)) +
        h.2 • embedContinuousUnitIcc (fun y ↦ D2k p y - D2k p₀ y)
          ((hD2_slice_cont p hp).sub (hD2_slice_cont p₀ hp₀)) := by
      simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      have h1 : h.1 • embedContinuousUnitIcc (D1k p) (hD1_slice_cont p hp) -
          h.1 • embedContinuousUnitIcc (D1k p₀) (hD1_slice_cont p₀ hp₀) =
          h.1 • embedContinuousUnitIcc (fun y ↦ D1k p y - D1k p₀ y)
            ((hD1_slice_cont p hp).sub (hD1_slice_cont p₀ hp₀)) := by
        rw [← smul_sub, embedContinuousUnitIcc_sub]
      have h2 : h.2 • embedContinuousUnitIcc (D2k p) (hD2_slice_cont p hp) -
          h.2 • embedContinuousUnitIcc (D2k p₀) (hD2_slice_cont p₀ hp₀) =
          h.2 • embedContinuousUnitIcc (fun y ↦ D2k p y - D2k p₀ y)
            ((hD2_slice_cont p hp).sub (hD2_slice_cont p₀ hp₀)) := by
        rw [← smul_sub, embedContinuousUnitIcc_sub]
      rw [← h1, ← h2]
      abel
    rw [hsub]
    have h1_bd : ‖embedContinuousUnitIcc (fun y ↦ D1k p y - D1k p₀ y)
        ((hD1_slice_cont p hp).sub (hD1_slice_cont p₀ hp₀))‖ ≤ ε / 4 := by
      refine norm_embedContinuousUnitIcc_le _ _ (by positivity) fun y hy ↦ ?_
      have hqd : dist (p, y) (p₀, y) < δ1 := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp_d1
      exact (Real.dist_eq _ _ ▸ hδ1_u (p, y) ⟨hp_B, hy⟩ (p₀, y) ⟨hp₀_B, hy⟩ hqd).le
    have h2_bd : ‖embedContinuousUnitIcc (fun y ↦ D2k p y - D2k p₀ y)
        ((hD2_slice_cont p hp).sub (hD2_slice_cont p₀ hp₀))‖ ≤ ε / 4 := by
      refine norm_embedContinuousUnitIcc_le _ _ (by positivity) fun y hy ↦ ?_
      have hqd : dist (p, y) (p₀, y) < δ2 := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp_d2
      exact (Real.dist_eq _ _ ▸ hδ2_u (p, y) ⟨hp_B, hy⟩ (p₀, y) ⟨hp₀_B, hy⟩ hqd).le
    calc ‖h.1 • _ + h.2 • _‖
        ≤ ‖h.1 • _‖ + ‖h.2 • _‖ := norm_add_le _ _
      _ = |h.1| * ‖_‖ + |h.2| * ‖_‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖h‖ * (ε / 4) + ‖h‖ * (ε / 4) := add_le_add
          (mul_le_mul (norm_fst_le h) h1_bd (norm_nonneg _) (norm_nonneg h))
          (mul_le_mul (norm_snd_le h) h2_bd (norm_nonneg _) (norm_nonneg h))
      _ = (ε / 4 + ε / 4) * ‖h‖ := by ring
  have hLk_deriv : ∀ p₀ ∈ U2, HasFDerivAt (Function.uncurry (liftScalarKernel k)) (Lk p₀) p₀ := by
    intro p₀ hp₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hU2 p₀ hp₀
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall p₀ (r₀ / 2)
    have hB₀_sub : B₀ ⊆ U2 := fun p hp ↦ hball₀ (lt_of_le_of_lt hp (half_lt_self hr₀))
    have hunif1 :=
      ((isCompact_closedBall p₀ (r₀ / 2)).prod isCompact_unitIcc).uniformContinuousOn_of_continuous
        (hD1_cont.mono fun q hq ↦ ⟨hB₀_sub hq.1, hsub1 hq.2⟩)
    have hunif2 :=
      ((isCompact_closedBall p₀ (r₀ / 2)).prod isCompact_unitIcc).uniformContinuousOn_of_continuous
        (hD2_cont.mono fun q hq ↦ ⟨hB₀_sub hq.1, hsub1 hq.2⟩)
    obtain ⟨δ1, hδ1, hδ1_u⟩ := Metric.uniformContinuousOn_iff.1 hunif1 (c / 2) (half_pos hc)
    obtain ⟨δ2, hδ2, hδ2_u⟩ := Metric.uniformContinuousOn_iff.1 hunif2 (c / 2) (half_pos hc)
    set r : ℝ := min (r₀ / 2) (min δ1 δ2)
    have hr : 0 < r := lt_min (half_pos hr₀) (lt_min hδ1 hδ2)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr] with h hh
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hh
    have hp₀h_mem : p₀ + h ∈ U2 := by
      refine hB₀_sub (Metric.mem_closedBall.2 ?_)
      rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def, max_le_iff]
      exact ⟨(hh.1.trans_le (min_le_left _ _)).le, (hh.2.trans_le (min_le_left _ _)).le⟩
    have hD1_hasDeriv : ∀ (τ η y : ℝ), (τ, η) ∈ U2 → y ∈ unitIcc →
        HasDerivAt (fun s ↦ k s η y) (D1k (τ, η) y) τ := fun τ η y hmem hy ↦ by
      have hfd := ((hk_c1.differentiableOn one_ne_zero).differentiableAt
        (hU3.mem_nhds
          (hprod_sub (show ((τ, η), y) ∈ U2 ×ˢ U1 from ⟨hmem, hsub1 hy⟩)))).hasFDerivAt
      have hline : HasDerivAt (fun s ↦ ((s, η), y)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) τ :=
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ η)).prodMk (hasDerivAt_const τ y)
      simpa [kf, D1k, Function.comp_def] using hfd.comp_hasDerivAt τ hline
    have hD2_hasDeriv : ∀ (τ η y : ℝ), (τ, η) ∈ U2 → y ∈ unitIcc →
        HasDerivAt (fun s ↦ k τ s y) (D2k (τ, η) y) η := fun τ η y hmem hy ↦ by
      have hfd := ((hk_c1.differentiableOn one_ne_zero).differentiableAt
        (hU3.mem_nhds
          (hprod_sub (show ((τ, η), y) ∈ U2 ×ˢ U1 from ⟨hmem, hsub1 hy⟩)))).hasFDerivAt
      have hline : HasDerivAt (fun s ↦ ((τ, s), y)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) η :=
        ((hasDerivAt_const η τ).prodMk (hasDerivAt_id η)).prodMk (hasDerivAt_const η y)
      simpa [kf, D2k, Function.comp_def] using hfd.comp_hasDerivAt η hline
    have hbound_y : ∀ y ∈ unitIcc,
        |k (p₀.1 + h.1) (p₀.2 + h.2) y - k p₀.1 p₀.2 y -
          (h.1 * D1k p₀ y + h.2 * D2k p₀ y)| ≤ c * ‖h‖ := by
      intro y hy
      let g₁ : ℝ → ℝ := fun τ ↦ k τ (p₀.2 + h.2) y - τ * D1k p₀ y
      have hg₁_mem : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1), (τ, p₀.2 + h.2) ∈ B₀ := fun τ hτ ↦ by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          add_sub_cancel_left, max_le_iff]
        have hτ_le : |τ - p₀.1| ≤ |h.1| := by
          rcases mem_uIcc.1 hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.1]
          · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.1]
        exact ⟨hτ_le.trans (hh.1.trans_le (min_le_left _ _)).le,
          (hh.2.trans_le (min_le_left _ _)).le⟩
      have hg₁_d : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1),
          HasDerivWithinAt g₁ (D1k (τ, p₀.2 + h.2) y - D1k p₀ y) (uIcc p₀.1 (p₀.1 + h.1)) τ :=
        fun τ hτ ↦ ((hD1_hasDeriv τ (p₀.2 + h.2) y (hB₀_sub (hg₁_mem τ hτ)) hy).sub
          (by simpa using (hasDerivAt_id τ).mul_const (D1k p₀ y))).hasDerivWithinAt
      have hg₁_b : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1), ‖D1k (τ, p₀.2 + h.2) y - D1k p₀ y‖ ≤ c / 2 :=
        fun τ hτ ↦ by
          have hdist : dist ((τ, p₀.2 + h.2), y) (p₀, y) < δ1 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, Real.dist_eq,
              Real.dist_eq, add_sub_cancel_left, max_lt_iff]
            have hτ_le : |τ - p₀.1| ≤ |h.1| := by
              rcases mem_uIcc.1 hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
              · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.1]
              · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.1]
            exact ⟨lt_of_le_of_lt hτ_le
                (hh.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
              hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
          exact (Real.dist_eq _ _ ▸ hδ1_u ((τ, p₀.2 + h.2), y) ⟨hg₁_mem τ hτ, hy⟩
            (p₀, y) ⟨Metric.mem_closedBall_self (half_pos hr₀).le, hy⟩ hdist).le
      have hmvt₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₁_d hg₁_b
        (convex_uIcc p₀.1 (p₀.1 + h.1)) left_mem_uIcc right_mem_uIcc
      let g₂ : ℝ → ℝ := fun η ↦ k p₀.1 η y - η * D2k p₀ y
      have hg₂_mem : ∀ η ∈ uIcc p₀.2 (p₀.2 + h.2), (p₀.1, η) ∈ B₀ := fun η hη ↦ by
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff]
        have hη_le : |η - p₀.2| ≤ |h.2| := by
          rcases mem_uIcc.1 hη with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.2]
          · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.2]
        exact ⟨(half_pos hr₀).le, hη_le.trans (hh.2.trans_le (min_le_left _ _)).le⟩
      have hg₂_d : ∀ η ∈ uIcc p₀.2 (p₀.2 + h.2),
          HasDerivWithinAt g₂ (D2k (p₀.1, η) y - D2k p₀ y) (uIcc p₀.2 (p₀.2 + h.2)) η :=
        fun η hη ↦ ((hD2_hasDeriv p₀.1 η y (hB₀_sub (hg₂_mem η hη)) hy).sub
          (by simpa using (hasDerivAt_id η).mul_const (D2k p₀ y))).hasDerivWithinAt
      have hg₂_b : ∀ η ∈ uIcc p₀.2 (p₀.2 + h.2), ‖D2k (p₀.1, η) y - D2k p₀ y‖ ≤ c / 2 :=
        fun η hη ↦ by
          have hdist : dist ((p₀.1, η), y) (p₀, y) < δ2 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, dist_self,
              Real.dist_eq, max_lt_iff]
            have hη_le : |η - p₀.2| ≤ |h.2| := by
              rcases mem_uIcc.1 hη with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
              · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.2]
              · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.2]
            exact ⟨hδ2, lt_of_le_of_lt hη_le
              (hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
          exact (Real.dist_eq _ _ ▸ hδ2_u ((p₀.1, η), y) ⟨hg₂_mem η hη, hy⟩
            (p₀, y) ⟨Metric.mem_closedBall_self (half_pos hr₀).le, hy⟩ hdist).le
      have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₂_d hg₂_b
        (convex_uIcc p₀.2 (p₀.2 + h.2)) left_mem_uIcc right_mem_uIcc
      rw [add_sub_cancel_left] at hmvt₁ hmvt₂
      have hid : k (p₀.1 + h.1) (p₀.2 + h.2) y - k p₀.1 p₀.2 y -
            (h.1 * D1k p₀ y + h.2 * D2k p₀ y) =
          (g₁ (p₀.1 + h.1) - g₁ p₀.1) + (g₂ (p₀.2 + h.2) - g₂ p₀.2) := by
        dsimp [g₁, g₂]; ring
      rw [hid]
      calc |(g₁ (p₀.1 + h.1) - g₁ p₀.1) + (g₂ (p₀.2 + h.2) - g₂ p₀.2)|
          ≤ ‖g₁ (p₀.1 + h.1) - g₁ p₀.1‖ + ‖g₂ (p₀.2 + h.2) - g₂ p₀.2‖ := by
            simpa [Real.norm_eq_abs] using norm_add_le (g₁ (p₀.1 + h.1) - g₁ p₀.1)
              (g₂ (p₀.2 + h.2) - g₂ p₀.2)
        _ ≤ (c / 2) * ‖h.1‖ + (c / 2) * ‖h.2‖ := add_le_add hmvt₁ hmvt₂
        _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add
            (mul_le_mul_of_nonneg_left (norm_fst_le h) (half_pos hc).le)
            (mul_le_mul_of_nonneg_left (norm_snd_le h) (half_pos hc).le)
        _ = c * ‖h‖ := by ring
    have hdiff_cont : ContinuousOn (fun y ↦ k (p₀.1 + h.1) (p₀.2 + h.2) y - k p₀.1 p₀.2 y -
        (h.1 * D1k p₀ y + h.2 * D2k p₀ y)) unitIcc :=
      ((hk_slice_cont (p₀ + h) hp₀h_mem).sub (hk_slice_cont p₀ hp₀)).sub
        ((continuousOn_const.mul (hD1_slice_cont p₀ hp₀)).add
          (continuousOn_const.mul (hD2_slice_cont p₀ hp₀)))
    have hlift_eq : Function.uncurry (liftScalarKernel k) (p₀ + h) -
          Function.uncurry (liftScalarKernel k) p₀ - Lk p₀ h =
        embedContinuousUnitIcc _ hdiff_cont := by
      have hcont1 : ContinuousOn (k (p₀.1 + h.1) (p₀.2 + h.2)) unitIcc :=
        hk_slice_cont (p₀ + h) hp₀h_mem
      change liftScalarKernel k (p₀.1 + h.1) (p₀.2 + h.2) - liftScalarKernel k p₀.1 p₀.2 -
          Lk p₀ h = embedContinuousUnitIcc _ hdiff_cont
      rw [liftScalarKernel_eq_embed hcont1,
        liftScalarKernel_eq_embed (hk_slice_cont p₀ hp₀)]
      dsimp [Lk]
      rw [dite_eq_left hp₀]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        embedContinuousUnitIcc_smul, embedContinuousUnitIcc_add, embedContinuousUnitIcc_sub]
    rw [hlift_eq]
    exact norm_embedContinuousUnitIcc_le _ _ (mul_nonneg hc.le (norm_nonneg h)) hbound_y
  have hcd : ContDiffOn ℝ 1 (Function.uncurry (liftScalarKernel k)) U2 :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU2.uniqueDiffOn).2
      ⟨fun h0 ↦ absurd h0 (by simp), Lk, contDiffOn_zero.2 hLk_cont,
        fun p hp ↦ (hLk_deriv p hp).hasFDerivWithinAt⟩
  refine ⟨U2, hU2, hsub2, hcd, fun p hp ↦ ?_⟩
  refine ⟨hk_slice_cont p hp, hD1_slice_cont p hp, hD2_slice_cont p hp, ?_, ?_⟩
  · have h1 := (hLk_deriv p hp).comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hL1 : Lk p ((1 : ℝ), (0 : ℝ)) =
        embedContinuousUnitIcc (D1k p) (hD1_slice_cont p hp) := by
      dsimp [Lk]
      rw [dite_eq_left hp]
      simp
    simpa [Function.comp_def, Function.uncurry, hL1] using h1
  · have h2 := (hLk_deriv p hp).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hL2 : Lk p ((0 : ℝ), (1 : ℝ)) =
        embedContinuousUnitIcc (D2k p) (hD2_slice_cont p hp) := by
      dsimp [Lk]
      rw [dite_eq_left hp]
      simp
    simpa [Function.comp_def, Function.uncurry, hL2] using h2

/-- Totalized lift of a 2D scalar profile $f(x, y)$ to $E = L^2([0, 1]; \mathbb{R})$ slices. -/
noncomputable def liftScalarProfile (f : ℝ → ℝ → ℝ) (x : ℝ) : EnsembleL2 := by
  classical
  exact if h : ContinuousOn (f x) unitIcc then embedContinuousUnitIcc (f x) h else 0

theorem liftScalarProfile_eq_embed {f : ℝ → ℝ → ℝ} {x : ℝ} (h : ContinuousOn (f x) unitIcc) :
    liftScalarProfile f x = embedContinuousUnitIcc (f x) h := by
  classical
  rw [liftScalarProfile, dite_eq_left h]

theorem coeFn_liftScalarProfile {f : ℝ → ℝ → ℝ} {x : ℝ} (h : ContinuousOn (f x) unitIcc) :
    (liftScalarProfile f x : ℝ → ℝ) =ᵐ[unitIccMeasure] f x := by
  rw [liftScalarProfile_eq_embed h]
  exact coeFn_embedContinuousUnitIcc (f x) h

theorem continuousOn_liftScalarProfile {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (unitIcc ×ˢ unitIcc)) :
    ContinuousOn (liftScalarProfile f) unitIcc := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hunif := (isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have hfx : ContinuousOn (f x) unitIcc :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
  have hfx₀ : ContinuousOn (f x₀) unitIcc :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx₀, hy⟩
  rw [dist_eq_norm, liftScalarProfile_eq_embed hfx, liftScalarProfile_eq_embed hfx₀,
    embedContinuousUnitIcc_sub hfx hfx₀]
  refine (norm_embedContinuousUnitIcc_le _ _ (half_pos hε).le fun y hy ↦ ?_).trans_lt
    (half_lt_self hε)
  have hpd : dist (x, y) (x₀, y) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
  exact (Real.dist_eq _ _ ▸ hδ_unif (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hpd).le

/-- Lift a $C^1$ scalar 3D kernel solution $(k, \tilde{k})$ of `IsScalarKernelPDESolution`
(eqs. (29)–(32)) to an $E = L^2([0, 1]; \mathbb{R})$ solution of `IsKernelPDESolution`
(eqs. (25)–(28)). -/
theorem isKernelPDESolution_of_isScalarKernelPDESolution
    {lam lam_x W Xi : ℝ → ℝ → ℝ} {θ3 : ℝ → ℝ → ℝ → ℝ}
    {mu mu_deriv q : ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ} {kTilde : ℝ → ℝ → ℝ}
    {U3 : Set ((ℝ × ℝ) × ℝ)} (hU3 : IsOpen U3) (hU3_sub : triDomain ×ˢ unitIcc ⊆ U3)
    (hk_c1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) U3)
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hXi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Xi p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hθ3_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (hq_cont : ContinuousOn q unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hscal : IsScalarKernelPDESolution lam lam_x W Xi θ3 mu mu_deriv q k kTilde) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ triDomain ⊆ U ∧
      ContDiffOn ℝ 1 (Function.uncurry (liftScalarKernel k)) U ∧
      IsKernelPDESolution (ensembleMultOp lam hlam_cont) (ensembleMultOp lam_x hlam_x_cont)
        (ensembleIntegralOpTranspose θ3 hθ3_cont)
        (liftScalarProfile W) (liftScalarProfile Xi)
        mu mu_deriv (embedContinuousUnitIcc q hq_cont) (liftScalarKernel k) kTilde := by
  classical
  obtain ⟨U2, hU2, hU2_sub, hcd, hderiv_data⟩ :=
    exists_liftScalarKernel_open_contDiffOn hU3 hU3_sub hk_c1
  rcases (isScalarKernelPDESolution_iff _ _ _ _ _ _ _ _ _ _).1 hscal with
    ⟨hkT_pde, hk_pde, hk_diag, hkT_bc⟩
  refine ⟨U2, hU2, hU2_sub, hcd, (isKernelPDESolution_iff _ _ _ _ _ _ _ _ _ _).2 ⟨?_, ?_⟩⟩
  · intro p hp
    have hp_mem := triDomain_subset_prod hp
    have hξ_mem : p.2 ∈ unitIcc := hp_mem.2
    obtain ⟨kTx, kTxi, hkTx, hkTxi, hkT_eq⟩ := hkT_pde p hp
    obtain ⟨hk_sl, hD1_sl, hD2_sl, hd1, hd2⟩ := hderiv_data p (hU2_sub hp)
    refine ⟨embedContinuousUnitIcc _ hD1_sl, embedContinuousUnitIcc _ hD2_sl, kTx, kTxi,
      hd1, hd2, hkTx, hkTxi, ?_, ?_⟩
    · have hW_sl : ContinuousOn (W p.2) unitIcc :=
        hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hξ_mem, hy⟩
      have hXi_sl : ContinuousOn (Xi p.2) unitIcc :=
        hXi_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hξ_mem, hy⟩
      ext1
      have h1 : ((mu p.1 • embedContinuousUnitIcc _ hD1_sl : EnsembleL2) : ℝ → ℝ) =ᵐ[unitIccMeasure]
          fun y ↦ mu p.1 * fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2)
            (p, y) ((1, 0), 0) := by
        filter_upwards [Lp.coeFn_smul (mu p.1) (embedContinuousUnitIcc _ hD1_sl),
          coeFn_embedContinuousUnitIcc _ hD1_sl] with y hs he
        rw [hs, Pi.smul_apply, smul_eq_mul, he]
      have h2 : (ensembleMultOp lam hlam_cont p.2 (embedContinuousUnitIcc _ hD2_sl) : ℝ → ℝ) =ᵐ[
            unitIccMeasure]
          fun y ↦ lam p.2 y * fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2)
            (p, y) ((0, 1), 0) := by
        filter_upwards [coeFn_ensembleMultOp lam hlam_cont hξ_mem (embedContinuousUnitIcc _ hD2_sl),
          coeFn_embedContinuousUnitIcc _ hD2_sl] with y hm he
        rw [hm, he]
      have h3 : (ensembleMultOp lam_x hlam_x_cont p.2 (liftScalarKernel k p.1 p.2) : ℝ → ℝ) =ᵐ[
            unitIccMeasure]
          fun y ↦ lam_x p.2 y * k p.1 p.2 y := by
        filter_upwards [coeFn_ensembleMultOp lam_x hlam_x_cont hξ_mem (liftScalarKernel k p.1 p.2),
          coeFn_liftScalarKernel hk_sl] with y hm he
        rw [hm, he]
      have h4 : (ensembleIntegralOpTranspose θ3 hθ3_cont p.2 (liftScalarKernel k p.1 p.2) :
            ℝ → ℝ) =ᵐ[unitIccMeasure]
          fun y ↦ ∫ η in (0 : ℝ)..1, θ3 p.2 η y * k p.1 p.2 η := by
        filter_upwards [coeFn_ensembleIntegralOpTranspose θ3 hθ3_cont hξ_mem
            (liftScalarKernel k p.1 p.2)] with y hm
        rw [hm, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_liftScalarKernel hk_sl] with η hη
        rw [hη]
      have h5 : ((kTilde p.1 p.2 • liftScalarProfile Xi p.2 : EnsembleL2) : ℝ → ℝ) =ᵐ[
            unitIccMeasure]
          fun y ↦ kTilde p.1 p.2 * Xi p.2 y := by
        filter_upwards [Lp.coeFn_smul (kTilde p.1 p.2) (liftScalarProfile Xi p.2),
          coeFn_liftScalarProfile hXi_sl] with y hs he
        rw [hs, Pi.smul_apply, smul_eq_mul, he]
      filter_upwards [Lp.coeFn_sub (mu p.1 • embedContinuousUnitIcc _ hD1_sl)
          (ensembleMultOp lam hlam_cont p.2 (embedContinuousUnitIcc _ hD2_sl)),
        Lp.coeFn_add ((ensembleMultOp lam_x hlam_x_cont p.2 +
            ensembleIntegralOpTranspose θ3 hθ3_cont p.2) (liftScalarKernel k p.1 p.2))
          (kTilde p.1 p.2 • liftScalarProfile Xi p.2),
        Lp.coeFn_add (ensembleMultOp lam_x hlam_x_cont p.2 (liftScalarKernel k p.1 p.2))
          (ensembleIntegralOpTranspose θ3 hθ3_cont p.2 (liftScalarKernel k p.1 p.2)),
        h1, h2, h3, h4, h5, ae_restrict_mem measurableSet_Icc]
        with y hlhs hrhs hadd_op h1y h2y h3y h4y h5y hy
      rw [hlhs, Pi.sub_apply, h1y, h2y, hrhs, Pi.add_apply, add_apply,
        hadd_op, Pi.add_apply, h3y, h4y, h5y]
      obtain ⟨kx, kxi, hkx, hkxi, hkeq⟩ := hk_pde p hp y hy
      have hfd3 := ((hk_c1.differentiableOn one_ne_zero).differentiableAt
        (hU3.mem_nhds (hU3_sub (show (p, y) ∈ triDomain ×ˢ unitIcc from ⟨hp, hy⟩)))).hasFDerivAt
      have hx_d := hfd3.comp_hasDerivAt p.1
        (((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).prodMk (hasDerivAt_const p.1 y))
      have hxi_d := hfd3.comp_hasDerivAt p.2
        (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).prodMk (hasDerivAt_const p.2 y))
      have hkx_eq : kx = fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) (p, y) ((1, 0), 0) :=
        hkx.unique (by simpa [Function.comp_def] using hx_d)
      have hkxi_eq : kxi = fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) (p, y) ((0, 1), 0) :=
        hkxi.unique (by simpa [Function.comp_def] using hxi_d)
      rw [← hkx_eq, ← hkxi_eq]
      linarith
    · rw [hkT_eq]
      congr 1
      have hW_sl : ContinuousOn (W p.2) unitIcc :=
        hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hξ_mem, hy⟩
      rw [liftScalarProfile_eq_embed hW_sl,
        inner_embedContinuousUnitIcc_left (W p.2) hW_sl (liftScalarKernel k p.1 p.2),
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_liftScalarKernel hk_sl] with y hy
      rw [hy]
  · intro x hx
    have hx_diag : (x, x) ∈ triDomain := diag_mem_triDomain hx
    have hx_0 : (x, (0 : ℝ)) ∈ triDomain := left_edge_mem_triDomain hx
    have hXi_sl : ContinuousOn (Xi x) unitIcc :=
      hXi_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
    obtain ⟨hk_xx_sl, _, _, _, _⟩ := hderiv_data (x, x) (hU2_sub hx_diag)
    obtain ⟨hk_x0_sl, _, _, _, _⟩ := hderiv_data (x, 0) (hU2_sub hx_0)
    constructor
    · ext1
      filter_upwards [Lp.coeFn_add (ensembleMultOp lam hlam_cont x (liftScalarKernel k x x))
          (mu x • liftScalarKernel k x x),
        coeFn_ensembleMultOp lam hlam_cont hx (liftScalarKernel k x x),
        Lp.coeFn_smul (mu x) (liftScalarKernel k x x),
        coeFn_liftScalarKernel hk_xx_sl,
        Lp.coeFn_neg (liftScalarProfile Xi x),
        coeFn_liftScalarProfile hXi_sl,
        ae_restrict_mem measurableSet_Icc] with y hadd hm hsmul hkcoe hneg hxi hy
      rw [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, hadd, Pi.add_apply, hm, hsmul, Pi.smul_apply, smul_eq_mul,
        hkcoe, hneg, Pi.neg_apply, hxi]
      have hpos : lam x y + mu x ≠ 0 :=
        (add_pos (hlam_pos (x, y) ⟨hx, hy⟩) (hmu_pos x hx)).ne'
      have heq := hk_diag x hx y hy
      rw [heq]
      field_simp [hpos]
      ring
    · have hq_norm : ∫ y in (0 : ℝ)..1, q y * lam 0 y * k x 0 y =
          ⟪embedContinuousUnitIcc q hq_cont,
            ensembleMultOp lam hlam_cont 0 (liftScalarKernel k x 0)⟫_ℝ := by
        rw [inner_embedContinuousUnitIcc_left q hq_cont,
          intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_ensembleMultOp lam hlam_cont zero_mem_unitIcc
            (liftScalarKernel k x 0),
          coeFn_liftScalarKernel hk_x0_sl] with y hm hk0
        rw [hm, hk0]; ring
      rw [hkT_bc x hx, hq_norm]
      have hm0 : mu 0 ≠ 0 := (hmu_pos 0 zero_mem_unitIcc).ne'
      field_simp [hm0]

end ScalarToL2

/-! ### 4. Concrete $E = L^2([0, 1]; \mathbb{R})$ Backstepping Stabilization Theorems -/

section L2Specializations

/-- Concrete $E = L^2([0, 1]; \mathbb{R})$ specialization of Theorem 1
for a multiplication transport operator $\boldsymbol{L}(x)$ (`ensembleMultOp`) and
Hilbert–Schmidt integral coupling $\boldsymbol{\Theta}(x)$ (`ensembleIntegralOp`). -/
theorem ensembleL2Backstepping_expStable
    {lam lam_x : ℝ → ℝ → ℝ} {θ3 : ℝ → ℝ → ℝ → ℝ}
    {W Xi : ℝ → EnsembleL2} {mu mu_deriv : ℝ → ℝ} {q : EnsembleL2}
    {k : ℝ → ℝ → EnsembleL2} {kTilde : ℝ → ℝ → ℝ}
    {Ulam U : Set (ℝ × ℝ)}
    (hUlam : IsOpen Ulam) (hUlam_sub : unitIcc ×ˢ unitIcc ⊆ Ulam)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) Ulam)
    (hlam_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) Ulam)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hlam_deriv : ∀ p ∈ Ulam, HasDerivAt (fun s ↦ lam s p.2) (lam_x p.1 p.2) p.1)
    (hθ3_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (hW_cont : ContinuousOn W unitIcc)
    (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hmu_deriv : ∀ x ∈ unitIcc, HasDerivAt mu (mu_deriv x) x)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    (h_kern : IsKernelPDESolution
      (ensembleMultOp lam (hlam_cont.mono hUlam_sub))
      (ensembleMultOp lam_x (hlam_x_cont.mono hUlam_sub))
      (ensembleIntegralOpTranspose θ3 hθ3_cont) W Xi mu mu_deriv q k kTilde) :
    ∃ C > 0, ∃ τ > 0,
      ∀ {u : ℝ → ℝ → EnsembleL2} {v : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)},
        IsOpen V → Ici (0 : ℝ) ×ˢ unitIcc ⊆ V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V →
        IsOriginalEnsembleSystem
          (ensembleMultOp lam (hlam_cont.mono hUlam_sub))
          (ensembleIntegralOp θ3 hθ3_cont) W Xi mu q
          (backsteppingFeedback k kTilde u v) u v →
        ∀ t ≥ 0,
          jointSpatialNorm (u t) (v t) ≤
            C * jointSpatialNorm (u 0) (v 0) * Real.exp (-τ * t) := by
  have hlam_icc : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    hlam_cont.mono hUlam_sub
  have hlam_x_icc : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    hlam_x_cont.mono hUlam_sub
  obtain ⟨L_ext, hL_ext_eq, hL_ext_deriv⟩ :=
    exists_ensembleMultOp_extension_hasDerivAt lam lam_x hUlam hUlam_sub hlam_cont hlam_x_cont
      hlam_deriv
  obtain ⟨pmax, hpmax_mem, hpmax⟩ :=
    (isCompact_unitIcc.prod isCompact_unitIcc).exists_isMaxOn
      (nonempty_unitIcc.prod nonempty_unitIcc) hlam_icc
  set M_lam : ℝ := lam pmax.1 pmax.2
  have hM_lam : 0 < M_lam := hlam_pos pmax hpmax_mem
  have hc_Linv : 0 < M_lam⁻¹ := inv_pos.2 hM_lam
  have h_kern_ext : IsKernelPDESolution L_ext (ensembleMultOp lam_x hlam_x_icc)
      (ensembleIntegralOpTranspose θ3 hθ3_cont) W Xi mu mu_deriv q k kTilde := by
    rcases (isKernelPDESolution_iff _ _ _ _ _ _ _ _ _ _).1 h_kern with ⟨hpde, hbc⟩
    refine (isKernelPDESolution_iff _ _ _ _ _ _ _ _ _ _).2 ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨kx, kxi, kTx, kTxi, hkx, hkxi, hkTx, hkTxi, h1, h2⟩ := hpde p hp
      have hξ : p.2 ∈ unitIcc := (triDomain_subset_prod hp).2
      exact ⟨kx, kxi, kTx, kTxi, hkx, hkxi, hkTx, hkTxi,
        by simpa only [hL_ext_eq p.2 hξ] using h1, h2⟩
    · obtain ⟨hb1, hb2⟩ := hbc x hx
      exact ⟨by simpa only [hL_ext_eq x hx] using hb1,
        by simpa only [hL_ext_eq 0 zero_mem_unitIcc] using hb2⟩
  obtain ⟨C, hC, τ, hτ, hexp⟩ := ensembleBackstepping_expStable
    (L_op := L_ext) (L_deriv := ensembleMultOp lam_x hlam_x_icc)
    (Theta := ensembleIntegralOp θ3 hθ3_cont)
    (Theta_t := ensembleIntegralOpTranspose θ3 hθ3_cont)
    (L_inv := ensembleMultOpInv lam hlam_icc hlam_pos)
    hU hU_sub h_kern_ext hk_c1 hkTilde_c1
    (fun x hx a b ↦ by
      rw [hL_ext_eq x hx]; exact inner_ensembleMultOp_selfAdjoint lam hlam_icc hx a b)
    hL_ext_deriv
    (continuousOn_ensembleMultOpInv lam hlam_icc hlam_pos)
    (fun x hx a b ↦ inner_ensembleMultOpInv_selfAdjoint lam hlam_icc hlam_pos hx a b)
    (fun x hx a ↦ by rw [hL_ext_eq x hx]; exact ensembleMultOpInv_comp lam hlam_icc hlam_pos hx a)
    hc_Linv
    (fun x hx a ↦ inner_ensembleMultOpInv_ge_of_le lam hlam_icc hlam_pos hM_lam
      (fun p hp ↦ hxmax_mem_eq hpmax p hp) hx a)
    (continuousOn_ensembleIntegralOp θ3 hθ3_cont)
    (fun x hx a b ↦ inner_ensembleIntegralOp_eq_transpose θ3 hθ3_cont x a b)
    hmu_cont hmu_pos hmu_deriv hW_cont
  refine ⟨C, hC, τ, hτ, fun {u v V} hV hV_sub hu_c1 hv_c1 h_orig t ht ↦ ?_⟩
  have h_orig_ext : IsOriginalEnsembleSystem L_ext (ensembleIntegralOp θ3 hθ3_cont) W Xi mu q
      (backsteppingFeedback k kTilde u v) u v := by
    rcases (isOriginalEnsembleSystem_iff _ _ _ _ _ _ _ _ _).1 h_orig with ⟨hpde, hbc⟩
    refine (isOriginalEnsembleSystem_iff _ _ _ _ _ _ _ _ _).2 ⟨fun t ht x hx ↦ ?_, hbc⟩
    obtain ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, h1, h2⟩ := hpde t ht x hx
    exact ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, by simpa only [hL_ext_eq x hx] using h1, h2⟩
  exact hexp hV hV_sub hu_c1 hv_c1 h_orig_ext t ht
where
  hxmax_mem_eq {pmax : ℝ × ℝ} {lam : ℝ → ℝ → ℝ}
      (hpmax : IsMaxOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) pmax)
      (p : ℝ × ℝ) (hp : p ∈ unitIcc ×ˢ unitIcc) : lam p.1 p.2 ≤ lam pmax.1 pmax.2 :=
    isMaxOn_iff.1 hpmax p hp

/-- Scalar 3D kernel version of Theorem 1 on
$E = L^2([0, 1]; \mathbb{R})$, lifting scalar data $(W, \Xi, q)$ and scalar 3D Goursat kernels
$(k, \tilde{k})$ solving `IsScalarKernelPDESolution` (eqs. (29)–(32)) to `EnsembleL2` closed-loop
exponential stability under the feedback law eq. (33). -/
theorem ensembleL2ScalarBackstepping_expStable
    {lam lam_x W Xi : ℝ → ℝ → ℝ} {θ3 : ℝ → ℝ → ℝ → ℝ}
    {mu mu_deriv q : ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ} {kTilde : ℝ → ℝ → ℝ}
    {Ulam : Set (ℝ × ℝ)} {U3 : Set ((ℝ × ℝ) × ℝ)} {U : Set (ℝ × ℝ)}
    (hUlam : IsOpen Ulam) (hUlam_sub : unitIcc ×ˢ unitIcc ⊆ Ulam)
    (hU3 : IsOpen U3) (hU3_sub : triDomain ×ˢ unitIcc ⊆ U3)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) Ulam)
    (hlam_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) Ulam)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hlam_deriv : ∀ p ∈ Ulam, HasDerivAt (fun s ↦ lam s p.2) (lam_x p.1 p.2) p.1)
    (hθ3_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc))
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hXi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Xi p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hq_cont : ContinuousOn q unitIcc)
    (hmu_cont : ContinuousOn mu unitIcc)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hmu_deriv : ∀ x ∈ unitIcc, HasDerivAt mu (mu_deriv x) x)
    (hk_c1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.1 q.1.2 q.2) U3)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    (hscal : IsScalarKernelPDESolution lam lam_x W Xi θ3 mu mu_deriv q k kTilde) :
    ∃ C > 0, ∃ τ > 0,
      ∀ {u : ℝ → ℝ → EnsembleL2} {v : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)},
        IsOpen V → Ici (0 : ℝ) ×ˢ unitIcc ⊆ V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V →
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V →
        IsOriginalEnsembleSystem
          (ensembleMultOp lam (hlam_cont.mono hUlam_sub))
          (ensembleIntegralOp θ3 hθ3_cont)
          (liftScalarProfile W) (liftScalarProfile Xi)
          mu (embedContinuousUnitIcc q hq_cont)
          (fun t ↦ ∫ ξ in (0 : ℝ)..1,
            ((∫ y in (0 : ℝ)..1, k 1 ξ y * u t ξ y) + kTilde 1 ξ * v t ξ)) u v →
        ∀ t ≥ 0,
          jointSpatialNorm (u t) (v t) ≤
            C * jointSpatialNorm (u 0) (v 0) * Real.exp (-τ * t) := by
  have hlam_icc : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    hlam_cont.mono hUlam_sub
  have hlam_x_icc : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    hlam_x_cont.mono hUlam_sub
  obtain ⟨U2, hU2, hU2_sub, hk_E_cd, hkern_E⟩ :=
    isKernelPDESolution_of_isScalarKernelPDESolution hU3 hU3_sub hk_c1 hlam_icc hlam_x_icc
      hW_cont hXi_cont hθ3_cont hq_cont hlam_pos hmu_pos hscal
  have hU_inter_open : IsOpen (U ∩ U2) := hU.inter hU2
  have hU_inter_sub : triDomain ⊆ U ∩ U2 := subset_inter hU_sub hU2_sub
  have hW_E_cont : ContinuousOn (liftScalarProfile W) unitIcc :=
    continuousOn_liftScalarProfile hW_cont
  obtain ⟨C, hC, τ, hτ, hexp⟩ := ensembleL2Backstepping_expStable hUlam hUlam_sub hU_inter_open
    hU_inter_sub hlam_cont hlam_x_cont hlam_pos hlam_deriv hθ3_cont hW_E_cont hmu_cont hmu_pos
    hmu_deriv (hk_E_cd.mono inter_subset_right) (hkTilde_c1.mono inter_subset_left) hkern_E
  refine ⟨C, hC, τ, hτ, fun {u v V} hV hV_sub hu_c1 hv_c1 h_orig t ht ↦ ?_⟩
  have hfeedback_eq :
      (fun t ↦ ∫ ξ in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1, k 1 ξ y * u t ξ y) + kTilde 1 ξ * v t ξ)) =
      backsteppingFeedback (liftScalarKernel k) kTilde u v := by
    ext t
    rw [backsteppingFeedback_apply]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ
    have h1ξ : ((1 : ℝ), ξ) ∈ triDomain := ⟨hξ.1, hξ.2, le_rfl⟩
    have hk1_cont : ContinuousOn (k 1 ξ) unitIcc :=
      hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ hU3_sub ⟨h1ξ, hy⟩
    rw [liftScalarKernel_eq_embed hk1_cont, inner_embedContinuousUnitIcc_left (k 1 ξ) hk1_cont]
  rw [hfeedback_eq] at h_orig
  exact hexp hV hV_sub hu_c1 hv_c1 h_orig t ht

end L2Specializations

end Papers.arxiv_2307_13195
