/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03482.WeightRegularity

import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation

/-!
# Automorphism Propagation and Polynomial Decay on Weighted Hardy Spaces

This module formalizes Section 4 and Subsection 4.1
of Pascal Lefèvre, Daniel Li, Hervé Queffélec, and Luis Rodríguez-Piazza, *Characterization of
weighted Hardy spaces on which all composition operators are bounded* (`arXiv:2312.03482`):

- Real Möbius composition law, rotational invariance, double-radius norm propagation, and single
  nonzero automorphism propagation across all disc automorphisms and compact subsets of
  $\mathbb{D}$.
- Polynomial lower bound (`HasSlowKernelGrowth`, `HasPolynomialDecay`) necessary for boundedness
  of a single nonzero disc-automorphism composition operator $C_{T_a}$ on $H^2(\beta)$.

## Main declarations

- `add_div_one_add_mul_mem_Ioo`,
  `abs_add_div_one_add_mul_lt_one`,
  `discAutMap_ofReal_comp_ofReal`: real Möbius group law on $(-1, 1)$ and
  `Metric.ball (0 : ℂ) 1`.
- `mapsToWeightedHardy_discAutMap_iff_norm`,
  `norm_compositionCLM_discAutMap_eq_norm`: rotational invariance of boundedness
  and operator norm of $C_{T_b}$.
- `mapsToWeightedHardy_discAutMap_of_norm_le_two_mul_div`,
  `norm_compositionCLM_discAutMap_le_sq`: double-radius propagation up to
  $2 r / (1 + r^2)$ with quadratic norm bound $\|C_{T_b}\| \le \|C_{T_r}\|^2$.
- `forall_mapsToWeightedHardy_discAutMap_of_ne_zero`,
  `exists_uniform_norm_bound_discAutMap_of_isCompact`: propagation from a single
  nonzero automorphism to all automorphisms of $\mathbb{D}$ and uniform norm bounds on compact
  subsets of $\mathbb{D}$.
- `norm_reproducingKernel_ofReal_le_inv_one_sub_rpow`,
  `hasSlowKernelGrowth_of_mapsToWeightedHardy_discAutMap`,
  `hasPolynomialDecay_of_mapsToWeightedHardy_discAutMap`: necessary polynomial decay
  and slow reproducing-kernel growth from a single nonzero disc automorphism.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{sec: T_a}`, `\label{produit}`: `add_div_one_add_mul_mem_Ioo`,
  `abs_add_div_one_add_mul_lt_one`,
  `discAutMap_ofReal_comp_ofReal`.
- `\label{first lemma}`: `mapsToWeightedHardy_discAutMap_iff_norm`,
  `norm_compositionCLM_discAutMap_eq_norm`.
- `\label{second lemma}`: `mapsToWeightedHardy_discAutMap_of_norm_le_two_mul_div`,
  `norm_compositionCLM_discAutMap_le_sq`.
- `\label{tous pour un}`: `forall_mapsToWeightedHardy_discAutMap_of_ne_zero`,
  `exists_uniform_norm_bound_discAutMap_of_isCompact`.
- `\label{polynomial lb necessary}`, `\label{slow growth of reproducing kernels}`:
  `norm_reproducingKernel_ofReal_le_inv_one_sub_rpow`,
  `hasSlowKernelGrowth_of_mapsToWeightedHardy_discAutMap`,
  `hasPolynomialDecay_of_mapsToWeightedHardy_discAutMap`.

## Formalization Notes

- In Proposition `\ref{polynomial lb necessary}` (`\eqref{slow growth of reproducing kernels}`), the
  paper restricts $x$ to $(0, 1)$; the estimate extends without change to $x = 0$ since
  $\|K_0\| = 1 / \sqrt{\beta_0} \le \|C_{T_a}\| / \sqrt{\beta_0}$ (using $\|C_{T_a}\| \ge 1$).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Real Möbius Group Law and Automorphism Propagation -/

private lemma conj_circle_coe (u : Circle) :
    starRingEnd ℂ (u : ℂ) = ((u⁻¹ : Circle) : ℂ) := by
  have h1 : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  rw [Circle.coe_inv]
  exact eq_inv_of_mul_eq_one_right h1

private lemma one_le_norm_compositionCLM {β : ℕ → ℝ} [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) :
    1 ≤ ‖WeightedHardySpace.compositionCLM β hφ hmap‖ := by
  have hfix : WeightedHardySpace.compositionCLM β hφ hmap (WeightedHardySpace.monomial β 0) =
      WeightedHardySpace.monomial β 0 := WeightedHardySpace.ext fun z hz ↦ by
    rw [WeightedHardySpace.compositionCLM_apply_of_mem β hφ hmap _ hz,
      WeightedHardySpace.monomial_apply_of_mem β 0 (hφ.2 hz),
      WeightedHardySpace.monomial_apply_of_mem β 0 hz, pow_zero, pow_zero]
  have hle := (WeightedHardySpace.compositionCLM β hφ hmap).le_opNorm
    (WeightedHardySpace.monomial β 0)
  rw [hfix] at hle
  exact (le_mul_iff_one_le_left
    (norm_pos_iff.mpr (WeightedHardySpace.monomial_ne_zero β 0))).mp hle

private lemma norm_comp_linearIsometryEquiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U₁ U₂ : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    ‖U₁.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        U₂.toLinearIsometry.toContinuousLinearMap‖ = ‖T‖ := by
  let L := U₁.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
    U₂.toLinearIsometry.toContinuousLinearMap
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ by
      change ‖U₁ (T (U₂ f))‖ ≤ ‖T‖ * ‖f‖; rw [U₁.norm_map]
      exact (T.le_opNorm (U₂ f)).trans_eq (by rw [U₂.norm_map]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun g ↦ by
      have hg : ‖T g‖ = ‖L (U₂.symm g)‖ := by
        change ‖T g‖ = ‖U₁ (T (U₂ (U₂.symm g)))‖; rw [U₁.norm_map, U₂.apply_symm_apply]
      rw [hg]; exact (L.le_opNorm (U₂.symm g)).trans_eq (by rw [U₂.symm.norm_map]))

/-- Real Möbius group law: if `a, b ∈ (-1, 1)`, then
`(a + b) / (1 + a * b) ∈ (-1, 1)`. -/
theorem add_div_one_add_mul_mem_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (hb : b ∈ Set.Ioo (-1 : ℝ) 1) : (a + b) / (1 + a * b) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 1 + a * b := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h1 : 0 < (1 - a) * (1 - b) := mul_pos (by linarith [ha.2]) (by linarith [hb.2])
  have h2 : 0 < (1 + a) * (1 + b) := mul_pos (by linarith [ha.1]) (by linarith [hb.1])
  refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_iff₀ hden).mpr ?_⟩ <;> linarith

/-- Absolute-value form of the real Möbius group law: if `|a| < 1` and `|b| < 1`, then
`|(a + b) / (1 + a * b)| < 1`. -/
theorem abs_add_div_one_add_mul_lt_one {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    |(a + b) / (1 + a * b)| < 1 :=
  abs_lt.mpr (add_div_one_add_mul_mem_Ioo (abs_lt.mp ha) (abs_lt.mp hb))

/-- Real Möbius composition law: for `a, b : ℝ` with `|a| < 1` and
`|b| < 1`, `discAutMap (a : ℂ) (discAutMap (b : ℂ) z) =
discAutMap (((a + b) / (1 + a * b) : ℝ) : ℂ) z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem discAutMap_ofReal_comp_ofReal {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discAutMap (a : ℂ) (discAutMap (b : ℂ) z) =
      discAutMap (((a + b) / (1 + a * b) : ℝ) : ℂ) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_b : 1 + (b : ℂ) * z ≠ 0 := fun h0 ↦ by
    have h1 : ‖(b : ℂ) * z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    nlinarith [abs_nonneg b, norm_nonneg z]
  have hab_pos : (0 : ℝ) < 1 + a * b := by
    have ha' := abs_lt.mp ha; have hb' := abs_lt.mp hb; nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]
  have hab_ne : (1 : ℂ) + (a : ℂ) * (b : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hab_pos.ne'
  have hden_ab : (1 : ℂ) + (((a + b) / (1 + a * b) : ℝ) : ℂ) * z ≠ 0 := fun h0 ↦ by
    have hab_lt : |(a + b) / (1 + a * b)| < 1 := abs_add_div_one_add_mul_lt_one ha hb
    have h1 : ‖(((a + b) / (1 + a * b) : ℝ) : ℂ) * z‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    nlinarith [abs_nonneg ((a + b) / (1 + a * b)), norm_nonneg z]
  rw [discAutMap_def, discAutMap_def, discAutMap_def, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal]
  have hnum : (a : ℂ) + ((b : ℂ) + z) / (1 + (b : ℂ) * z) =
      (((a : ℂ) + (b : ℂ)) + (1 + (a : ℂ) * (b : ℂ)) * z) / (1 + (b : ℂ) * z) := by
    rw [add_div' _ _ _ hden_b]; congr 1; ring
  have hden : 1 + (a : ℂ) * (((b : ℂ) + z) / (1 + (b : ℂ) * z)) =
      ((1 + (a : ℂ) * (b : ℂ)) + ((a : ℂ) + (b : ℂ)) * z) / (1 + (b : ℂ) * z) := by
    rw [mul_div_assoc', add_div' _ _ _ hden_b]; congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hden_b]
  push_cast; field_simp [hab_ne, hden_ab]

private lemma discAutMap_eq_rotation_comp (b : ℂ) :
    ∃ u : Circle, ∀ z : ℂ,
      discAutMap b z = (u : ℂ) * discAutMap ((‖b‖ : ℝ) : ℂ) (((u⁻¹ : Circle) : ℂ) * z) := by
  by_cases hb0 : b = 0
  · subst hb0; exact ⟨1, fun z ↦ by simp⟩
  · have hnorm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    let u : Circle := ⟨b / (‖b‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        div_self hnorm_pos.ne'])⟩
    have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
    have hu_mul : (u : ℂ) * (‖b‖ : ℂ) = b :=
      div_mul_cancel₀ b (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
    have hconj_b : starRingEnd ℂ b = (‖b‖ : ℂ) * (u : ℂ)⁻¹ := by
      conv_lhs => rw [← hu_mul]
      rw [map_mul, Complex.conj_ofReal, conj_circle_coe, Circle.coe_inv, mul_comm]
    refine ⟨u, fun z ↦ ?_⟩
    rw [discAutMap_def, discAutMap_def, Complex.conj_ofReal, hconj_b, Circle.coe_inv,
      mul_div_assoc']
    congr 1
    · calc b + z = (u : ℂ) * (‖b‖ : ℂ) + ((u : ℂ) * (u : ℂ)⁻¹) * z := by
            rw [hu_mul, mul_inv_cancel₀ hu_ne, one_mul]
        _ = (u : ℂ) * ((‖b‖ : ℂ) + (u : ℂ)⁻¹ * z) := by ring
    · ring

/-- Rotational invariance of boundedness: for any disc weight `β` and
`b ∈ Metric.ball (0 : ℂ) 1`, `MapsToWeightedHardy β (discAutMap b)` holds if and only if
`MapsToWeightedHardy β (discAutMap ((‖b‖ : ℝ) : ℂ))` holds. -/
theorem mapsToWeightedHardy_discAutMap_iff_norm {β : ℕ → ℝ} [IsDiscWeight β] {b : ℂ}
    (hb : b ∈ Metric.ball (0 : ℂ) 1) :
    MapsToWeightedHardy β (discAutMap b) ↔
      MapsToWeightedHardy β (discAutMap ((‖b‖ : ℝ) : ℂ)) := by
  obtain ⟨u, hu⟩ := discAutMap_eq_rotation_comp b
  have hb_norm : ‖((‖b‖ : ℝ) : ℂ)‖ < 1 := by
    simpa [Complex.norm_real] using mem_ball_zero_iff.mp hb
  have hu_inv : ∀ z : ℂ,
      discAutMap ((‖b‖ : ℝ) : ℂ) z = ((u⁻¹ : Circle) : ℂ) * discAutMap b ((u : ℂ) * z) :=
    fun z ↦ by
      rw [hu ((u : ℂ) * z), ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul,
        ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  constructor
  · intro hmap
    have hmid : MapsToWeightedHardy β (discAutMap b ∘ fun z : ℂ ↦ (u : ℂ) * z) :=
      WeightedHardySpace.mapsToWeightedHardy_comp (isDiscSelfMap_rotation u).2 hmap
        (WeightedHardySpace.mapsToWeightedHardy_rotation β u)
    rw [WeightedHardySpace.mapsToWeightedHardy_congr
      (show Set.EqOn (discAutMap ((‖b‖ : ℝ) : ℂ))
        ((fun z : ℂ ↦ ((u⁻¹ : Circle) : ℂ) * z) ∘
          (discAutMap b ∘ fun z : ℂ ↦ (u : ℂ) * z)) (Metric.ball (0 : ℂ) 1) from
        fun z _ ↦ hu_inv z)]
    exact WeightedHardySpace.mapsToWeightedHardy_comp
      ((isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb)).2.comp (isDiscSelfMap_rotation u).2)
      (WeightedHardySpace.mapsToWeightedHardy_rotation β u⁻¹) hmid
  · intro hmap
    have hmid :
        MapsToWeightedHardy β (discAutMap ((‖b‖ : ℝ) : ℂ) ∘ fun z : ℂ ↦ ((u⁻¹ : Circle) : ℂ) * z) :=
      WeightedHardySpace.mapsToWeightedHardy_comp (isDiscSelfMap_rotation u⁻¹).2 hmap
        (WeightedHardySpace.mapsToWeightedHardy_rotation β u⁻¹)
    rw [WeightedHardySpace.mapsToWeightedHardy_congr
      (show Set.EqOn (discAutMap b)
        ((fun z : ℂ ↦ (u : ℂ) * z) ∘
          (discAutMap ((‖b‖ : ℝ) : ℂ) ∘ fun z : ℂ ↦ ((u⁻¹ : Circle) : ℂ) * z))
        (Metric.ball (0 : ℂ) 1) from fun z _ ↦ hu z)]
    exact WeightedHardySpace.mapsToWeightedHardy_comp
      ((isDiscSelfMap_discAutMap hb_norm).2.comp (isDiscSelfMap_rotation u⁻¹).2)
      (WeightedHardySpace.mapsToWeightedHardy_rotation β u) hmid

/-- Rotational invariance of operator norms: for any disc weight `β` and
`b ∈ Metric.ball (0 : ℂ) 1`, the composition operators `C_{T_b}` and `C_{T_{|b|}}` on
`WeightedHardySpace β` have identical operator norms. -/
theorem norm_compositionCLM_discAutMap_eq_norm {β : ℕ → ℝ} [IsDiscWeight β] {b : ℂ}
    (hb : b ∈ Metric.ball (0 : ℂ) 1)
    (hmap : MapsToWeightedHardy β (discAutMap b))
    (hmap_norm : MapsToWeightedHardy β (discAutMap ((‖b‖ : ℝ) : ℂ))) :
    ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb))
        hmap‖ =
      ‖WeightedHardySpace.compositionCLM β
        (isDiscSelfMap_discAutMap (by simpa [Complex.norm_real] using mem_ball_zero_iff.mp hb))
        hmap_norm‖ := by
  obtain ⟨u, hu⟩ := discAutMap_eq_rotation_comp b
  have hb_norm : ‖((‖b‖ : ℝ) : ℂ)‖ < 1 := by
    simpa [Complex.norm_real] using mem_ball_zero_iff.mp hb
  let hrot_u := isDiscSelfMap_rotation u
  let hrot_uinv := isDiscSelfMap_rotation u⁻¹
  let hT_norm := isDiscSelfMap_discAutMap hb_norm
  let hmap_u := WeightedHardySpace.mapsToWeightedHardy_rotation β u
  let hmap_uinv := WeightedHardySpace.mapsToWeightedHardy_rotation β u⁻¹
  have hcomp_op :
      WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb))
          hmap =
        WeightedHardySpace.compositionCLM β hrot_uinv hmap_uinv ∘L
          WeightedHardySpace.compositionCLM β hT_norm hmap_norm ∘L
          WeightedHardySpace.compositionCLM β hrot_u hmap_u := by
    refine (WeightedHardySpace.eq_compositionCLM_of_apply_eq β _ hmap _ fun f z hz ↦ ?_).symm
    have hz1 : ((u⁻¹ : Circle) : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := hrot_uinv.2 hz
    have hz2 : discAutMap ((‖b‖ : ℝ) : ℂ) (((u⁻¹ : Circle) : ℂ) * z) ∈ Metric.ball (0 : ℂ) 1 :=
      hT_norm.2 hz1
    simp only [ContinuousLinearMap.comp_apply,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz1,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz2, hu z]
  rw [hcomp_op, WeightedHardySpace.compositionCLM_rotation,
    WeightedHardySpace.compositionCLM_rotation]
  exact norm_comp_linearIsometryEquiv (WeightedHardySpace.rotationIso β u⁻¹)
    (WeightedHardySpace.rotationIso β u)
    (WeightedHardySpace.compositionCLM β hT_norm hmap_norm)

private lemma two_mul_div_one_add_sq_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    2 * r / (1 + r ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  exact ⟨div_pos (by linarith [hr.1]) hden,
    (div_lt_one hden).mpr (by nlinarith [sq_nonneg (1 - r), hr.2])⟩

private lemma exists_sphere_discAutMap_norm_eq {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * r / (1 + r ^ 2)) :
    ∃ s : ℂ, ‖s‖ = r ∧ ‖discAutMap s (r : ℂ)‖ = t := by
  let g : ℝ → ℝ := fun θ ↦
    ‖discAutMap ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (r : ℂ)‖
  have hden_ne : ∀ θ : ℝ,
      1 + starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * (r : ℂ) ≠ 0 := by
    intro θ h0
    have h1 : ‖starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * (r : ℂ)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
    rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      hexp_norm, mul_one] at h1
    nlinarith [hr.1, hr.2]
  have hg_cont : Continuous g := by
    refine Continuous.norm ?_
    simp only [discAutMap_def]
    exact Continuous.div (by fun_prop)
      (continuous_const.add ((Continuous.comp Complex.continuous_conj (by fun_prop)).mul
        continuous_const)) hden_ne
  have hg0 : g 0 = 2 * r / (1 + r ^ 2) := by
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, discAutMap_def,
      Complex.conj_ofReal]
    rw [show ((r : ℂ) + (r : ℂ)) / (1 + (r : ℂ) * (r : ℂ)) =
        (((2 * r / (1 + r ^ 2) : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith [hr.1]) (by positivity))]
  have hgpi : g Real.pi = 0 := by
    have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    simp [g, hexp_pi, discAutMap_def]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn
    (by rw [hgpi, hg0]; exact ⟨ht0, ht1⟩)
  refine ⟨(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)), ?_, hθ⟩
  have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hexp_norm, mul_one]

private lemma exists_discAutMap_factorization {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {b : ℂ} (hble : ‖b‖ ≤ 2 * r / (1 + r ^ 2)) :
    ∃ (s : ℂ) (u₁ u₂ : Circle), ‖s‖ = r ∧
      Set.EqOn (discAutMap b)
        (fun z ↦ (u₁ : ℂ) * discAutMap s (discAutMap (r : ℂ) ((u₂ : ℂ) * z)))
        (Metric.ball (0 : ℂ) 1) := by
  have hb_lt1 : ‖b‖ < 1 := hble.trans_lt (two_mul_div_one_add_sq_mem_Ioo hr).2
  obtain ⟨s, hs_norm, hTs_norm⟩ := exists_sphere_discAutMap_norm_eq hr (norm_nonneg b) hble
  have hs_lt1 : ‖s‖ < 1 := hs_norm.symm ▸ hr.2
  have hr_lt1 : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
  let w : ℂ := discAutMap s (discAutMap (r : ℂ) 0)
  have hw_norm : ‖w‖ = ‖b‖ := by simpa [w, discAutMap_apply_zero] using hTs_norm
  have h_u1 : ∃ u₁ : Circle, (u₁ : ℂ) * w = b := by
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨1, by simp [norm_eq_zero.mp (by simpa using hw_norm)]⟩
    · have hw_ne : w ≠ 0 := norm_pos_iff.mp (hw_norm.symm ▸ norm_pos_iff.mpr hb0)
      refine ⟨⟨b / w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, hw_norm, div_self (norm_pos_iff.mpr hb0).ne'])⟩, div_mul_cancel₀ b hw_ne⟩
  obtain ⟨u₁, hu₁⟩ := h_u1
  let H₁ : ℂ → ℂ := fun z ↦ (u₁ : ℂ) * discAutMap s (discAutMap (r : ℂ) z)
  let H₂ : ℂ → ℂ := fun z ↦ discAutMap (-(r : ℂ)) (discAutMap (-s) (((u₁⁻¹ : Circle) : ℂ) * z))
  have hH₁_self : IsDiscSelfMap H₁ :=
    (isDiscSelfMap_rotation u₁).comp
      ((isDiscSelfMap_discAutMap hs_lt1).comp (isDiscSelfMap_discAutMap hr_lt1))
  have hH₂_self : IsDiscSelfMap H₂ :=
    (isDiscSelfMap_discAutMap (by simpa using hr_lt1)).comp
      ((isDiscSelfMap_discAutMap (by simpa using hs_lt1)).comp (isDiscSelfMap_rotation u₁⁻¹))
  have hF_self : IsDiscSelfMap (discAutMap (-b) ∘ H₁) :=
    (isDiscSelfMap_discAutMap (by simpa using hb_lt1)).comp hH₁_self
  have hG_self : IsDiscSelfMap (H₂ ∘ discAutMap b) :=
    hH₂_self.comp (isDiscSelfMap_discAutMap hb_lt1)
  have hGF : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (H₂ ∘ discAutMap b) ((discAutMap (-b) ∘ H₁) z) = z := fun z hz ↦ by
    simp only [Function.comp_apply]
    rw [discAutMap_discAutMap_neg hb_lt1 (hH₁_self.2 hz)]
    dsimp only [H₂, H₁]
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul,
      discAutMap_neg_discAutMap hs_lt1 ((isDiscSelfMap_discAutMap hr_lt1).2 hz),
      discAutMap_neg_discAutMap hr_lt1 hz]
  have hF0 : (discAutMap (-b) ∘ H₁) 0 = 0 := by
    simp only [Function.comp_apply, H₁, w] at hu₁ ⊢; rw [hu₁]; simp [discAutMap_def]
  obtain ⟨c, hc_norm, hFc⟩ := TauCeti.exists_eqOn_const_mul_of_leftInvOn_ball_of_map_zero
    hF_self.1 hG_self.1 hF_self.2 hG_self.2 hGF hF0
  have hc_ne : c ≠ 0 := norm_pos_iff.mp (by linarith)
  let u₂ : Circle :=
    ⟨c⁻¹, mem_sphere_zero_iff_norm.mpr (by rw [norm_inv, hc_norm, inv_one])⟩
  refine ⟨s, u₁, u₂, hs_norm, fun z hz ↦ ?_⟩
  have hu₂z : (u₂ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := (isDiscSelfMap_rotation u₂).2 hz
  have hstep := hFc hu₂z
  simp only [Function.comp_apply] at hstep
  have hcancel : c * ((u₂ : ℂ) * z) = z := by
    change c * (c⁻¹ * z) = z; rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [hcancel] at hstep
  have hTb := congrArg (discAutMap b) hstep
  rw [discAutMap_discAutMap_neg hb_lt1 (hH₁_self.2 hu₂z)] at hTb
  exact hTb.symm

/-- Double-radius boundedness propagation: given `r ∈ (0, 1)` such that
`MapsToWeightedHardy β (discAutMap (r : ℂ))`, every `b : ℂ` with `‖b‖ ≤ 2 * r / (1 + r ^ 2)`
satisfies `MapsToWeightedHardy β (discAutMap b)`. -/
theorem mapsToWeightedHardy_discAutMap_of_norm_le_two_mul_div {β : ℕ → ℝ} [IsDiscWeight β]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hmap_r : MapsToWeightedHardy β (discAutMap (r : ℂ)))
    {b : ℂ} (hble : ‖b‖ ≤ 2 * r / (1 + r ^ 2)) :
    MapsToWeightedHardy β (discAutMap b) := by
  obtain ⟨s, u₁, u₂, hs_norm, heq⟩ := exists_discAutMap_factorization hr hble
  have hs_ball : s ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hs_norm]; exact hr.2
  have hr_lt1 : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
  have hmap_s : MapsToWeightedHardy β (discAutMap s) :=
    (mapsToWeightedHardy_discAutMap_iff_norm hs_ball).mpr (by simpa [hs_norm] using hmap_r)
  have h1 : MapsToWeightedHardy β (discAutMap (r : ℂ) ∘ fun z : ℂ ↦ (u₂ : ℂ) * z) :=
    WeightedHardySpace.mapsToWeightedHardy_comp (isDiscSelfMap_rotation u₂).2 hmap_r
      (WeightedHardySpace.mapsToWeightedHardy_rotation β u₂)
  have h2 : MapsToWeightedHardy β
      (discAutMap s ∘ (discAutMap (r : ℂ) ∘ fun z : ℂ ↦ (u₂ : ℂ) * z)) :=
    WeightedHardySpace.mapsToWeightedHardy_comp
      ((isDiscSelfMap_discAutMap hr_lt1).2.comp (isDiscSelfMap_rotation u₂).2) hmap_s h1
  have h3 : MapsToWeightedHardy β
      ((fun z : ℂ ↦ (u₁ : ℂ) * z) ∘
        (discAutMap s ∘ (discAutMap (r : ℂ) ∘ fun z : ℂ ↦ (u₂ : ℂ) * z))) :=
    WeightedHardySpace.mapsToWeightedHardy_comp
      ((isDiscSelfMap_discAutMap (hs_norm ▸ hr.2)).2.comp
        ((isDiscSelfMap_discAutMap hr_lt1).2.comp (isDiscSelfMap_rotation u₂).2))
      (WeightedHardySpace.mapsToWeightedHardy_rotation β u₁) h2
  exact (WeightedHardySpace.mapsToWeightedHardy_congr heq).mpr h3

/-- Double-radius quadratic norm bound: given `r ∈ (0, 1)` such that
`MapsToWeightedHardy β (discAutMap (r : ℂ))`, for every `b ∈ Metric.ball (0 : ℂ) 1` with
`‖b‖ ≤ 2 * r / (1 + r ^ 2)`, `‖C_{T_b}‖ ≤ ‖C_{T_r}‖ ^ 2` on `WeightedHardySpace β`. -/
theorem norm_compositionCLM_discAutMap_le_sq {β : ℕ → ℝ} [IsDiscWeight β] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hmap_r : MapsToWeightedHardy β (discAutMap (r : ℂ)))
    {b : ℂ} (hb : b ∈ Metric.ball (0 : ℂ) 1) (hble : ‖b‖ ≤ 2 * r / (1 + r ^ 2))
    (hmap_b : MapsToWeightedHardy β (discAutMap b)) :
    ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb))
        hmap_b‖ ≤
      ‖WeightedHardySpace.compositionCLM β
        (isDiscSelfMap_discAutMap (by simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          using hr.2)) hmap_r‖ ^ 2 := by
  obtain ⟨s, u₁, u₂, hs_norm, heq⟩ := exists_discAutMap_factorization hr hble
  have hs_ball : s ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hs_norm]; exact hr.2
  have hr_lt1 : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2
  have hmap_s : MapsToWeightedHardy β (discAutMap s) :=
    (mapsToWeightedHardy_discAutMap_iff_norm hs_ball).mpr (by simpa [hs_norm] using hmap_r)
  let hrot₁ := isDiscSelfMap_rotation u₁
  let hrot₂ := isDiscSelfMap_rotation u₂
  let hTs := isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hs_ball)
  let hTr := isDiscSelfMap_discAutMap hr_lt1
  let hmap₁ := WeightedHardySpace.mapsToWeightedHardy_rotation β u₁
  let hmap₂ := WeightedHardySpace.mapsToWeightedHardy_rotation β u₂
  have hcomp_op :
      WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb))
          hmap_b =
        WeightedHardySpace.compositionCLM β hrot₂ hmap₂ ∘L
          (WeightedHardySpace.compositionCLM β hTr hmap_r ∘L
            WeightedHardySpace.compositionCLM β hTs hmap_s) ∘L
          WeightedHardySpace.compositionCLM β hrot₁ hmap₁ := by
    refine (WeightedHardySpace.eq_compositionCLM_of_apply_eq β _ hmap_b _ fun f z hz ↦ ?_).symm
    have hz1 : (u₂ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := hrot₂.2 hz
    have hz2 : discAutMap (r : ℂ) ((u₂ : ℂ) * z) ∈ Metric.ball (0 : ℂ) 1 := hTr.2 hz1
    have hz3 : discAutMap s (discAutMap (r : ℂ) ((u₂ : ℂ) * z)) ∈ Metric.ball (0 : ℂ) 1 :=
      hTs.2 hz2
    simp only [ContinuousLinearMap.comp_apply,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz1,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz2,
      WeightedHardySpace.compositionCLM_apply_of_mem _ _ _ _ hz3, ← heq hz]
  rw [hcomp_op, WeightedHardySpace.compositionCLM_rotation,
    WeightedHardySpace.compositionCLM_rotation,
    norm_comp_linearIsometryEquiv (WeightedHardySpace.rotationIso β u₂)
      (WeightedHardySpace.rotationIso β u₁)]
  have hnorm_s :
      ‖WeightedHardySpace.compositionCLM β hTs hmap_s‖ =
        ‖WeightedHardySpace.compositionCLM β hTr hmap_r‖ := by
    have heq_norm : (‖s‖ : ℂ) = (r : ℂ) := by rw [hs_norm]
    exact (norm_compositionCLM_discAutMap_eq_norm hs_ball hmap_s
      (by simpa [heq_norm] using hmap_r)).trans (congrArg norm
        (WeightedHardySpace.compositionCLM_congr β _ _ _ _ fun z _ ↦ by rw [heq_norm]))
  calc
    ‖WeightedHardySpace.compositionCLM β hTr hmap_r ∘L
        WeightedHardySpace.compositionCLM β hTs hmap_s‖
        ≤ ‖WeightedHardySpace.compositionCLM β hTr hmap_r‖ *
            ‖WeightedHardySpace.compositionCLM β hTs hmap_s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖WeightedHardySpace.compositionCLM β hTr hmap_r‖ ^ 2 := by rw [hnorm_s, sq]

private noncomputable def iterMobius (r : ℝ) : ℕ → ℝ
  | 0 => r
  | n + 1 => 2 * iterMobius r n / (1 + (iterMobius r n) ^ 2)

private lemma iterMobius_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    iterMobius r n ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact two_mul_div_one_add_sq_mem_Ioo ih

private lemma iterMobius_lt_succ {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    iterMobius r n < iterMobius r (n + 1) := by
  have hn := iterMobius_mem_Ioo hr n
  rw [iterMobius, lt_div_iff₀ (by positivity)]
  nlinarith [hn.1, hn.2]

private lemma tendsto_iterMobius_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (iterMobius r) atTop (𝓝 1) := by
  have hmono : Monotone (iterMobius r) :=
    (strictMono_nat_of_lt_succ (iterMobius_lt_succ hr)).monotone
  have hbdd : BddAbove (Set.range (iterMobius r)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterMobius_mem_Ioo hr n).2.le⟩
  set L : ℝ := ⨆ n : ℕ, iterMobius r n
  have hlim : Tendsto (iterMobius r) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL_pos : 0 < L := hr.1.trans_le (le_ciSup hbdd 0)
  have hL_le : L ≤ 1 := ciSup_le fun n ↦ (iterMobius_mem_Ioo hr n).2.le
  have hden : 1 + L ^ 2 ≠ 0 := by positivity
  have heq : L = 2 * L / (1 + L ^ 2) := tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1))
    ((hlim.const_mul 2).div (tendsto_const_nhds.add (hlim.pow 2)) hden)
  have hmul := (eq_div_iff hden).mp heq
  have hL_eq : L = 1 := by nlinarith [hL_pos, hL_le]
  rwa [← hL_eq]

private lemma iterMobius_mapsTo_and_norm {β : ℕ → ℝ} [IsDiscWeight β] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hmap_r : MapsToWeightedHardy β (discAutMap (r : ℂ))) :
    ∀ n : ℕ, ∃ hmap : MapsToWeightedHardy β (discAutMap ((iterMobius r n : ℝ) : ℂ)),
      ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (by
          simpa [Complex.norm_real, Real.norm_of_nonneg (iterMobius_mem_Ioo hr n).1.le] using
            (iterMobius_mem_Ioo hr n).2)) hmap‖ ≤
        ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (by
          simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2))
          hmap_r‖ ^ (2 ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨hmap_r, by simp [iterMobius]⟩
  | succ n ih =>
    obtain ⟨hmap_n, hnorm_n⟩ := ih
    have hn_mem := iterMobius_mem_Ioo hr n
    have hn1_mem := iterMobius_mem_Ioo hr (n + 1)
    have hn1_ball : ((iterMobius r (n + 1) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hn1_mem.1.le]; exact hn1_mem.2
    have hn1_le : ‖((iterMobius r (n + 1) : ℝ) : ℂ)‖ ≤
        2 * iterMobius r n / (1 + (iterMobius r n) ^ 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hn1_mem.1.le]; rfl
    have hmap_n1 := mapsToWeightedHardy_discAutMap_of_norm_le_two_mul_div hn_mem hmap_n hn1_le
    refine ⟨hmap_n1, ?_⟩
    calc
      ‖WeightedHardySpace.compositionCLM β _ hmap_n1‖
          ≤ ‖WeightedHardySpace.compositionCLM β _ hmap_n‖ ^ 2 :=
            norm_compositionCLM_discAutMap_le_sq hn_mem hmap_n hn1_ball hn1_le hmap_n1
      _ ≤ (‖WeightedHardySpace.compositionCLM β _ hmap_r‖ ^ (2 ^ n)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_n 2
      _ = ‖WeightedHardySpace.compositionCLM β _ hmap_r‖ ^ (2 ^ (n + 1)) := by
            rw [← pow_mul, pow_succ]

/-- Global disc-automorphism propagation: if `MapsToWeightedHardy β
(discAutMap a)` holds for a single nonzero `a ∈ Metric.ball (0 : ℂ) 1`, then
`MapsToWeightedHardy β (discAutMap b)` holds for every `b ∈ Metric.ball (0 : ℂ) 1`. -/
theorem forall_mapsToWeightedHardy_discAutMap_of_ne_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hex : ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a)) :
    ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b) := by
  obtain ⟨a, ha_ball, ha_ne, hmap_a⟩ := hex
  have hr : ‖a‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr ha_ne, mem_ball_zero_iff.mp ha_ball⟩
  have hmap_r := (mapsToWeightedHardy_discAutMap_iff_norm ha_ball).mp hmap_a
  intro b hb
  obtain ⟨N, hN⟩ :=
    ((tendsto_iterMobius_one hr).eventually (lt_mem_nhds (mem_ball_zero_iff.mp hb))).exists
  obtain ⟨hmap_N, _⟩ := iterMobius_mapsTo_and_norm hr hmap_r N
  exact mapsToWeightedHardy_discAutMap_of_norm_le_two_mul_div (iterMobius_mem_Ioo hr N) hmap_N
    (hN.le.trans (iterMobius_lt_succ hr N).le)

/-- Compact uniform operator-norm bound: if
`MapsToWeightedHardy β (discAutMap a)` holds for a single nonzero `a ∈ Metric.ball (0 : ℂ) 1`, then
for every compact `K ⊆ Metric.ball (0 : ℂ) 1`, the operator norms
`‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap _) hmap‖` are uniformly bounded for
all `b ∈ K`. -/
theorem exists_uniform_norm_bound_discAutMap_of_isCompact {β : ℕ → ℝ} [IsDiscWeight β]
    (hex : ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a))
    {K : Set ℂ} (hK_cpt : IsCompact K) (hK_sub : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ M > (0 : ℝ), ∀ b ∈ K, ∀ (hb : b ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap b)),
      ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb))
          hmap‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hb ↦ absurd hb (Set.notMem_empty _)⟩
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_norm.continuousOn
  obtain ⟨a, ha_ball, ha_ne, hmap_a⟩ := hex
  have hr : ‖a‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr ha_ne, mem_ball_zero_iff.mp ha_ball⟩
  have hmap_r := (mapsToWeightedHardy_discAutMap_iff_norm ha_ball).mp hmap_a
  obtain ⟨N, hN⟩ := ((tendsto_iterMobius_one hr).eventually
    (lt_mem_nhds (mem_ball_zero_iff.mp (hK_sub hz₀_mem)))).exists
  obtain ⟨hmap_N, hnorm_N⟩ := iterMobius_mapsTo_and_norm hr hmap_r N
  let C₀ : ℝ := ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2)) hmap_r‖
  have hC₀_ge1 : 1 ≤ C₀ := one_le_norm_compositionCLM _ _
  refine ⟨C₀ ^ (2 ^ (N + 1)), pow_pos (zero_lt_one.trans_le hC₀_ge1) _, fun b hbK hb hmap ↦ ?_⟩
  have hble : ‖b‖ ≤ 2 * iterMobius ‖a‖ N / (1 + (iterMobius ‖a‖ N) ^ 2) :=
    (hz₀_max hbK).trans (hN.le.trans (iterMobius_lt_succ hr N).le)
  calc
    ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp hb))
        hmap‖
        ≤ ‖WeightedHardySpace.compositionCLM β _ hmap_N‖ ^ 2 :=
          norm_compositionCLM_discAutMap_le_sq (iterMobius_mem_Ioo hr N) hmap_N hb hble hmap
    _ ≤ (C₀ ^ (2 ^ N)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_N 2
    _ = C₀ ^ (2 ^ (N + 1)) := by rw [← pow_mul, pow_succ]

/-! ### Section 2: Polynomial Lower Bound from a Single Automorphism -/

private lemma norm_reproducingKernel_ofReal_mono {β : ℕ → ℝ} [IsDiscWeight β] {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (hxy : x ≤ y) :
    ‖WeightedHardySpace.reproducingKernel β
        (by simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1] using hx.2 :
          (x : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ ≤
      ‖WeightedHardySpace.reproducingKernel β
        (by simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy.1] using hy.2 :
          (y : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ := by
  have hx_norm : ‖(x : ℂ)‖ ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hx.1] using hx
  have hy_norm : ‖(y : ℂ)‖ ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hy.1] using hy
  rw [WeightedHardySpace.norm_reproducingKernel, WeightedHardySpace.norm_reproducingKernel]
  refine Real.sqrt_le_sqrt ((IsDiscWeight.summable_pow_two_mul_div (β := β) hx_norm).tsum_le_tsum
    (fun n ↦ ?_) (IsDiscWeight.summable_pow_two_mul_div (β := β) hy_norm))
  rw [Complex.norm_real, Real.norm_of_nonneg hx.1, Complex.norm_real, Real.norm_of_nonneg hy.1]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy (2 * n)) (IsDiscWeight.nonneg n)

private lemma norm_reproducingKernel_zero_eq {β : ℕ → ℝ} [IsDiscWeight β] :
    ‖WeightedHardySpace.reproducingKernel β (mem_ball_self zero_lt_one)‖ =
      (Real.sqrt (β 0))⁻¹ := by
  rw [WeightedHardySpace.norm_reproducingKernel, tsum_eq_single 0 fun n hn ↦ by
    simp [zero_pow (by omega : 2 * n ≠ 0)]]
  simp only [norm_zero, mul_zero, pow_zero, one_div]; rw [Real.sqrt_inv]

private noncomputable def orbitMobius (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (a + orbitMobius a n) / (1 + a * orbitMobius a n)

private lemma orbitMobius_mem_Ico {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    orbitMobius a n ∈ Set.Ico (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_lt_one⟩
  | succ n ih =>
    have hden : 0 < 1 + a * orbitMobius a n := by nlinarith [ha.1, ih.1]
    exact ⟨div_nonneg (by linarith [ha.1, ih.1]) hden.le,
      (div_lt_one hden).mpr (by nlinarith [ha.2, ih.2])⟩

private lemma one_sub_orbitMobius_le {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    1 - orbitMobius a n ≤ (1 - a ^ 2) ^ n := by
  induction n with
  | zero => simp [orbitMobius]
  | succ n ih =>
    have hn := orbitMobius_mem_Ico ha n
    have hden : 0 < 1 + a * orbitMobius a n := by nlinarith [ha.1, hn.1]
    have hstep : 1 - orbitMobius a (n + 1) ≤ (1 - a ^ 2) * (1 - orbitMobius a n) := by
      rw [orbitMobius, one_sub_div hden.ne',
        show 1 + a * orbitMobius a n - (a + orbitMobius a n) =
          (1 - a) * (1 - orbitMobius a n) by ring, div_le_iff₀ hden]
      have hprod : 1 ≤ (1 + a) * (1 + a * orbitMobius a n) := by nlinarith [ha.1, hn.1]
      nlinarith [mul_nonneg (sub_pos.mpr ha.2).le (sub_pos.mpr hn.2).le]
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by nlinarith [ha.1, ha.2])).trans_eq
      (pow_succ' (1 - a ^ 2) n).symm)

private lemma tendsto_orbitMobius_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (orbitMobius a) atTop (𝓝 1) := by
  have hlim0 : Tendsto (fun n : ℕ ↦ 1 - (1 - a ^ 2) ^ n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 1 - a ^ 2) (by nlinarith [ha.1, ha.2]) (by nlinarith [ha.1, ha.2]))
  rw [sub_zero] at hlim0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim0 tendsto_const_nhds
    (fun n ↦ by linarith [one_sub_orbitMobius_le ha n])
    (fun n ↦ (orbitMobius_mem_Ico ha n).2.le)

/-- Quantitative reproducing-kernel growth bound: if `a ∈ (0, 1)` satisfies `MapsToWeightedHardy β
(discAutMap (a : ℂ))`, letting `C = ‖C_{T_a}‖` and `s = -Real.log C / Real.log (1 - a ^ 2)`, we have
`1 ≤ C`, `0 ≤ s`, `(1 - a ^ 2) ^ (-s) = C`, and for every `x ∈ [0, 1)`, `‖reproducingKernel β hx‖ ≤
C / (Real.sqrt (β 0) * (1 - x) ^ s)`. -/
theorem norm_reproducingKernel_ofReal_le_inv_one_sub_rpow {β : ℕ → ℝ} [IsDiscWeight β] {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))) :
    let ha_ball : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.1.le] using ha.2
    let C : ℝ := ‖WeightedHardySpace.compositionCLM β
      (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha_ball)) hmap‖
    let s : ℝ := -Real.log C / Real.log (1 - a ^ 2)
    1 ≤ C ∧ 0 ≤ s ∧ (1 - a ^ 2) ^ (-s) = C ∧
      ∀ (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1),
        ‖WeightedHardySpace.reproducingKernel β
          (by simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1] using hx.2 :
            (x : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ ≤ C / (Real.sqrt (β 0) * (1 - x) ^ s) := by
  intro ha_ball C s
  have hK0_lt_Ka :
      ‖WeightedHardySpace.reproducingKernel β (mem_ball_self zero_lt_one)‖ ≤
        ‖WeightedHardySpace.reproducingKernel β ha_ball‖ :=
    @norm_reproducingKernel_ofReal_mono β _ 0 a ⟨le_rfl, zero_lt_one⟩ ⟨ha.1.le, ha.2⟩ ha.1.le
  have hKa_le :
      ‖WeightedHardySpace.reproducingKernel β ha_ball‖ ≤
        C * ‖WeightedHardySpace.reproducingKernel β (mem_ball_self zero_lt_one)‖ := by
    have hcomp := WeightedHardySpace.norm_reproducingKernel_comp_le β
      (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha_ball)) hmap (mem_ball_self zero_lt_one)
    simpa [C, discAutMap_apply_zero] using hcomp
  have hC_ge1 : 1 ≤ C := (le_mul_iff_one_le_left (norm_pos_iff.mpr
    (WeightedHardySpace.reproducingKernel_ne_zero β (mem_ball_self zero_lt_one)))).mp
    (hK0_lt_Ka.trans hKa_le)
  have hq_pos : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hlogq_neg : Real.log (1 - a ^ 2) < 0 := Real.log_neg hq_pos (by nlinarith [ha.1, ha.2])
  have hs_nn : 0 ≤ s := div_nonneg_of_nonpos (neg_nonpos.mpr (Real.log_nonneg hC_ge1)) hlogq_neg.le
  have hpow_C : (1 - a ^ 2) ^ (-s) = C := by
    rw [Real.rpow_def_of_pos hq_pos, show Real.log (1 - a ^ 2) * (-s) = Real.log C by
      dsimp [s]; field_simp [hlogq_neg.ne], Real.exp_log (zero_lt_one.trans_le hC_ge1)]
  have horbit_norm : ∀ n : ℕ,
      ‖WeightedHardySpace.reproducingKernel β
          (by simpa [mem_ball_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (orbitMobius_mem_Ico ha n).1] using
              (orbitMobius_mem_Ico ha n).2 :
            (orbitMobius a n : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ ≤
        C ^ n / Real.sqrt (β 0) := fun n ↦ by
    induction n with
    | zero => simp [orbitMobius, norm_reproducingKernel_zero_eq, one_div]
    | succ n ih =>
      have hn := orbitMobius_mem_Ico ha n
      have hn_ball : (orbitMobius a n : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hn.1] using hn.2
      have hstep := WeightedHardySpace.norm_reproducingKernel_comp_le β
        (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha_ball)) hmap hn_ball
      have heq_Ta : discAutMap (a : ℂ) (orbitMobius a n : ℂ) = (orbitMobius a (n + 1) : ℂ) := by
        rw [discAutMap_def, Complex.conj_ofReal, orbitMobius]; push_cast; rfl
      have hcast :
          ‖WeightedHardySpace.reproducingKernel β
              (by simpa [mem_ball_zero_iff, Complex.norm_real,
                  Real.norm_of_nonneg (orbitMobius_mem_Ico ha (n + 1)).1] using
                  (orbitMobius_mem_Ico ha (n + 1)).2 :
                (orbitMobius a (n + 1) : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ =
            ‖WeightedHardySpace.reproducingKernel β
              ((isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha_ball)).2 hn_ball)‖ := by
        congr 2; exact heq_Ta.symm
      rw [hcast]
      exact (hstep.trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hC_ge1))).trans_eq
        (by rw [pow_succ', mul_div_assoc'])
  refine ⟨hC_ge1, hs_nn, hpow_C, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := ((tendsto_orbitMobius_one ha).eventually (lt_mem_nhds hx.2)).exists
  classical
  have hex : ∃ k : ℕ, x < orbitMobius a k := ⟨k, hk⟩
  let m : ℕ := Nat.find hex
  have hm_spec : x < orbitMobius a m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    have : x < 0 := by simpa [m, hm0, orbitMobius] using hm_spec
    linarith [hx.1]
  let N : ℕ := m - 1
  have huN_le : orbitMobius a N ≤ x := not_lt.mp (Nat.find_min hex (m := N) (by omega))
  have hx_le_ker := @norm_reproducingKernel_ofReal_mono β _ x (orbitMobius a m)
    hx (orbitMobius_mem_Ico ha m) hm_spec.le
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hCN_le : C ^ N ≤ 1 / (1 - x) ^ s := by
    have hrpow_le : (1 - x) ^ s ≤ ((1 - a ^ 2) ^ N) ^ s :=
      Real.rpow_le_rpow h1x_pos.le
        ((by linarith : 1 - x ≤ 1 - orbitMobius a N).trans (one_sub_orbitMobius_le ha N)) hs_nn
    have hqNs : ((1 - a ^ 2) ^ N) ^ s = (C⁻¹) ^ N := by
      rw [← Real.rpow_natCast (1 - a ^ 2) N, ← Real.rpow_mul hq_pos.le, mul_comm,
        Real.rpow_mul hq_pos.le, Real.rpow_natCast]
      congr 1; rw [← hpow_C, Real.rpow_neg hq_pos.le, inv_inv]
    rw [hqNs, inv_pow] at hrpow_le
    simpa [one_div] using inv_anti₀ (Real.rpow_pos_of_pos h1x_pos s) hrpow_le
  have hsqrt0 : 0 < Real.sqrt (β 0) := Real.sqrt_pos.mpr (IsDiscWeight.pos 0)
  have hm_eq : m = N + 1 := (Nat.sub_add_cancel hm_pos).symm
  have horb_bd :
      ‖WeightedHardySpace.reproducingKernel β
          (by simpa [mem_ball_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (orbitMobius_mem_Ico ha m).1] using
              (orbitMobius_mem_Ico ha m).2 :
            (orbitMobius a m : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ ≤
        C ^ (N + 1) / Real.sqrt (β 0) := by
    have hm := horbit_norm m
    rwa [← hm_eq]
  calc
    ‖WeightedHardySpace.reproducingKernel β
        (by simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1] using hx.2 :
          (x : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖
        ≤ C ^ (N + 1) / Real.sqrt (β 0) := hx_le_ker.trans horb_bd
    _ = C * C ^ N / Real.sqrt (β 0) := by rw [pow_succ']
    _ ≤ C * (1 / (1 - x) ^ s) / Real.sqrt (β 0) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCN_le (zero_le_one.trans hC_ge1))
          hsqrt0.le
    _ = C / (Real.sqrt (β 0) * (1 - x) ^ s) := by ring

/-- Slow reproducing-kernel growth necessity: if
`MapsToWeightedHardy β (discAutMap a)` holds for some nonzero `a ∈ Metric.ball (0 : ℂ) 1`, then
the reproducing kernels of `WeightedHardySpace β` satisfy `HasSlowKernelGrowth β`. -/
theorem hasSlowKernelGrowth_of_mapsToWeightedHardy_discAutMap {β : ℕ → ℝ} [IsDiscWeight β]
    {a : ℂ} (ha_ball : a ∈ Metric.ball (0 : ℂ) 1) (ha_ne : a ≠ 0)
    (hmap : MapsToWeightedHardy β (discAutMap a)) :
    HasSlowKernelGrowth β := by
  have ha_ioo : ‖a‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr ha_ne, mem_ball_zero_iff.mp ha_ball⟩
  have hmap_r := (mapsToWeightedHardy_discAutMap_iff_norm ha_ball).mp hmap
  obtain ⟨hC_ge1, _, _, hbound⟩ := norm_reproducingKernel_ofReal_le_inv_one_sub_rpow ha_ioo hmap_r
  set C : ℝ := ‖WeightedHardySpace.compositionCLM β (isDiscSelfMap_discAutMap (by
    simpa [Complex.norm_real, Real.norm_of_nonneg ha_ioo.1.le] using ha_ioo.2)) hmap_r‖
  set s : ℝ := -Real.log C / Real.log (1 - ‖a‖ ^ 2)
  have hsqrt0 : 0 < Real.sqrt (β 0) := Real.sqrt_pos.mpr (IsDiscWeight.pos 0)
  rw [hasSlowKernelGrowth_iff]
  refine ⟨C / Real.sqrt (β 0), div_pos (zero_lt_one.trans_le hC_ge1) hsqrt0, max s 1,
    lt_of_lt_of_le zero_lt_one (le_max_right s 1), fun w hw ↦ ?_⟩
  have hw_ico : ‖w‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg w, mem_ball_zero_iff.mp hw⟩
  have hker_eq :
      ‖WeightedHardySpace.reproducingKernel β hw‖ =
        ‖WeightedHardySpace.reproducingKernel β
          (by simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hw_ico.1] using
            hw_ico.2 : ((‖w‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1)‖ := by
    rw [WeightedHardySpace.norm_reproducingKernel, WeightedHardySpace.norm_reproducingKernel]
    simp [Complex.norm_real]
  have hpow_le : (1 - ‖w‖) ^ max s 1 ≤ (1 - ‖w‖) ^ s :=
    Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hw_ico.2) (by linarith [hw_ico.1])
      (le_max_left s 1)
  have hstep := (hker_eq ▸ hbound ‖w‖ hw_ico).trans_eq (by ring :
    C / (Real.sqrt (β 0) * (1 - ‖w‖) ^ s) = (C / Real.sqrt (β 0)) / (1 - ‖w‖) ^ s)
  exact hstep.trans (div_le_div_of_nonneg_left (div_pos (zero_lt_one.trans_le hC_ge1) hsqrt0).le
    (Real.rpow_pos_of_pos (sub_pos.mpr hw_ico.2) (max s 1)) hpow_le)

/-- Polynomial decay necessity: if
`MapsToWeightedHardy β (discAutMap a)` holds for some nonzero `a ∈ Metric.ball (0 : ℂ) 1`, then
`β` has polynomial decay (`HasPolynomialDecay β`). -/
theorem hasPolynomialDecay_of_mapsToWeightedHardy_discAutMap {β : ℕ → ℝ} [IsDiscWeight β]
    {a : ℂ} (ha_ball : a ∈ Metric.ball (0 : ℂ) 1) (ha_ne : a ≠ 0)
    (hmap : MapsToWeightedHardy β (discAutMap a)) :
    HasPolynomialDecay β :=
  hasPolynomialDecay_iff_hasSlowKernelGrowth.mpr
    (hasSlowKernelGrowth_of_mapsToWeightedHardy_discAutMap ha_ball ha_ne hmap)

end Papers.arxiv_2312_03482
