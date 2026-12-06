/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.LevineConcavity
public import Papers.arxiv_2303_17483.Nonuniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Levine Concavity Blow-Up and Non-Vacuity under Condition 1 (Section 4)

This module formalizes Assertion 3 (repaired with `λ > 2` and `telegraphInitialEnergy` matching the
definition of `E(t)` at `t = 0`) together with an explicit intended-domain non-vacuity witness:

* `Papers.arxiv_2303_17483.assertion3_repaired`: Levine concavity blow-up argument. Under
  Condition 1, if `2 < λ`, `z * g(z) ≤ λ * G(z)` for all `z ∈ ℝ`, and `E(0) < 0`, then the
  homogeneous mixed problem (`B = I` or `B = ∂_x`) has no global classical solution on `Q̄`.
* `Papers.arxiv_2303_17483.exists_condition1_negative_energy_witness`: concrete witness (`a = 1`,
  `g(z) = -z^3`, `λ = 4`, `φ(x) = 10 * (1 - x)^3` for `0 ≤ x ≤ 1` and `0` for `x ≥ 1`, `ψ = 0`)
  showing that all hypotheses of `assertion3_repaired` are jointly satisfiable.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  * Assertion 3 (with the required lower bound `λ > 2` and `telegraphInitialEnergy` matching
    `E(t)` at `t = 0`; see `README.md#formalization-notes` and `EnergyCounterexample.lean`):
    `assertion3_repaired`.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Concavity Blow-Up (Assertion 3, Repaired) -/

section BlowUp

/-- **Assertion 3 (repaired)** from Section 4 of Korzyuk–Rudzko (`arXiv:2303.17483`):
under Condition 1 (`F ≡ 0`, `μ ≡ 0`, `f(t, x, z) = -g(z)` with `g(0) = 0`, `g ∈ C¹(ℝ)`,
`φ, ψ ∈ C_c²([0, ∞))`), if `2 < λ` and `z * g(z) ≤ λ * G(z)` for all `z ∈ ℝ`, and the initial
energy `telegraphInitialEnergy a G φ ψ` is strictly negative, then the mixed problem (1)–(3)
(`a > 0`, `B = I` or `B = ∂_x`) does not admit a global classical solution on `Q̄`. -/
theorem assertion3_repaired {a lam : ℝ} (ha : 0 < a) (hlam : 2 < lam)
    {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ} {B : BoundaryOp}
    (hc1 : Condition1 f F φ ψ μ g)
    (hineq : ∀ z : ℝ, z * g z ≤ lam * potentialPrimitive g z)
    (hneg : telegraphInitialEnergy a (potentialPrimitive g) φ ψ < 0) :
    ¬ ∃ u : ℝ × ℝ → ℝ, IsClassicalMixedSol a f F φ ψ μ B u := by
  rintro ⟨u, hu⟩
  set E0 : ℝ := telegraphInitialEnergy a (potentialPrimitive g) φ ψ
  have hE0_pos : 0 < -E0 := neg_pos.mpr hneg
  set r : ℝ := (lam + 2) / 4
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr_eq : lam + 2 = 4 * r := by dsimp [r]; ring
  obtain ⟨Rφ, hRφ, hφ_zero⟩ := hasCompactSupportOnNonneg_iff.mp hc1.phi_compactSupport
  obtain ⟨Rψ, hRψ, hψ_zero⟩ := hasCompactSupportOnNonneg_iff.mp hc1.psi_compactSupport
  set R : ℝ := max Rφ Rψ
  have hR : 0 ≤ R := le_max_of_le_left hRφ
  set b₀ : ℝ := (lam - 2) * (-E0) / lam
  have hb₀_pos : 0 < b₀ := div_pos (mul_pos (sub_pos.mpr hlam) hE0_pos) (by linarith)
  have hb₀_eq : 4 * r * b₀ = (lam - 2) * (-E0) + 2 * b₀ := by
    have hlam0 : lam ≠ 0 := by linarith
    dsimp [b₀, r]
    field_simp [hlam0]
    ring
  set k0_val : ℝ := ∫ x in (0 : ℝ)..R, φ x ^ 2
  set kp0_half : ℝ := ∫ x in (0 : ℝ)..R, φ x * ψ x
  have hk0_nonneg : 0 ≤ k0_val := intervalIntegral.integral_nonneg hR fun _ _ ↦ sq_nonneg _
  set T₁ : ℝ := (2 * |kp0_half| + 1) / (2 * b₀) + 1
  have hT₁_pos : 0 < T₁ := by positivity
  have hm0_prime_pos : 0 < 2 * kp0_half + 2 * b₀ * T₁ := by
    have hle : -(2 * |kp0_half|) ≤ 2 * kp0_half := by linarith [neg_abs_le kp0_half]
    have hmul : 2 * |kp0_half| + 1 < 2 * b₀ * T₁ := by
      dsimp [T₁]
      have h2b0 : 0 < 2 * b₀ := by positivity
      calc
        2 * |kp0_half| + 1 < (2 * |kp0_half| + 1) + 2 * b₀ := by linarith
        _ = 2 * b₀ * ((2 * |kp0_half| + 1) / (2 * b₀) + 1) := by
          field_simp [h2b0.ne']
    linarith
  set M0_val : ℝ := k0_val + b₀ * T₁ ^ 2
  set Mp0_val : ℝ := 2 * kp0_half + 2 * b₀ * T₁
  have hM0_pos : 0 < M0_val := by positivity
  set tStar : ℝ := M0_val / ((r - 1) * Mp0_val)
  have htStar_pos : 0 < tStar := div_pos hM0_pos (mul_pos (sub_pos.mpr hr1) hm0_prime_pos)
  set T₀ : ℝ := tStar + 1
  have hT₀ : 0 < T₀ := by positivity
  have htStar_lt : tStar < T₀ := by dsimp [T₀]; linarith
  have hvan : ∀ t ≥ 0, ∀ x ≥ R + a * t, u (t, x) = 0 :=
    eq_zero_of_isClassicalMixedSol_ge_add_mul ha hc1 hu hR
      (fun x hx ↦ hφ_zero x ((le_max_left _ _).trans hx))
      (fun x hx ↦ hψ_zero x ((le_max_right _ _).trans hx))
  have hE_cons : ∀ t ≥ 0, telegraphEnergy a (potentialPrimitive g) u t = E0 :=
    telegraphEnergy_eq_initial ha hc1 hu
  set X : ℝ := R + a * T₀ + 1
  have hRX : R < X := by dsimp [X]; nlinarith [mul_pos ha hT₀]
  have hXpos : 0 < X := hR.trans_lt hRX
  have hu_box_zero : ∀ t ∈ Set.Icc 0 T₀, ∀ x ≥ X,
      u (t, x) = 0 ∧ partialT u (t, x) = 0 ∧ partialX u (t, x) = 0 := by
    intro t ht x hx
    have hgt : R + a * t < x := by
      have : a * t ≤ a * T₀ := by nlinarith [ht.2]
      linarith
    have hux : u (t, x) = 0 := hvan t ht.1 x hgt.le
    have hpt : partialT u (t, x) = 0 := by
      have hlim : (fun s ↦ u (s, x)) =ᶠ[𝓝[Set.Ici 0] t] fun _ ↦ (0 : ℝ) := by
        have hlt : t < (x - R) / a := by rw [lt_div_iff₀ ha]; linarith
        refine mem_nhdsWithin.mpr ⟨Set.Iio ((x - R) / a), isOpen_Iio, hlt, fun s ⟨hs, hs0⟩ ↦ ?_⟩
        have hs' : R + a * s ≤ x := by
          have : s < (x - R) / a := hs
          rw [lt_div_iff₀ ha] at this
          linarith
        exact hvan s hs0 x hs'
      rw [partialT_def, hlim.derivWithin_eq hux]
      simp
    have hpx : partialX u (t, x) = 0 := by
      have hcon : (fun y ↦ u (t, y)) =ᶠ[𝓝[Set.Ici 0] x] fun _ ↦ (0 : ℝ) := by
        refine mem_nhdsWithin.mpr ⟨Set.Ioi (R + a * t), isOpen_Ioi, hgt, fun y ⟨hy, _⟩ ↦ ?_⟩
        exact hvan t ht.1 y hy.le
      rw [partialX_def, hcon.derivWithin_eq hux]
      simp
    exact ⟨hux, hpt, hpx⟩
  let k : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..X, u (t, x) ^ 2
  let kp : ℝ → ℝ := fun t ↦ 2 * ∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)
  let kpp : ℝ → ℝ := fun t ↦
    2 * ∫ x in (0 : ℝ)..X, (partialT u (t, x) ^ 2 + u (t, x) * partialTT u (t, x))
  let M : ℝ → ℝ := fun t ↦ k t + b₀ * (t + T₁) ^ 2
  let Mp : ℝ → ℝ := fun t ↦ kp t + 2 * b₀ * (t + T₁)
  let Mpp : ℝ → ℝ := fun t ↦ kpp t + 2 * b₀
  have hM_pos : ∀ t ∈ Set.Icc 0 T₀, 0 < M t := fun t ht ↦ by
    have hk : 0 ≤ k t := intervalIntegral.integral_nonneg hXpos.le fun _ _ ↦ sq_nonneg _
    have ht1 : 0 < t + T₁ := by linarith [ht.1]
    have : 0 < b₀ * (t + T₁) ^ 2 := mul_pos hb₀_pos (sq_pos_of_pos ht1)
    linarith
  have hM0_eval : M 0 = M0_val := by
    have hc_u0 : ∫ x in (0 : ℝ)..X, u (0, x) ^ 2 = k0_val := by
      have hc1' : ContinuousOn (fun x ↦ φ x ^ 2) (Set.Icc 0 X) :=
        (hc1.phi_contDiffOn.continuousOn.mono Set.Icc_subset_Ici_self).pow 2
      have hi1 : IntervalIntegrable (fun x ↦ φ x ^ 2) volume 0 R :=
        ((hc1'.mono (Set.Icc_subset_Icc le_rfl hRX.le)).mono
          (by rw [Set.uIcc_of_le hR])).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x ↦ φ x ^ 2) volume R X :=
        ((hc1'.mono (Set.Icc_subset_Icc hR le_rfl)).mono
          (by rw [Set.uIcc_of_le hRX.le])).intervalIntegrable
      have hcon : ∫ x in (0 : ℝ)..X, u (0, x) ^ 2 = ∫ x in (0 : ℝ)..X, φ x ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hXpos.le] at hx
        rw [hu.initial_val hx.1]
      have hzero : ∫ x in R..X, φ x ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le hRX.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [hφ_zero x ((le_max_left Rφ Rψ).trans hx.1.le), zero_pow (by norm_num)]
      rw [hcon, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hzero, add_zero]
    dsimp [M, k, M0_val]
    rw [zero_add, hc_u0]
  have hMp0_eval : Mp 0 = Mp0_val := by
    have hc_kp0 : ∫ x in (0 : ℝ)..X, u (0, x) * partialT u (0, x) = kp0_half := by
      have hc1' : ContinuousOn (fun x ↦ φ x * ψ x) (Set.Icc 0 X) :=
        (hc1.phi_contDiffOn.continuousOn.mono Set.Icc_subset_Ici_self).mul
          (hc1.psi_contDiffOn.continuousOn.mono Set.Icc_subset_Ici_self)
      have hi1 : IntervalIntegrable (fun x ↦ φ x * ψ x) volume 0 R :=
        ((hc1'.mono (Set.Icc_subset_Icc le_rfl hRX.le)).mono
          (by rw [Set.uIcc_of_le hR])).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x ↦ φ x * ψ x) volume R X :=
        ((hc1'.mono (Set.Icc_subset_Icc hR le_rfl)).mono
          (by rw [Set.uIcc_of_le hRX.le])).intervalIntegrable
      have hcon : ∫ x in (0 : ℝ)..X, u (0, x) * partialT u (0, x) =
          ∫ x in (0 : ℝ)..X, φ x * ψ x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hXpos.le] at hx
        rw [hu.initial_val hx.1, hu.initial_deriv hx.1]
      have hzero : ∫ x in R..X, φ x * ψ x = 0 := by
        rw [intervalIntegral.integral_of_le hRX.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [hφ_zero x ((le_max_left Rφ Rψ).trans hx.1.le), zero_mul]
      rw [hcon, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hzero, add_zero]
    dsimp [Mp, kp, Mp0_val]
    rw [zero_add, hc_kp0]
  have h2u : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u closedQuadrant := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hu.contDiffOn
  have hpt1_quad : ContDiffOn ℝ 1 (partialT u) closedQuadrant := contDiffOn_partialT h2u
  have hpx1_quad : ContDiffOn ℝ 1 (partialX u) closedQuadrant := contDiffOn_partialX h2u
  have hptt_cont : ContinuousOn (partialTT u) closedQuadrant := continuousOn_partialTT hu.contDiffOn
  have hk_cont : ContinuousOn k (Set.Icc 0 T₀) :=
    continuousOn_intervalIntegral_moving hT₀.le hXpos.le
      ((hu.contDiffOn.continuousOn.pow 2).mono
        (by
          rw [closedQuadrant_def]
          exact Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
      continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, hXpos.le⟩) (fun _ _ ↦ ⟨hXpos.le, le_rfl⟩)
  have hkp_cont : ContinuousOn kp (Set.Icc 0 T₀) :=
    continuousOn_const.mul (continuousOn_intervalIntegral_moving hT₀.le hXpos.le
      ((hu.contDiffOn.continuousOn.mul hpt1_quad.continuousOn).mono
        (by
          rw [closedQuadrant_def]
          exact Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
      continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, hXpos.le⟩) (fun _ _ ↦ ⟨hXpos.le, le_rfl⟩))
  have hM_cont : ContinuousOn M (Set.Icc 0 T₀) :=
    hk_cont.add (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).pow 2))
  have hMp_cont : ContinuousOn Mp (Set.Icc 0 T₀) :=
    hkp_cont.add (continuousOn_const.mul (continuousOn_id.add continuousOn_const))
  have hM_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt M (Mp t) t := by
    intro t ht
    have hd_k : HasDerivAt k (kp t) t := by
      have hd := hasDerivAt_integral_zero_of_contDiffOn
        (K := fun p : ℝ × ℝ ↦ u p ^ 2)
        (dK := fun p : ℝ × ℝ ↦ 2 * (u p * partialT u p)) hXpos ht
        (hu.contDiffOn.continuousOn.pow 2)
        (continuousOn_const.mul (hu.contDiffOn.continuousOn.mul hpt1_quad.continuousOn))
        fun s hs x hx ↦ by
          have hdt := hasDerivAt_t_of_contDiffOn hu.contDiffOn hs.1 hx.1
          convert hdt.pow 2 using 1
          ring
      have hcongr_val : ∫ x in (0 : ℝ)..X, 2 * (u (t, x) * partialT u (t, x)) = kp t := by
        dsimp [kp]
        rw [intervalIntegral.integral_const_mul]
      exact hcongr_val ▸ hd
    have hd_b : HasDerivAt (fun s ↦ b₀ * (s + T₁) ^ 2) (2 * b₀ * (t + T₁)) t := by
      have h1 : HasDerivAt (fun s ↦ s + T₁) 1 t := (hasDerivAt_id t).add_const T₁
      convert (h1.pow 2).const_mul b₀ using 1
      ring
    exact hd_k.add hd_b
  have hMp_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt Mp (Mpp t) t := by
    intro t ht
    have hd_kp : HasDerivAt kp (kpp t) t := by
      have hd := hasDerivAt_integral_zero_of_contDiffOn
        (K := fun p : ℝ × ℝ ↦ u p * partialT u p)
        (dK := fun p : ℝ × ℝ ↦ partialT u p ^ 2 + u p * partialTT u p) hXpos ht
        (hu.contDiffOn.continuousOn.mul hpt1_quad.continuousOn)
        ((hpt1_quad.continuousOn.pow 2).add (hu.contDiffOn.continuousOn.mul hptt_cont))
        fun s hs x hx ↦ by
          have hd1 := hasDerivAt_t_of_contDiffOn hu.contDiffOn hs.1 hx.1
          have hd2 := hasDerivAt_partialT_t hu.contDiffOn hs.1 hx.1
          convert hd1.mul hd2 using 1
          ring
      exact hd.const_mul 2
    have hd_b : HasDerivAt (fun s ↦ 2 * b₀ * (s + T₁)) (2 * b₀) t := by
      simpa using ((hasDerivAt_id t).add_const T₁).const_mul (2 * b₀)
    exact hd_kp.add hd_b
  have hkpp_ineq : ∀ t ∈ Set.Ioo 0 T₀,
      4 * r * ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀) ≤ Mpp t := by
    intro t ht
    have hE_t : telegraphEnergy a (potentialPrimitive g) u t = E0 := hE_cons t ht.1.le
    let KE : ℝ × ℝ → ℝ := fun p ↦
      1 / 2 * (partialT u p ^ 2 + a ^ 2 * partialX u p ^ 2) + potentialPrimitive g (u p)
    have hKE_cont : ContinuousOn (fun x ↦ KE (t, x)) (Set.Icc 0 X) := by
      have hg_cont : Continuous g := hc1.g_contDiff.continuous
      have hG_cont : Continuous (potentialPrimitive g) :=
        continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_potentialPrimitive hg_cont z).continuousAt
      refine ((continuousOn_const.mul
        (((hpt1_quad.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ Set.Icc 0 X) ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩).pow 2).add
          (continuousOn_const.mul ((hpx1_quad.continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn
            fun x (hx : x ∈ Set.Icc 0 X) ↦
              mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩).pow 2))))).add ?_
      exact hG_cont.continuousOn.comp
        (hu.contDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ Set.Icc 0 X) ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩)
        (fun _ _ ↦ mem_univ _)
    have hE_trunc : E0 = ∫ x in (0 : ℝ)..X, KE (t, x) := by
      rw [← hE_t, telegraphEnergy_def]
      exact integrableOn_truncated_of_eq_zero hXpos.le hKE_cont fun x hx ↦ by
        obtain ⟨hux, hptx, hpxx⟩ := hu_box_zero t ⟨ht.1.le, ht.2.le⟩ x hx
        show 1 / 2 * (partialT u (t, x) ^ 2 + a ^ 2 * partialX u (t, x) ^ 2) +
            potentialPrimitive g (u (t, x)) = 0
        simp [hux, hptx, hpxx]
    have hbd0 : u (t, 0) * partialX u (t, 0) = 0 := by
      cases B with
      | dirichlet =>
        have hb := hu.boundary ht.1.le
        rw [BoundaryOp.apply_dirichlet] at hb
        rw [hb, hc1.mu_eq_zero ht.1.le, zero_mul]
      | neumann =>
        have hb := hu.boundary ht.1.le
        rw [BoundaryOp.apply_neumann] at hb
        rw [hb, hc1.mu_eq_zero ht.1.le, mul_zero]
    have hibp := integral_sq_partialX_eq_neg_integral_mul_partialXX hXpos ht.1 hu.contDiffOn
      (hu_box_zero t ⟨ht.1.le, ht.2.le⟩ X le_rfl).1 hbd0
    have hpde_eq : ∀ x ∈ Set.Icc 0 X,
        u (t, x) * partialTT u (t, x) =
          a ^ 2 * (u (t, x) * partialXX u (t, x)) - u (t, x) * g (u (t, x)) := by
      intro x hx
      have hpde_quad : ∀ y ≥ 0,
          partialTT u (t, y) - a ^ 2 * partialXX u (t, y) + g (u (t, y)) = 0 := by
        intro y hy
        rcases eq_or_lt_of_le hy with rfl | hypos
        · have hy_tend : Tendsto (fun s : ℝ ↦ (t, s)) (𝓝[>] (0 : ℝ))
              (𝓝[closedQuadrant] (t, (0 : ℝ))) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds,
                by filter_upwards [self_mem_nhdsWithin] with s hs
                   exact mem_closedQuadrant.mpr ⟨ht.1.le, hs.le⟩⟩
          have h1 : Tendsto (fun s ↦ partialTT u (t, s)) (𝓝[>] (0 : ℝ))
              (𝓝 (partialTT u (t, 0))) :=
            (hptt_cont.continuousWithinAt (mem_closedQuadrant.mpr ⟨ht.1.le, le_rfl⟩)).tendsto.comp
              hy_tend
          have h2 : Tendsto (fun s ↦ partialXX u (t, s)) (𝓝[>] (0 : ℝ))
              (𝓝 (partialXX u (t, 0))) :=
            ((continuousOn_partialXX hu.contDiffOn).continuousWithinAt
              (mem_closedQuadrant.mpr ⟨ht.1.le, le_rfl⟩)).tendsto.comp hy_tend
          have h3 : Tendsto (fun s ↦ g (u (t, s))) (𝓝[>] (0 : ℝ)) (𝓝 (g (u (t, 0)))) :=
            ((hc1.g_contDiff.continuous.comp_continuousOn
              hu.contDiffOn.continuousOn).continuousWithinAt
              (mem_closedQuadrant.mpr ⟨ht.1.le, le_rfl⟩)).tendsto.comp hy_tend
          have h2a : Tendsto (fun s ↦ a ^ 2 * partialXX u (t, s)) (𝓝[>] (0 : ℝ))
              (𝓝 (a ^ 2 * partialXX u (t, 0))) :=
            (tendsto_const_nhds (x := a ^ 2)).mul h2
          have hlim := (h1.sub h2a).add h3
          have hev : (fun s : ℝ ↦
              partialTT u (t, s) - a ^ 2 * partialXX u (t, s) + g (u (t, s))) =ᶠ[𝓝[>] (0 : ℝ)]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hpde := hu.pde ht.1 hs
            rw [hc1.f_eq (mem_closedQuadrant.mpr ⟨ht.1.le, hs.le⟩),
              hc1.F_eq_zero (mem_closedQuadrant.mpr ⟨ht.1.le, hs.le⟩)] at hpde
            linarith
          exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
        · have hpde := hu.pde ht.1 hypos
          rw [hc1.f_eq (mem_closedQuadrant.mpr ⟨ht.1.le, hypos.le⟩),
            hc1.F_eq_zero (mem_closedQuadrant.mpr ⟨ht.1.le, hypos.le⟩)] at hpde
          linarith
      have h0 := hpde_quad x hx.1
      have : partialTT u (t, x) = a ^ 2 * partialXX u (t, x) - g (u (t, x)) := by linarith
      rw [this]
      ring
    have hu_cont : ContinuousOn (fun x ↦ u (t, x)) (Set.Icc 0 X) :=
      hu.contDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hpt_cont : ContinuousOn (fun x ↦ partialT u (t, x)) (Set.Icc 0 X) :=
      hpt1_quad.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hpx_cont : ContinuousOn (fun x ↦ partialX u (t, x)) (Set.Icc 0 X) :=
      hpx1_quad.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hpxx_cont : ContinuousOn (fun x ↦ partialXX u (t, x)) (Set.Icc 0 X) :=
      (continuousOn_partialXX hu.contDiffOn).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hptt_x_cont : ContinuousOn (fun x ↦ partialTT u (t, x)) (Set.Icc 0 X) :=
      hptt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hg_x_cont : ContinuousOn (fun x ↦ g (u (t, x))) (Set.Icc 0 X) :=
      hc1.g_contDiff.continuous.comp_continuousOn hu_cont
    have hG_x_cont : ContinuousOn (fun x ↦ potentialPrimitive g (u (t, x))) (Set.Icc 0 X) :=
      (continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_potentialPrimitive hc1.g_contDiff.continuous z).continuousAt).comp_continuousOn
        hu_cont
    have hint_pt2 : IntervalIntegrable (fun x ↦ partialT u (t, x) ^ 2) volume 0 X :=
      (hpt_cont.pow 2).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
    have hint_px2 : IntervalIntegrable (fun x ↦ partialX u (t, x) ^ 2) volume 0 X :=
      (hpx_cont.pow 2).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
    have hint_G : IntervalIntegrable (fun x ↦ potentialPrimitive g (u (t, x))) volume 0 X :=
      hG_x_cont.mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
    have hint_upxx : IntervalIntegrable (fun x ↦ u (t, x) * partialXX u (t, x)) volume 0 X :=
      (hu_cont.mul hpxx_cont).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
    have hint_ug : IntervalIntegrable (fun x ↦ u (t, x) * g (u (t, x))) volume 0 X :=
      (hu_cont.mul hg_x_cont).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
    have hint_uptt : IntervalIntegrable (fun x ↦ u (t, x) * partialTT u (t, x)) volume 0 X :=
      (hu_cont.mul hptt_x_cont).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
    have h_ug_le : ∫ x in (0 : ℝ)..X, u (t, x) * g (u (t, x)) ≤
        lam * ∫ x in (0 : ℝ)..X, potentialPrimitive g (u (t, x)) := by
      have hm := intervalIntegral.integral_mono_on hXpos.le hint_ug (hint_G.const_mul lam)
        fun x _ ↦ hineq (u (t, x))
      simpa [intervalIntegral.integral_const_mul] using hm
    have hE_expand : E0 =
        1 / 2 * (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) +
          a ^ 2 / 2 * (∫ x in (0 : ℝ)..X, partialX u (t, x) ^ 2) +
          ∫ x in (0 : ℝ)..X, potentialPrimitive g (u (t, x)) := by
      rw [hE_trunc]
      have hcon : ∫ x in (0 : ℝ)..X, KE (t, x) =
          ∫ x in (0 : ℝ)..X,
            (1 / 2 * partialT u (t, x) ^ 2 + a ^ 2 / 2 * partialX u (t, x) ^ 2 +
              potentialPrimitive g (u (t, x))) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [KE]
        ring
      rw [hcon, intervalIntegral.integral_add
        ((hint_pt2.const_mul (1 / 2)).add (hint_px2.const_mul (a ^ 2 / 2))) hint_G,
        intervalIntegral.integral_add (hint_pt2.const_mul (1 / 2)) (hint_px2.const_mul (a ^ 2 / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h_upde : ∫ x in (0 : ℝ)..X, u (t, x) * partialTT u (t, x) =
        -(a ^ 2 * ∫ x in (0 : ℝ)..X, partialX u (t, x) ^ 2) -
          ∫ x in (0 : ℝ)..X, u (t, x) * g (u (t, x)) := by
      have hcon : Set.EqOn (fun x ↦ u (t, x) * partialTT u (t, x))
          (fun x ↦ a ^ 2 * (u (t, x) * partialXX u (t, x)) - u (t, x) * g (u (t, x)))
          (Set.uIcc 0 X) := by
        intro x hx
        rw [Set.uIcc_of_le hXpos.le] at hx
        exact hpde_eq x hx
      rw [intervalIntegral.integral_congr hcon,
        intervalIntegral.integral_sub (hint_upxx.const_mul (a ^ 2)) hint_ug,
        intervalIntegral.integral_const_mul, hibp]
      ring
    have hkpp_eq : kpp t =
        2 * ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) -
          a ^ 2 * (∫ x in (0 : ℝ)..X, partialX u (t, x) ^ 2) -
          ∫ x in (0 : ℝ)..X, u (t, x) * g (u (t, x))) := by
      dsimp [kpp]
      rw [intervalIntegral.integral_add hint_pt2 hint_uptt, h_upde]
      ring
    have ha_px2_nonneg : 0 ≤ a ^ 2 * ∫ x in (0 : ℝ)..X, partialX u (t, x) ^ 2 :=
      mul_nonneg (sq_nonneg a) (intervalIntegral.integral_nonneg hXpos.le fun _ _ ↦ sq_nonneg _)
    have hkpp_lower :
        (lam + 2) * (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + (lam - 2) * (-E0) ≤ kpp t := by
      nlinarith [h_ug_le, hE_expand, hkpp_eq, ha_px2_nonneg]
    have hMpp_lower : 4 * r * (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) +
        (lam - 2) * (-E0) + 2 * b₀ ≤ Mpp t := by
      dsimp [Mpp]
      rw [← hr_eq]
      linarith [hkpp_lower]
    have h_eq_rhs :
        4 * r * ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀) =
          4 * r * (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + ((lam - 2) * (-E0) + 2 * b₀) := by
      rw [← hb₀_eq]
      ring
    linarith [hMpp_lower, h_eq_rhs]
  have hlevine : ∀ t ∈ Set.Ioo 0 T₀, r * Mp t ^ 2 ≤ M t * Mpp t := by
    intro t ht
    have hu_cont : ContinuousOn (fun x ↦ u (t, x)) (Set.Icc 0 X) :=
      hu.contDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hpt_cont : ContinuousOn (fun x ↦ partialT u (t, x)) (Set.Icc 0 X) :=
      hpt1_quad.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hx.1⟩
    have hcs :
        ((∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)) + b₀ * (t + T₁)) ^ 2 ≤
          M t * ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀) := by
      have hi_u2 : IntervalIntegrable (fun x ↦ u (t, x) ^ 2) volume 0 X :=
        (hu_cont.pow 2).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
      have hi_upt : IntervalIntegrable (fun x ↦ u (t, x) * partialT u (t, x)) volume 0 X :=
        (hu_cont.mul hpt_cont).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
      have hi_pt2 : IntervalIntegrable (fun x ↦ partialT u (t, x) ^ 2) volume 0 X :=
        (hpt_cont.pow 2).mono (by rw [Set.uIcc_of_le hXpos.le]) |>.intervalIntegrable
      have hquad : ∀ α : ℝ,
          0 ≤ ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀) * α ^ 2 +
            2 * ((∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)) + b₀ * (t + T₁)) * α +
            M t := by
        intro α
        have h_int_sq :
            0 ≤ ∫ x in (0 : ℝ)..X, (partialT u (t, x) * α + u (t, x)) ^ 2 :=
          intervalIntegral.integral_nonneg hXpos.le fun _ _ ↦ sq_nonneg _
        have h_exp :
            (∫ x in (0 : ℝ)..X, (partialT u (t, x) * α + u (t, x)) ^ 2) =
              (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) * α ^ 2 +
                2 * (∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)) * α + k t := by
          have hcon : ∫ x in (0 : ℝ)..X, (partialT u (t, x) * α + u (t, x)) ^ 2 =
              ∫ x in (0 : ℝ)..X,
                (α ^ 2 * partialT u (t, x) ^ 2 + 2 * α * (u (t, x) * partialT u (t, x)) +
                  u (t, x) ^ 2) := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            ring
          rw [hcon, intervalIntegral.integral_add
            ((hi_pt2.const_mul (α ^ 2)).add (hi_upt.const_mul (2 * α))) hi_u2,
            intervalIntegral.integral_add (hi_pt2.const_mul (α ^ 2)) (hi_upt.const_mul (2 * α)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          dsimp [k]
          ring
        have h_tail : 0 ≤ b₀ * (α + (t + T₁)) ^ 2 := mul_nonneg hb₀_pos.le (sq_nonneg _)
        dsimp [M]
        nlinarith [h_int_sq, h_exp, h_tail]
      have hB_pos : 0 < (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀ :=
        add_pos_of_nonneg_of_pos
          (intervalIntegral.integral_nonneg hXpos.le fun _ _ ↦ sq_nonneg _) hb₀_pos
      set A := (∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀
      set B := (∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)) + b₀ * (t + T₁)
      have hmin := hquad (-B / A)
      have hA_ne : A ≠ 0 := hB_pos.ne'
      have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + M t = M t - B ^ 2 / A := by
        field_simp [hA_ne]
        ring
      rw [hcalc] at hmin
      have hdiv : B ^ 2 / A ≤ M t := by linarith
      exact (div_le_iff₀ hB_pos).mp hdiv
    have hMp_eq :
        Mp t = 2 * ((∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)) + b₀ * (t + T₁)) := by
      dsimp [Mp, kp]
      ring
    have hM_nonneg : 0 ≤ M t := (hM_pos t ⟨ht.1.le, ht.2.le⟩).le
    have hk_le := hkpp_ineq t ht
    calc
      r * Mp t ^ 2
          = 4 * r * ((∫ x in (0 : ℝ)..X, u (t, x) * partialT u (t, x)) + b₀ * (t + T₁)) ^ 2 := by
        rw [hMp_eq]
        ring
      _ ≤ 4 * r * (M t * ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀)) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      _ = M t * (4 * r * ((∫ x in (0 : ℝ)..X, partialT u (t, x) ^ 2) + b₀)) := by ring
      _ ≤ M t * Mpp t := mul_le_mul_of_nonneg_left hk_le hM_nonneg
  exact levine_concavity_contradiction hr1 (by rw [hM0_eval]; exact hM0_pos)
    (by rw [hMp0_eval]; exact hm0_prime_pos) (by rw [hM0_eval, hMp0_eval]; exact htStar_lt)
    hM_pos hM_cont hMp_cont hM_deriv hMp_deriv hlevine

end BlowUp

/-! ### 2. Concrete Non-Vacuity Witness (Intended Domain) -/

section NonVacuity

/-- Explicit non-vacuity witness for `assertion3_repaired`:
taking `a = 1`, `g(z) = -z^3`, `λ = 4` (`> 2`), `ψ = 0`, `μ = 0`, `F = 0`, `B = .dirichlet`, and
`φ(x) = 10 * (1 - x)^3` for `x ≤ 1` (`0` for `x ≥ 1`), all hypotheses of `assertion3_repaired`
(`a > 0`, `λ > 2`, `Condition1`, `z g(z) ≤ λ G(z)`, and `E(0) < 0`) hold jointly. -/
theorem exists_condition1_negative_energy_witness :
    ∃ (a lam : ℝ) (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ) (φ ψ μ g : ℝ → ℝ) (B : BoundaryOp),
      0 < a ∧ 2 < lam ∧ Condition1 f F φ ψ μ g ∧
        (∀ z : ℝ, z * g z ≤ lam * potentialPrimitive g z) ∧
        telegraphInitialEnergy a (potentialPrimitive g) φ ψ < 0 ∧
        (¬ ∃ u : ℝ × ℝ → ℝ, IsClassicalMixedSol a f F φ ψ μ B u) := by
  let a : ℝ := 1
  let lam : ℝ := 4
  let g : ℝ → ℝ := fun z ↦ -(z ^ 3)
  let f : ℝ × ℝ → ℝ → ℝ := fun _ z ↦ -g z
  let F : ℝ × ℝ → ℝ := 0
  let μ : ℝ → ℝ := 0
  let ψ : ℝ → ℝ := 0
  let φ : ℝ → ℝ := fun x ↦ gluedPower 10 3 (-1) (-x)
  have hc1 : Condition1 f F φ ψ μ g := by
    rw [condition1_iff]
    have hφ_cd : ContDiff ℝ 2 φ :=
      (contDiff_two_gluedPower (c := 10) (s := -1) (p := 3) (by norm_num)).comp contDiff_neg
    have hφ_supp : HasCompactSupportOnNonneg φ := by
      rw [hasCompactSupportOnNonneg_iff]
      refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
      rcases eq_or_lt_of_le hx with rfl | hgt
      · simp [φ]
      · simp [φ, gluedPower_of_lt (show -x < -1 by linarith)]
    have hg_cd : ContDiff ℝ 1 g := by
      change ContDiff ℝ 1 (fun z : ℝ ↦ -(z ^ 3))
      fun_prop
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, by simp [g], hg_cd,
      hφ_cd.contDiffOn, hφ_supp, contDiffOn_const, ?_⟩
    rw [hasCompactSupportOnNonneg_iff]
    exact ⟨0, le_rfl, fun _ _ ↦ rfl⟩
  have hineq : ∀ z : ℝ, z * g z ≤ lam * potentialPrimitive g z := by
    intro z
    have hG_eq : potentialPrimitive g z = -(z ^ 4 / 4) := by
      have hderiv : ∀ ξ ∈ Set.uIcc 0 z, HasDerivAt (fun w : ℝ ↦ -(w ^ 4 / 4)) (g ξ) ξ := by
        intro ξ _
        convert ((hasDerivAt_pow 4 ξ).div_const 4).neg using 1
        dsimp [g]
        ring
      have hg_cd : ContDiff ℝ 1 g := by
        change ContDiff ℝ 1 (fun z : ℝ ↦ -(z ^ 3))
        fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hg_cd.continuous.intervalIntegrable 0 z)
      rw [potentialPrimitive_def, hftc]
      ring
    rw [hG_eq]
    dsimp [g, lam]
    linarith
  have hneg : telegraphInitialEnergy a (potentialPrimitive g) φ ψ < 0 := by
    have hG_eq : ∀ z : ℝ, potentialPrimitive g z = -(z ^ 4 / 4) := by
      intro z
      have hderiv : ∀ ξ ∈ Set.uIcc 0 z, HasDerivAt (fun w : ℝ ↦ -(w ^ 4 / 4)) (g ξ) ξ := by
        intro ξ _
        convert ((hasDerivAt_pow 4 ξ).div_const 4).neg using 1
        dsimp [g]
        ring
      have hg_cd : ContDiff ℝ 1 g := by
        change ContDiff ℝ 1 (fun z : ℝ ↦ -(z ^ 3))
        fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hg_cd.continuous.intervalIntegrable 0 z)
      rw [potentialPrimitive_def, hftc]
      ring
    have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (-gluedPower 30 2 (-1) (-x)) x := by
      intro x
      have hd := (hasDerivAt_gluedPower (c := 10) (p := 3) (s := -1) (t := -x)
        (by norm_num)).comp x (hasDerivAt_neg x)
      have hval : gluedPower (10 * 3) (3 - 1) (-1) (-x) * -1 = -gluedPower 30 2 (-1) (-x) := by
        norm_num
      exact hval ▸ hd
    have hpow_rpow2 : ∀ u : ℝ, 0 ≤ u → u ^ (2 : ℝ) = u ^ 2 := fun u _ ↦ Real.rpow_two u
    have hpow_rpow3 : ∀ u : ℝ, 0 ≤ u → u ^ (3 : ℝ) = u ^ 3 := fun u _ ↦ by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hφ'_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        derivWithin φ (Set.Ici 0) x = -30 * (1 - x) ^ 2 := by
      intro x hx
      rw [(hφ_deriv x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x hx.1)]
      rw [gluedPower_of_le (show (-1 : ℝ) ≤ -x by linarith [hx.2])]
      have hsub : -x - (-1 : ℝ) = 1 - x := by ring
      rw [hsub, hpow_rpow2 _ (sub_nonneg.mpr hx.2)]
      ring
    have hφ_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = 10 * (1 - x) ^ 3 := by
      intro x hx
      dsimp [φ]
      rw [gluedPower_of_le (show (-1 : ℝ) ≤ -x by linarith [hx.2])]
      have hsub : -x - (-1 : ℝ) = 1 - x := by ring
      rw [hsub, hpow_rpow3 _ (sub_nonneg.mpr hx.2)]
    have h_zero_gt : ∀ x ≥ (1 : ℝ),
        1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici 0) x ^ 2) +
          potentialPrimitive g (φ x) = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        rcases eq_or_lt_of_le hx with rfl | hgt
        · simp [φ]
        · simp [φ, gluedPower_of_lt (show -x < -1 by linarith)]
      have hφ'x : derivWithin φ (Set.Ici 0) x = 0 := by
        rw [(hφ_deriv x).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Ici 0) x (zero_le_one.trans hx))]
        rcases eq_or_lt_of_le hx with rfl | hgt
        · simp
        · simp [gluedPower_of_lt (show -x < -1 by linarith)]
      rw [hφx, hφ'x, hG_eq 0]
      simp [ψ]
    have h_on_01 : ContinuousOn
        (fun x ↦ 1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici 0) x ^ 2) +
          potentialPrimitive g (φ x)) (Set.Icc 0 1) := by
      have h_eq :
          ContinuousOn (fun x : ℝ ↦ 450 * (1 - x) ^ 4 - 2500 * (1 - x) ^ 12) (Set.Icc 0 1) := by
        fun_prop
      refine h_eq.congr fun x hx ↦ ?_
      rw [hφ_on_Icc x hx, hφ'_on_Icc x hx, hG_eq]
      dsimp [a, ψ]
      ring
    rw [telegraphInitialEnergy_def, integrableOn_truncated_of_eq_zero zero_le_one h_on_01 h_zero_gt]
    have h_val : ∫ x in (0 : ℝ)..1,
        (1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici 0) x ^ 2) +
          potentialPrimitive g (φ x)) =
        ∫ x in (0 : ℝ)..1, (450 * (1 - x) ^ 4 - 2500 * (1 - x) ^ 12) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [hφ_on_Icc x hx, hφ'_on_Icc x hx, hG_eq]
      dsimp [a, ψ]
      ring
    rw [h_val]
    have h_antideriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -90 * (1 - t) ^ 5 + (2500 / 13 : ℝ) * (1 - t) ^ 13)
          (450 * (1 - x) ^ 4 - 2500 * (1 - x) ^ 12) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 5) (5 * (1 - x) ^ 4 * (-1)) x := by
        convert hsub.pow 5 using 1
      have h2' : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 13) (13 * (1 - x) ^ 12 * (-1)) x := by
        convert hsub.pow 13 using 1
      have hcomb := (h1.const_mul (-90 : ℝ)).add (h2'.const_mul (2500 / 13 : ℝ))
      convert hcomb using 1
      ring
    have hint_poly : IntervalIntegrable
        (fun x : ℝ ↦ 450 * (1 - x) ^ 4 - 2500 * (1 - x) ^ 12) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        450 * (1 - x) ^ 4 - 2500 * (1 - x) ^ 12).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_antideriv hint_poly]
    norm_num
  exact ⟨a, lam, f, F, φ, ψ, μ, g, .dirichlet, one_pos, by norm_num, hc1, hineq, hneg,
    assertion3_repaired (B := .dirichlet) one_pos (by norm_num) hc1 hineq hneg⟩

end NonVacuity

end Papers.arxiv_2303_17483
