/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cylindrical and Toroidal Bessel–Fourier Eigenmodes and Bessel Zero Asymptotics

This module formalizes the 3D cylindrical and periodic-torus domains, smooth Bessel–Fourier
Laplacian eigenmodes in `L²`, and Bessel zero order/index asymptotics for Section 4 of S. V.
Talalov, *The quantum vortices dynamics: spatio-temporal scale hierarchy and origin of turbulence*
(`arXiv:2309.01085`, `Talalov_oct24.tex`, lines 575–635), together
with formal disproofs and sharp repairs for **Erratum 6** and **Erratum 8**:

1. **Bessel zero order monotonicity, ground-zero bounds, Watson's ratio limit, and Erratum 8**:
   strict order monotonicity `besselJNatZero_strictMono_left`, global minimum
   `besselJNatZero_zero_one_le`, excited lower bound `besselJNatZero_one_one_le_of_ne`, ground-zero
   enclosure `2 < j_{0, 1} < 5 / 2` (`j_{0, 1}^2 < 8`), strict order lower bound
   `(ℓ : ℝ) < j_{ℓ, k}`, **Watson's large-order ratio limit** `j_{ℓ, k} / ℓ → 1`
   (`tendsto_besselJNatZero_div_order`), and **Erratum 8** disproofs on `paperBesselApprox`.
2. **3D cylindrical and periodic-torus domains, Bessel–Fourier eigenmodes in `L²`, and Erratum 6**:
   open cylinder `cylinderDomain`, Hilbert spaces `PositionSpace` and `FreePositionSpace` with
   norm-contractive restriction `restrictToCylinder`, eigenvalues `cylindricalEigenSq`,
   `cylindricalEigenvalue`, and `periodicTorusEigenSq`, smooth 3D Cartesian modes
   `cylindricalDirichletMode`, `cylindricalNeumannMode`, and `periodicTorusReMode`, their 3D
   Laplacian (`Δ`) equations, boundary/periodicity laws, non-zero `L²` lifts, and **Erratum 6**
   disproofs.

## Main declarations

* `besselJNatZero_strictMono_left`, `besselJNatZero_mono_left`, `besselJNatZero_zero_one_le`,
  `besselJNatZero_one_one_le_of_ne`, `two_lt_besselJNatZero_zero_one`,
  `besselJNatZero_zero_one_lt_five_halves`, `besselJNatZero_zero_one_sq_lt_eight`,
  `natCast_lt_besselJNatZero`, `tendsto_besselJNatZero_div_order`.
* `paperBesselApprox`, `paperBesselApprox_eq_besselMcMahonApprox_add_pi`,
  `tendsto_besselJNatZero_sub_paperBesselApprox_right`,
  `not_tendsto_besselJNatZero_sub_paperBesselApprox_right_zero`,
  `tendsto_paperBesselApprox_div_order`, `not_tendsto_besselJNatZero_div_order_pi_div_two`,
  `tendsto_besselJNatZero_sub_paperBesselApprox_left`,
  `not_tendsto_besselJNatZero_sub_paperBesselApprox_left_zero`.
* `cylinderDomain`, `PositionSpace`, `FreePositionSpace`, `restrictToCylinder`,
  `norm_restrictToCylinder_le`, `cylindricalEigenSq`, `cylindricalEigenvalue`,
  `periodicTorusEigenSq`.
* `cylindricalDirichletMode`, `cylindricalNeumannMode`, `periodicTorusReMode`,
  `laplacian_cylindricalDirichletMode`, `laplacian_cylindricalNeumannMode`,
  `laplacian_periodicTorusReMode`, `cylindricalDirichletModeLp`, `cylindricalNeumannModeLp`,
  `cylindricalDirichletModeLp_ne_zero`, `cylindricalNeumannModeLp_ne_zero`.
* `eq_zero_of_periodic_axial_helmholtz_odd`, `eq_zero_of_periodic_axial_helmholtz_odd_real`,
  `cylindricalEigenSq_ground_ne_periodicTorusEigenSq`.

## Source correspondence

* `Talalov_oct24.tex`:
  - `\label{domain_V}` (lines 579–595): `cylinderDomain`, `PositionSpace`, `FreePositionSpace`,
    `restrictToCylinder`, `cylindricalEigenSq`, `cylindricalEigenvalue`, `periodicTorusEigenSq`,
    `cylindricalDirichletMode`, `cylindricalNeumannMode`, `periodicTorusReMode`,
    `cylindricalDirichletModeLp`, `cylindricalNeumannModeLp`,
    `eq_zero_of_periodic_axial_helmholtz_odd`, `cylindricalEigenSq_ground_ne_periodicTorusEigenSq`.
  - Bessel zero order monotonicity and `\label{conv_circ}` asymptotics (lines 621–635, 653–656):
    `besselJNatZero_strictMono_left`, `besselJNatZero_zero_one_le`, `natCast_lt_besselJNatZero`,
    `tendsto_besselJNatZero_div_order`, `paperBesselApprox`,
    `tendsto_besselJNatZero_sub_paperBesselApprox_right`,
    `not_tendsto_besselJNatZero_sub_paperBesselApprox_right_zero`,
    `not_tendsto_besselJNatZero_div_order_pi_div_two`,
    `tendsto_besselJNatZero_sub_paperBesselApprox_left`,
    `tendsto_cylindricalEigenvalue_div_m`, `tendsto_cylindricalEigenvalue_div_k`,
    `tendsto_cylindricalEigenvalue_div_order`.

## Formalization Notes

* **Erratum 6 (`Talalov_oct24.tex`, lines 582–595)**: Under `2π R₁`-periodic
  identification, odd `m` admits no non-trivial `C²` longitudinal eigenfunction
  (`eq_zero_of_periodic_axial_helmholtz_odd`), and for `0 < R₀ ≤ R₁` the ground cylindrical
  eigenvalue `(1 / (2 R₁))^2 + (ζ^{(0)}_1 / R₀)^2` is disjoint from the entire periodic-torus
  spectrum (`cylindricalEigenSq_ground_ne_periodicTorusEigenSq`).
* **Erratum 8 (`Talalov_oct24.tex`, line 624)**: For 1-indexed positive zeros `ζ^{(ℓ)}_k` (`k ≥ 1`),
  at fixed `ℓ` as `k → ∞`, `ζ^{(ℓ)}_k - (3π / 4 + (π / 2) ℓ + π k) → -π ≠ 0`
  (`tendsto_besselJNatZero_sub_paperBesselApprox_right`); at fixed `1 ≤ k` as `ℓ → ∞`,
  `ζ^{(ℓ)}_k / ℓ → 1 ≠ π / 2` (`tendsto_besselJNatZero_div_order`), driving
  `ζ^{(ℓ)}_k - (3π / 4 + (π / 2) ℓ + π k) → -∞`
  (`tendsto_besselJNatZero_sub_paperBesselApprox_left`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_01085

/-! ## Part 1: Bessel Zero Order Monotonicity, Watson's Ratio Limit, and Erratum 8 -/

section BesselAsymptotics

open Filter Real Set
open scoped Nat Topology Real

/-- Strict monotonicity of `ℓ ↦ Real.besselJNatZero ℓ k` for fixed `1 ≤ k`. -/
theorem besselJNatZero_strictMono_left {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun ℓ : ℕ ↦ besselJNatZero ℓ k) :=
  strictMono_nat_of_lt_succ fun ℓ ↦ (besselJNatZero_lt_succ_order_lt_succ ℓ hk).1

/-- Monotonicity of `ℓ ↦ Real.besselJNatZero ℓ k` for fixed `1 ≤ k`. -/
theorem besselJNatZero_mono_left {k : ℕ} (hk : 1 ≤ k) :
    Monotone (fun ℓ : ℕ ↦ besselJNatZero ℓ k) :=
  (besselJNatZero_strictMono_left hk).monotone

/-- Global positive minimum `j_{0, 1} ≤ j_{ℓ, k}` for all `ℓ : ℕ` and `1 ≤ k`. -/
theorem besselJNatZero_zero_one_le {ℓ k : ℕ} (hk : 1 ≤ k) :
    besselJNatZero 0 1 ≤ besselJNatZero ℓ k :=
  (besselJNatZero_mono_left le_rfl (Nat.zero_le ℓ)).trans
    ((strictMono_besselJNatZero ℓ).monotone hk)

/-- Excited-mode lower bound `j_{1, 1} ≤ j_{ℓ, k}` whenever `1 ≤ k` and `(ℓ, k) ≠ (0, 1)`. -/
theorem besselJNatZero_one_one_le_of_ne {ℓ k : ℕ} (hk : 1 ≤ k) (hne : ℓ ≠ 0 ∨ k ≠ 1) :
    besselJNatZero 1 1 ≤ besselJNatZero ℓ k := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ((besselJNatZero_lt_succ_order_lt_succ 0 le_rfl).2.le).trans
      ((strictMono_besselJNatZero 0).monotone (by omega : 2 ≤ k))
  · exact (besselJNatZero_mono_left le_rfl hℓ).trans ((strictMono_besselJNatZero ℓ).monotone hk)

/-- Lower bound `2 < j_{0, 1}` on the first positive zero of `J_0`. -/
theorem two_lt_besselJNatZero_zero_one : 2 < besselJNatZero 0 1 := by
  have h := two_mul_sqrt_lt_besselJOrderZero_one (ν := (0 : ℝ)) (by norm_num)
  have hcast := besselJOrderZero_natCast 0 1
  rw [Nat.cast_zero] at hcast; rwa [zero_add, sqrt_one, mul_one, hcast] at h

private lemma besselJ_zero_five_halves_lt_zero : besselJ 0 (5 / 2) < 0 := by
  let w : ℝ := (5 / 4 : ℝ) ^ 2
  let t : ℕ → ℝ := fun j ↦ (-w) ^ j / ((j ! : ℝ) ^ 2)
  have hsum : HasSum t (besselJ ((0 : ℕ) : ℝ) (5 / 2)) := by
    refine (hasSum_besselJ_natCast 0 (5 / 2)).congr_fun fun j ↦ ?_
    dsimp only [t, w]; simp only [add_zero]
    rw [show (5 / 2 : ℝ) / 2 = 5 / 4 by norm_num, pow_mul, ← mul_pow, sq ((j ! : ℝ))]
    congr 2; ring
  rw [Nat.cast_zero] at hsum
  have hsplit : ∑' j : ℕ, t j = (∑ j ∈ Finset.range 5, t j) + ∑' j : ℕ, t (j + 5) :=
    (hsum.summable.sum_add_tsum_nat_add 5).symm
  have hsum5 : ∑ j ∈ Finset.range 5, t j < 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp only [t, w]
    rw [show (0 : ℕ) ! = 1 from rfl, show (1 : ℕ) ! = 1 from rfl, show (2 : ℕ) ! = 2 from rfl,
      show (3 : ℕ) ! = 6 from rfl, show (4 : ℕ) ! = 24 from rfl]; norm_num
  have htail : ∑' j : ℕ, t (j + 5) ≤ 0 := by
    let u : ℕ → ℝ := fun j ↦ t (j + 5)
    have hs5 : Summable u := (summable_nat_add_iff 5).mpr hsum.summable
    have hse : Summable (fun j : ℕ ↦ u (2 * j)) :=
      hs5.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have hso : Summable (fun j : ℕ ↦ u (2 * j + 1)) := hs5.comp_injective fun _ _ h ↦ by omega
    change ∑' j : ℕ, u j ≤ 0
    rw [← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
    refine tsum_nonpos fun j ↦ ?_
    have hpair : u (2 * j) + u (2 * j + 1) =
        -(w ^ (2 * j + 5) / (((2 * j + 5) ! : ℝ) ^ 2)) * (1 - w / ((2 * (j : ℝ) + 6) ^ 2)) := by
      dsimp only [u, t]
      have hodd : (-w) ^ (2 * j + 5) = -(w ^ (2 * j + 5)) := by
        rw [show (-w) = (-1 : ℝ) * w by ring, mul_pow,
          show (-1 : ℝ) ^ (2 * j + 5) = -1 by rw [pow_add, pow_mul]; norm_num]; ring
      have heven : (-w) ^ (2 * j + 1 + 5) = w ^ (2 * j + 5) * w := by
        rw [show 2 * j + 1 + 5 = (2 * j + 5) + 1 by omega, pow_succ, hodd]; ring
      have hfac : (((2 * j + 1 + 5) ! : ℝ)) = (2 * (j : ℝ) + 6) * (((2 * j + 5) ! : ℝ)) := by
        rw [show 2 * j + 1 + 5 = (2 * j + 5) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hfne : (((2 * j + 5) ! : ℝ)) ≠ 0 := by positivity
      have h6ne : (2 * (j : ℝ) + 6) ≠ 0 := by positivity
      rw [hodd, heven, hfac]; field_simp [hfne, h6ne]; ring
    rw [hpair]
    have h1 : 0 ≤ w ^ (2 * j + 5) / (((2 * j + 5) ! : ℝ) ^ 2) := by dsimp only [w]; positivity
    have h2 : 0 ≤ 1 - w / ((2 * (j : ℝ) + 6) ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      dsimp only [w]; nlinarith [j.cast_nonneg (α := ℝ)]
    nlinarith
  rw [← hsum.tsum_eq, hsplit]; linarith

/-- Upper bound `j_{0, 1} < 5 / 2` on the first positive zero of `J_0`. -/
theorem besselJNatZero_zero_one_lt_five_halves : besselJNatZero 0 1 < 5 / 2 := by
  have hJ0 : besselJ ((0 : ℕ) : ℝ) 0 = 1 := by simp
  have hJ5 : besselJ ((0 : ℕ) : ℝ) (5 / 2) < 0 := by simpa using besselJ_zero_five_halves_lt_zero
  obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 5 / 2)
    (continuous_besselJ_natCast 0).continuousOn ⟨hJ5.le, by linarith⟩
  have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; linarith
  have hc_lt : c < 5 / 2 := lt_of_le_of_ne hc.2 fun h ↦ by subst h; linarith
  have hle : besselJNatZero 0 1 ≤ c := by
    rw [besselJNatZero_succ, besselJNatZero_zero]
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hzc⟩
  exact hle.trans_lt hc_lt

/-- Tight squared upper bound `j_{0, 1}^2 < 8` on the first positive zero of `J_0`. -/
theorem besselJNatZero_zero_one_sq_lt_eight : besselJNatZero 0 1 ^ 2 < 8 := by
  nlinarith [besselJNatZero_pos 0 le_rfl, besselJNatZero_zero_one_lt_five_halves]

/-- Strict lower bound `(ℓ : ℝ) < j_{ℓ, k}` for every `ℓ : ℕ` and `1 ≤ k`. -/
theorem natCast_lt_besselJNatZero {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    (ℓ : ℝ) < besselJNatZero ℓ k := by
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc (ℓ : ℝ) = √((ℓ : ℝ) ^ 2) := (sqrt_sq (Nat.cast_nonneg ℓ)).symm
    _ < √(((k : ℝ) - 1 / 4) ^ 2 + (ℓ : ℝ) ^ 2) := sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    _ ≤ besselJNatZero ℓ k := sqrt_sub_quarter_sq_add_sq_le_besselJNatZero ℓ hk

/-! ### Watson's large-order ratio limit `j_{ℓ, k} / ℓ → 1` -/

private lemma hasDerivAt_liouville_first (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ √y * besselJ (ℓ : ℝ) y)
      (1 / (2 * √r) * besselJ (ℓ : ℝ) r + √r * deriv (besselJ (ℓ : ℝ)) r) r :=
  (hasDerivAt_sqrt hr.ne').mul (analyticAt_besselJ_natCast ℓ r).differentiableAt.hasDerivAt

private lemma hasDerivAt_liouville_second (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ (ℓ : ℝ) y + √y * deriv (besselJ (ℓ : ℝ)) y)
      (-(1 - (4 * (ℓ : ℝ) ^ 2 - 1) / (4 * r ^ 2)) * (√r * besselJ (ℓ : ℝ) r)) r := by
  have hs : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * r * √r))) r := by
    refine ((((hasDerivAt_sqrt hr.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; ring
  refine ((hd_inv.mul (analyticAt_besselJ_natCast ℓ r).differentiableAt.hasDerivAt).add
    ((hasDerivAt_sqrt hr.ne').mul
      (analyticAt_besselJ_natCast ℓ r).deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
  have ho := sq_mul_deriv_deriv_besselJ_int_add (ℓ : ℤ) r
  rw [Int.cast_natCast] at ho
  field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; linear_combination 8 * r * ho

private lemma exists_besselJ_natCast_zero_mem_Icc_of_mul_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {c a : ℝ} (hc : 1 < c) (ha : c * (ℓ : ℝ) ≤ a) :
    ∃ r ∈ Icc a (a + π / √(1 - 1 / c ^ 2)), besselJ (ℓ : ℝ) r = 0 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hκ2_pos : 0 < 1 - 1 / c ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  set κ : ℝ := √(1 - 1 / c ^ 2)
  have hκ_pos : 0 < κ := sqrt_pos.mpr hκ2_pos
  have hκ_sq : κ ^ 2 = 1 - 1 / c ^ 2 := sq_sqrt hκ2_pos.le
  set L : ℝ := π / κ
  have hL_pos : 0 < L := div_pos pi_pos hκ_pos
  have haL : a ≤ a + L := by linarith
  by_cases h0 : besselJ (ℓ : ℝ) a = 0
  · exact ⟨a, ⟨le_rfl, haL⟩, h0⟩
  by_contra! hne
  let σ : ℝ := if 0 < besselJ (ℓ : ℝ) a then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have ha_σ : 0 < σ * besselJ (ℓ : ℝ) a := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) h0]
  have hσ_pos : ∀ r ∈ Icc a (a + L), 0 < σ * besselJ (ℓ : ℝ) r := fun r hr ↦ by
    by_contra! hr_le
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hr.1
      (continuous_const.mul (continuous_besselJ_natCast ℓ)).continuousOn ⟨hr_le, ha_σ.le⟩
    exact hne y ⟨hy.1, hy.2.trans hr.2⟩ ((mul_eq_zero.mp hy0).resolve_left hσ_ne)
  let W : ℝ → ℝ := fun y ↦ σ *
    ((1 / (2 * √y) * besselJ (ℓ : ℝ) y + √y * deriv (besselJ (ℓ : ℝ)) y) * sin (κ * (y - a)) -
      (√y * besselJ (ℓ : ℝ) y) * (κ * cos (κ * (y - a))))
  have hW_deriv : ∀ r : ℝ, 0 < r → HasDerivAt W
      (σ * (((4 * (ℓ : ℝ) ^ 2 - 1) / (4 * r ^ 2) + κ ^ 2 - 1) *
        (√r * besselJ (ℓ : ℝ) r) * sin (κ * (r - a)))) r := fun r hr ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ κ * (y - a)) κ r := by
      simpa using ((hasDerivAt_id' r).sub_const a).const_mul κ
    have hsin : HasDerivAt (fun y : ℝ ↦ sin (κ * (y - a))) (κ * cos (κ * (r - a))) r :=
      hlin.sin.congr_deriv (mul_comm _ _)
    have hcos : HasDerivAt (fun y : ℝ ↦ κ * cos (κ * (y - a))) (-(κ ^ 2) * sin (κ * (r - a))) r :=
      (hlin.cos.const_mul κ).congr_deriv (by ring)
    exact ((((hasDerivAt_liouville_second ℓ hr).mul hsin).sub
      ((hasDerivAt_liouville_first ℓ hr).mul hcos)).const_mul σ).congr_deriv (by ring)
  have hanti : AntitoneOn W (Icc a (a + L)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a (a + L))
      (fun r hr ↦ (hW_deriv r (ha_pos.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hW_deriv r (ha_pos.trans_le (interior_subset hr).1)
        ).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr0 : 0 < r := ha_pos.trans hr.1
    rw [(hW_deriv r hr0).deriv]
    have hcr : (c * (ℓ : ℝ)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (ha.trans hr.1.le) 2
    have hcoef : (4 * (ℓ : ℝ) ^ 2 - 1) / (4 * r ^ 2) + κ ^ 2 - 1 ≤ 0 := by
      rw [hκ_sq]
      have hdiv : (4 * (ℓ : ℝ) ^ 2 - 1) / (4 * r ^ 2) ≤ 1 / c ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hsin : 0 ≤ sin (κ * (r - a)) := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hκ_pos.le (sub_nonneg.mpr hr.1.le))
      (by linarith [mul_lt_mul_of_pos_left (by linarith [hr.2] : r - a < L) hκ_pos,
        mul_div_cancel₀ π hκ_pos.ne'])
    have hJ : 0 ≤ σ * besselJ (ℓ : ℝ) r := (hσ_pos r (Ioo_subset_Icc_self hr)).le
    rw [show σ * (((4 * (ℓ : ℝ) ^ 2 - 1) / (4 * r ^ 2) + κ ^ 2 - 1) *
        (√r * besselJ (ℓ : ℝ) r) * sin (κ * (r - a))) =
        ((4 * (ℓ : ℝ) ^ 2 - 1) / (4 * r ^ 2) + κ ^ 2 - 1) *
          (√r * (σ * besselJ (ℓ : ℝ) r) * sin (κ * (r - a))) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hcoef (by positivity)
  have hle := hanti (left_mem_Icc.mpr haL) (right_mem_Icc.mpr haL) haL
  have hWa : W a < 0 := by
    have heq : W a = -(κ * √a * (σ * besselJ (ℓ : ℝ) a)) := by
      dsimp only [W]; rw [sub_self, mul_zero, sin_zero, cos_zero]; ring
    rw [heq]; linarith [mul_pos (mul_pos hκ_pos (sqrt_pos.mpr ha_pos)) ha_σ]
  have hWb : 0 < W (a + L) := by
    have heq : W (a + L) = κ * √(a + L) * (σ * besselJ (ℓ : ℝ) (a + L)) := by
      dsimp only [W]; rw [add_sub_cancel_left, mul_div_cancel₀ π hκ_pos.ne', sin_pi, cos_pi]; ring
    rw [heq]
    exact mul_pos (mul_pos hκ_pos (sqrt_pos.mpr (by linarith)))
      (hσ_pos (a + L) (right_mem_Icc.mpr haL))
  linarith

private lemma besselJNatZero_succ_le_linear_order {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : ℝ} (hc : 1 < c)
    (m : ℕ) :
    besselJNatZero ℓ (m + 1) ≤
      c * (ℓ : ℝ) + (m : ℝ) * (π / √(1 - 1 / c ^ 2) + 1) + π / √(1 - 1 / c ^ 2) := by
  set L : ℝ := π / √(1 - 1 / c ^ 2)
  have hL_pos : 0 < L := div_pos pi_pos
    (sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))))
  induction m with
  | zero =>
    obtain ⟨r, hr, hzr⟩ := exists_besselJ_natCast_zero_mem_Icc_of_mul_le hℓ hc le_rfl
    have hle : besselJNatZero ℓ 1 ≤ r := by
      rw [besselJNatZero_succ, besselJNatZero_zero]
      exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨lt_of_lt_of_le (by positivity) hr.1, hzr⟩
    simpa [L] using hle.trans hr.2
  | succ m ih =>
    set a : ℝ := c * (ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) * (L + 1)
    have ha_ge : c * (ℓ : ℝ) ≤ a := le_add_of_nonneg_right (by positivity)
    obtain ⟨r, hr, hzr⟩ := exists_besselJ_natCast_zero_mem_Icc_of_mul_le hℓ hc ha_ge
    have hlt_a : besselJNatZero ℓ (m + 1) < a := by dsimp only [a]; push_cast; linarith
    have hle : besselJNatZero ℓ (m + 2) ≤ r := by
      rw [besselJNatZero_succ]
      exact csInf_le ⟨besselJNatZero ℓ (m + 1), fun _ hy ↦ hy.1.le⟩ ⟨hlt_a.trans_le hr.1, hzr⟩
    exact hle.trans hr.2

/-- **Watson's large-order ratio limit**: for every fixed `1 ≤ k`,
`Real.besselJNatZero ℓ k / (ℓ : ℝ) → 1` as `ℓ → ∞`. -/
theorem tendsto_besselJNatZero_div_order {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ℓ : ℕ ↦ besselJNatZero ℓ k / (ℓ : ℝ)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact hb.trans ((one_lt_div (Nat.cast_pos.mpr hℓ)).mpr (natCast_lt_besselJNatZero hk ℓ))
  · set c : ℝ := (1 + b) / 2
    have hc1 : 1 < c := by dsimp only [c]; linarith
    have hcb : c < b := by dsimp only [c]; linarith
    set L : ℝ := π / √(1 - 1 / c ^ 2)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 m]
    set C : ℝ := (m : ℝ) * (L + 1) + L
    filter_upwards [eventually_ge_atTop (Nat.ceil (C / (b - c)) + 1)] with ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    have hbd := besselJNatZero_succ_le_linear_order hℓ1 hc1 m
    have hC_lt : C < (b - c) * (ℓ : ℝ) := by
      have h2 : (Nat.ceil (C / (b - c)) : ℝ) < (ℓ : ℝ) := by
        exact_mod_cast (show Nat.ceil (C / (b - c)) < ℓ by omega)
      linarith [(div_lt_iff₀ (sub_pos.mpr hcb)).mp ((Nat.le_ceil _).trans_lt h2)]
    rw [div_lt_iff₀ hℓ_pos]; dsimp only [C, L] at hC_lt ⊢; linarith

/-! ### Erratum 8: paper's Bessel zero approximation and asymptotic disproofs -/

/-- The paper's claimed Bessel zero formula `3π / 4 + (π / 2) ℓ + π k` (`Talalov_oct24.tex`). -/
def paperBesselApprox (ℓ k : ℕ) : ℝ := 3 * π / 4 + (π / 2) * (ℓ : ℝ) + π * (k : ℝ)

/-- Unfolding formula for `paperBesselApprox`. -/
lemma paperBesselApprox_def (ℓ k : ℕ) :
    paperBesselApprox ℓ k = 3 * π / 4 + (π / 2) * (ℓ : ℝ) + π * (k : ℝ) := rfl

@[simp, grind =]
theorem paperBesselApprox_zero_zero : paperBesselApprox 0 0 = 3 * π / 4 := by
  rw [paperBesselApprox_def]; simp

@[simp, grind =]
theorem paperBesselApprox_succ_left (ℓ k : ℕ) :
    paperBesselApprox (ℓ + 1) k = paperBesselApprox ℓ k + π / 2 := by
  rw [paperBesselApprox_def, paperBesselApprox_def]; push_cast; ring

@[simp, grind =]
theorem paperBesselApprox_succ_right (ℓ k : ℕ) :
    paperBesselApprox ℓ (k + 1) = paperBesselApprox ℓ k + π := by
  rw [paperBesselApprox_def, paperBesselApprox_def]; push_cast; ring

/-- Exact `π`-offset between `paperBesselApprox` and `Real.besselMcMahonApprox`. -/
theorem paperBesselApprox_eq_besselMcMahonApprox_add_pi (ℓ k : ℕ) :
    paperBesselApprox ℓ k = besselMcMahonApprox (ℓ : ℝ) k + π := by
  rw [paperBesselApprox_def, besselMcMahonApprox_def]; ring

/-- **Erratum 8A**: at fixed `ℓ : ℕ`, `besselJNatZero ℓ k - paperBesselApprox ℓ k → -π`
as `k → ∞`. -/
theorem tendsto_besselJNatZero_sub_paperBesselApprox_right (ℓ : ℕ) :
    Tendsto (fun k : ℕ ↦ besselJNatZero ℓ k - paperBesselApprox ℓ k) atTop (𝓝 (-π)) := by
  have hlim := (tendsto_besselJNatZero_sub_besselMcMahonApprox_atTop ℓ).sub
    (tendsto_const_nhds (x := π))
  rw [zero_sub] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [paperBesselApprox_def, besselMcMahonApprox_def]; ring

/-- **Erratum 8A disproof**: `besselJNatZero ℓ k - paperBesselApprox ℓ k` does not tend to `0` as
`k → ∞`. -/
theorem not_tendsto_besselJNatZero_sub_paperBesselApprox_right_zero (ℓ : ℕ) :
    ¬ Tendsto (fun k : ℕ ↦ besselJNatZero ℓ k - paperBesselApprox ℓ k) atTop (𝓝 0) := fun h0 ↦ by
  linarith [pi_pos, tendsto_nhds_unique (tendsto_besselJNatZero_sub_paperBesselApprox_right ℓ) h0]

/-- Large-order slope `paperBesselApprox ℓ k / ℓ → π / 2` as `ℓ → ∞` for fixed `k : ℕ`. -/
theorem tendsto_paperBesselApprox_div_order (k : ℕ) :
    Tendsto (fun ℓ : ℕ ↦ paperBesselApprox ℓ k / (ℓ : ℝ)) atTop (𝓝 (π / 2)) := by
  have hconst : Tendsto (fun ℓ : ℕ ↦ (3 * π / 4 + π * (k : ℝ)) / (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun ℓ : ℕ ↦ π / 2 + (3 * π / 4 + π * (k : ℝ)) / (ℓ : ℝ))
      atTop (𝓝 (π / 2)) := by simpa using tendsto_const_nhds.add hconst
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [paperBesselApprox_def]; field_simp [hℓ_ne]; ring

/-- **Erratum 8B disproof**: for fixed `1 ≤ k`, `besselJNatZero ℓ k / ℓ` does not tend to
`π / 2`. -/
theorem not_tendsto_besselJNatZero_div_order_pi_div_two {k : ℕ} (hk : 1 ≤ k) :
    ¬ Tendsto (fun ℓ : ℕ ↦ besselJNatZero ℓ k / (ℓ : ℝ)) atTop (𝓝 (π / 2)) := fun hpi ↦ by
  linarith [pi_gt_three, tendsto_nhds_unique (tendsto_besselJNatZero_div_order hk) hpi]

/-- **Erratum 8B**: for fixed `1 ≤ k`, `besselJNatZero ℓ k - paperBesselApprox ℓ k → -∞` as
`ℓ → ∞`. -/
theorem tendsto_besselJNatZero_sub_paperBesselApprox_left {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ℓ : ℕ ↦ besselJNatZero ℓ k - paperBesselApprox ℓ k) atTop atBot := by
  have hev_lt : ∀ᶠ ℓ : ℕ in atTop, besselJNatZero ℓ k / (ℓ : ℝ) < 5 / 4 :=
    (tendsto_order.mp (tendsto_besselJNatZero_div_order hk)).2 (5 / 4) (by norm_num)
  refine tendsto_atBot_mono' atTop ?_
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0))
  filter_upwards [hev_lt, eventually_ge_atTop 1] with ℓ hlt hℓ
  have hj_lt : besselJNatZero ℓ k < 5 / 4 * (ℓ : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hℓ)).mp hlt
  rw [paperBesselApprox_def]; nlinarith [pi_gt_three, k.cast_nonneg (α := ℝ)]

/-- **Erratum 8B disproof**: for fixed `1 ≤ k`, `besselJNatZero ℓ k - paperBesselApprox ℓ k` does
not tend to `0` as `ℓ → ∞`. -/
theorem not_tendsto_besselJNatZero_sub_paperBesselApprox_left_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ Tendsto (fun ℓ : ℕ ↦ besselJNatZero ℓ k - paperBesselApprox ℓ k) atTop (𝓝 0) := fun h0 ↦ by
  obtain ⟨ℓ, h1, h2⟩ :=
    (((tendsto_atBot.mp (tendsto_besselJNatZero_sub_paperBesselApprox_left hk)) (-1)).and
      ((tendsto_order.mp h0).1 (-1) (by norm_num))).exists
  linarith

end BesselAsymptotics

/-! ## Part 2: 3D Cylindrical and Periodic-Torus Domains, Eigenmodes in `L²`, and Erratum 6 -/

section CylindricalEigenmodes

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology InnerProductSpace Laplacian Gradient

/-! ### Open 3D cylindrical domain and `L²` position Hilbert spaces -/

/-- Open circular cylinder `{x ∈ ℝ³ | x₀² + x₁² < R₀² ∧ 0 < x₂ < 2π R₁}`. -/
def cylinderDomain (R₀ R₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 < R₀ ^ 2 ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi * R₁}

/-- Unfolding formula for `cylinderDomain`. -/
lemma cylinderDomain_def (R₀ R₁ : ℝ) :
    cylinderDomain R₀ R₁ =
      {x | x 0 ^ 2 + x 1 ^ 2 < R₀ ^ 2 ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi * R₁} := rfl

@[simp, grind =]
theorem mem_cylinderDomain {R₀ R₁ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cylinderDomain R₀ R₁ ↔
      x 0 ^ 2 + x 1 ^ 2 < R₀ ^ 2 ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi * R₁ := Iff.rfl

/-- Openness of `cylinderDomain R₀ R₁` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_cylinderDomain (R₀ R₁ : ℝ) : IsOpen (cylinderDomain R₀ R₁) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := PiLp.continuous_apply 2 _ 2
  exact (isOpen_lt ((hc0.pow 2).add (hc1.pow 2)) continuous_const).inter
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))

/-- Measurability of `cylinderDomain R₀ R₁`. -/
theorem measurableSet_cylinderDomain (R₀ R₁ : ℝ) : MeasurableSet (cylinderDomain R₀ R₁) :=
  (isOpen_cylinderDomain R₀ R₁).measurableSet

/-- Metric boundedness of `cylinderDomain R₀ R₁` for all `R₀, R₁ : ℝ`. -/
theorem isBounded_cylinderDomain (R₀ R₁ : ℝ) : Bornology.IsBounded (cylinderDomain R₀ R₁) := by
  set B : ℝ := √(R₀ ^ 2 + (2 * Real.pi * R₁) ^ 2) + 1
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := B)).subset fun x hx ↦ ?_
  rw [mem_cylinderDomain] at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hx2_sq : x 2 ^ 2 < (2 * Real.pi * R₁) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
  have hle_sqrt : ‖x‖ ≤ √(R₀ ^ 2 + (2 * Real.pi * R₁) ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [hx.1])
  dsimp only [B]; linarith

/-- Nonemptiness of `cylinderDomain R₀ R₁` when `0 < R₀` and `0 < R₁`. -/
theorem cylinderDomain_nonempty {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    (cylinderDomain R₀ R₁).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, 0, Real.pi * R₁], ?_⟩
  rw [mem_cylinderDomain]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_pos_iff]
  exact ⟨hR₀.ne', mul_pos Real.pi_pos hR₁, by nlinarith [Real.pi_pos]⟩

/-- Strict positivity of the 3D Lebesgue volume of `cylinderDomain R₀ R₁` for `0 < R₀` and
`0 < R₁`. -/
theorem volume_cylinderDomain_pos {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    0 < volume (cylinderDomain R₀ R₁) :=
  (isOpen_cylinderDomain R₀ R₁).measure_pos volume (cylinderDomain_nonempty hR₀ hR₁)

/-- Finiteness of the 3D Lebesgue volume of `cylinderDomain R₀ R₁`. -/
theorem volume_cylinderDomain_lt_top (R₀ R₁ : ℝ) : volume (cylinderDomain R₀ R₁) < ⊤ :=
  (isBounded_cylinderDomain R₀ R₁).measure_lt_top

/-- Restricted Lebesgue measure on `cylinderDomain R₀ R₁` is finite. -/
scoped instance instIsFiniteMeasureRestrictCylinderDomain (R₀ R₁ : ℝ) :
    IsFiniteMeasure (volume.restrict (cylinderDomain R₀ R₁)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinderDomain_lt_top R₀ R₁⟩

/-- Single-vortex position Hilbert space `L²(V; ℂ)` on `cylinderDomain R₀ R₁`. -/
abbrev PositionSpace (R₀ R₁ : ℝ) : Type := Lp ℂ 2 (volume.restrict (cylinderDomain R₀ R₁))

/-- Unconfined 3D position Hilbert space `L²(ℝ³; ℂ)`. -/
abbrev FreePositionSpace : Type := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))

/-- Restriction of `f ∈ L²(ℝ³; ℂ)` to `PositionSpace R₀ R₁ = L²(V; ℂ)`. -/
def restrictToCylinder (R₀ R₁ : ℝ) (f : FreePositionSpace) : PositionSpace R₀ R₁ :=
  ((Lp.memLp f).restrict (cylinderDomain R₀ R₁)).toLp f

/-- Unfolding formula for `restrictToCylinder`. -/
lemma restrictToCylinder_def (R₀ R₁ : ℝ) (f : FreePositionSpace) :
    restrictToCylinder R₀ R₁ f = ((Lp.memLp f).restrict (cylinderDomain R₀ R₁)).toLp f := rfl

/-- Almost-everywhere agreement of `restrictToCylinder R₀ R₁ f` with `f` on `V`. -/
theorem coeFn_restrictToCylinder (R₀ R₁ : ℝ) (f : FreePositionSpace) :
    (restrictToCylinder R₀ R₁ f : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (cylinderDomain R₀ R₁)] f :=
  ((Lp.memLp f).restrict (cylinderDomain R₀ R₁)).coeFn_toLp

/-- Norm contractivity `‖restrictToCylinder R₀ R₁ f‖ ≤ ‖f‖` from `L²(ℝ³; ℂ)` to `L²(V; ℂ)`. -/
theorem norm_restrictToCylinder_le (R₀ R₁ : ℝ) (f : FreePositionSpace) :
    ‖restrictToCylinder R₀ R₁ f‖ ≤ ‖f‖ := by
  rw [restrictToCylinder_def, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_restrict_le _ _ _ _)

/-! ### Cylindrical and periodic-torus Laplacian eigenvalues and asymptotics -/

/-- Squared cylindrical eigenvalue `λ_{m, ℓ, k}² = (m / (2 R₁))² + (ζ^{(ℓ)}_k / R₀)²`. -/
def cylindricalEigenSq (R₀ R₁ : ℝ) (m ℓ k : ℕ) : ℝ :=
  ((m : ℝ) / (2 * R₁)) ^ 2 + (Real.besselJNatZero ℓ k / R₀) ^ 2

/-- Unfolding formula for `cylindricalEigenSq`. -/
lemma cylindricalEigenSq_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    cylindricalEigenSq R₀ R₁ m ℓ k =
      ((m : ℝ) / (2 * R₁)) ^ 2 + (Real.besselJNatZero ℓ k / R₀) ^ 2 := rfl

@[simp, grind =]
theorem cylindricalEigenSq_zero_left (R₀ R₁ : ℝ) (ℓ k : ℕ) :
    cylindricalEigenSq R₀ R₁ 0 ℓ k = (Real.besselJNatZero ℓ k / R₀) ^ 2 := by
  rw [cylindricalEigenSq_def]; simp

/-- Nonnegativity `0 ≤ cylindricalEigenSq R₀ R₁ m ℓ k`. -/
theorem cylindricalEigenSq_nonneg (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    0 ≤ cylindricalEigenSq R₀ R₁ m ℓ k := by rw [cylindricalEigenSq_def]; positivity

/-- Strict positivity `0 < cylindricalEigenSq R₀ R₁ m ℓ k` for `0 < R₀` and `1 ≤ k`. -/
theorem cylindricalEigenSq_pos {R₀ : ℝ} (R₁ : ℝ) (m ℓ : ℕ) {k : ℕ}
    (hR₀ : 0 < R₀) (hk : 1 ≤ k) : 0 < cylindricalEigenSq R₀ R₁ m ℓ k := by
  rw [cylindricalEigenSq_def]
  have hpos : 0 < Real.besselJNatZero ℓ k / R₀ := div_pos (Real.besselJNatZero_pos ℓ hk) hR₀
  positivity

/-- Ground Neumann (`m ≥ 0`, `k ≥ 1`) lower bound on `cylindricalEigenSq`. -/
theorem cylindricalEigenSq_ground_zero_le (R₀ R₁ : ℝ) (m : ℕ) {ℓ k : ℕ} (hk : 1 ≤ k) :
    cylindricalEigenSq R₀ R₁ 0 0 1 ≤ cylindricalEigenSq R₀ R₁ m ℓ k := by
  rw [cylindricalEigenSq_zero_left, cylindricalEigenSq_def, div_pow, div_pow, div_pow]
  have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.besselJNatZero_pos 0 le_rfl).le
    (besselJNatZero_zero_one_le (ℓ := ℓ) hk) 2) (sq_nonneg R₀)
  linarith [show 0 ≤ (m : ℝ) ^ 2 / (2 * R₁) ^ 2 by positivity]

/-- Ground Dirichlet (`m ≥ 1`, `k ≥ 1`) lower bound on `cylindricalEigenSq`. -/
theorem cylindricalEigenSq_ground_one_le (R₀ R₁ : ℝ) {m ℓ k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    cylindricalEigenSq R₀ R₁ 1 0 1 ≤ cylindricalEigenSq R₀ R₁ m ℓ k := by
  rw [cylindricalEigenSq_def, cylindricalEigenSq_def]
  have hsq_r : (Real.besselJNatZero 0 1 / R₀) ^ 2 ≤ (Real.besselJNatZero ℓ k / R₀) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (Real.besselJNatZero_pos 0 le_rfl).le (besselJNatZero_zero_one_le hk) 2) (sq_nonneg R₀)
  have hsq_z : (((1 : ℕ) : ℝ) / (2 * R₁)) ^ 2 ≤ ((m : ℝ) / (2 * R₁)) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 2) (sq_nonneg _)
  linarith

/-- Square-root cylindrical spectral parameter `λ_{m, ℓ, k} = √(cylindricalEigenSq R₀ R₁ m ℓ k)`. -/
def cylindricalEigenvalue (R₀ R₁ : ℝ) (m ℓ k : ℕ) : ℝ := √(cylindricalEigenSq R₀ R₁ m ℓ k)

/-- Unfolding formula for `cylindricalEigenvalue`. -/
lemma cylindricalEigenvalue_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    cylindricalEigenvalue R₀ R₁ m ℓ k = √(cylindricalEigenSq R₀ R₁ m ℓ k) := rfl

/-- Nonnegativity `0 ≤ cylindricalEigenvalue R₀ R₁ m ℓ k`. -/
theorem cylindricalEigenvalue_nonneg (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    0 ≤ cylindricalEigenvalue R₀ R₁ m ℓ k := Real.sqrt_nonneg _

/-- Strict positivity `0 < cylindricalEigenvalue R₀ R₁ m ℓ k` for `0 < R₀` and `1 ≤ k`. -/
theorem cylindricalEigenvalue_pos {R₀ : ℝ} (R₁ : ℝ) (m ℓ : ℕ) {k : ℕ}
    (hR₀ : 0 < R₀) (hk : 1 ≤ k) : 0 < cylindricalEigenvalue R₀ R₁ m ℓ k :=
  Real.sqrt_pos.mpr (cylindricalEigenSq_pos R₁ m ℓ hR₀ hk)

@[simp, grind =]
theorem sq_cylindricalEigenvalue (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    cylindricalEigenvalue R₀ R₁ m ℓ k ^ 2 = cylindricalEigenSq R₀ R₁ m ℓ k :=
  Real.sq_sqrt (cylindricalEigenSq_nonneg R₀ R₁ m ℓ k)

/-- Exact ground value `cylindricalEigenvalue R₀ R₁ 0 0 1 = j_{0, 1} / R₀` for `0 ≤ R₀`. -/
@[simp, grind =]
theorem cylindricalEigenvalue_zero_zero_one {R₀ : ℝ} (R₁ : ℝ) (hR₀ : 0 ≤ R₀) :
    cylindricalEigenvalue R₀ R₁ 0 0 1 = Real.besselJNatZero 0 1 / R₀ := by
  rw [cylindricalEigenvalue_def, cylindricalEigenSq_zero_left]
  exact Real.sqrt_sq (div_nonneg (Real.besselJNatZero_pos 0 le_rfl).le hR₀)

/-- Ground Neumann (`m ≥ 0`, `k ≥ 1`) lower bound on `cylindricalEigenvalue`. -/
theorem cylindricalEigenvalue_ground_zero_le (R₀ R₁ : ℝ) (m : ℕ) {ℓ k : ℕ} (hk : 1 ≤ k) :
    cylindricalEigenvalue R₀ R₁ 0 0 1 ≤ cylindricalEigenvalue R₀ R₁ m ℓ k :=
  Real.sqrt_le_sqrt (cylindricalEigenSq_ground_zero_le R₀ R₁ m hk)

/-- Ground Dirichlet (`m ≥ 1`, `k ≥ 1`) lower bound on `cylindricalEigenvalue`. -/
theorem cylindricalEigenvalue_ground_one_le (R₀ R₁ : ℝ) {m ℓ k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    cylindricalEigenvalue R₀ R₁ 1 0 1 ≤ cylindricalEigenvalue R₀ R₁ m ℓ k :=
  Real.sqrt_le_sqrt (cylindricalEigenSq_ground_one_le R₀ R₁ hm hk)

private lemma tendsto_sqrt_add_sq_div_natCast {a : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (b : ℝ)
    (ha : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ √(a n ^ 2 + b ^ 2) / (n : ℝ)) atTop (𝓝 L) := by
  have hb : Tendsto (fun n : ℕ ↦ (b / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  have hsum : Tendsto (fun n : ℕ ↦ (a n / (n : ℝ)) ^ 2 + (b / (n : ℝ)) ^ 2)
      atTop (𝓝 (L ^ 2)) := by simpa using (ha.pow 2).add hb
  have hsqrt : Tendsto (fun n : ℕ ↦ √((a n / (n : ℝ)) ^ 2 + (b / (n : ℝ)) ^ 2)) atTop (𝓝 L) := by
    have h1 := (Real.continuous_sqrt.tendsto (L ^ 2)).comp hsum
    rwa [Real.sqrt_sq hL] at h1
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]

/-- Large-`m` linear asymptotic ratio `cylindricalEigenvalue R₀ R₁ m ℓ k / m → 1 / (2 R₁)` for
`0 < R₁`. -/
theorem tendsto_cylindricalEigenvalue_div_m (R₀ : ℝ) {R₁ : ℝ} (hR₁ : 0 < R₁) (ℓ k : ℕ) :
    Tendsto (fun m : ℕ ↦ cylindricalEigenvalue R₀ R₁ m ℓ k / (m : ℝ))
      atTop (𝓝 (1 / (2 * R₁))) := by
  refine tendsto_sqrt_add_sq_div_natCast (by positivity) (Real.besselJNatZero ℓ k / R₀)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]

/-- Large-`k` linear asymptotic ratio `cylindricalEigenvalue R₀ R₁ m ℓ k / k → π / R₀` for
`0 < R₀`. -/
theorem tendsto_cylindricalEigenvalue_div_k {R₀ : ℝ} (hR₀ : 0 < R₀) (R₁ : ℝ) (m ℓ : ℕ) :
    Tendsto (fun k : ℕ ↦ cylindricalEigenvalue R₀ R₁ m ℓ k / (k : ℝ))
      atTop (𝓝 (Real.pi / R₀)) := by
  have ha : Tendsto (fun k : ℕ ↦ (Real.besselJNatZero ℓ k / R₀) / (k : ℝ))
      atTop (𝓝 (Real.pi / R₀)) := by
    have h1 : Tendsto (fun k : ℕ ↦
        (Real.besselJNatZero ℓ k / ((k : ℝ) * Real.pi)) * (Real.pi / R₀))
        atTop (𝓝 (1 * (Real.pi / R₀))) :=
      (Real.tendsto_besselJNatZero_div_mul_pi_atTop ℓ).mul_const (Real.pi / R₀)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0, Real.pi_ne_zero, hR₀.ne']
  refine (tendsto_sqrt_add_sq_div_natCast (div_nonneg Real.pi_pos.le hR₀.le)
    ((m : ℝ) / (2 * R₁)) ha).congr fun _ ↦ ?_
  rw [cylindricalEigenvalue_def, cylindricalEigenSq_def, add_comm]

/-- Large-`ℓ` linear asymptotic ratio `cylindricalEigenvalue R₀ R₁ m ℓ k / ℓ → 1 / R₀` for `0 < R₀`
and `1 ≤ k`. -/
theorem tendsto_cylindricalEigenvalue_div_order {R₀ : ℝ} (hR₀ : 0 < R₀) (R₁ : ℝ) (m : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ℓ : ℕ ↦ cylindricalEigenvalue R₀ R₁ m ℓ k / (ℓ : ℝ))
      atTop (𝓝 (1 / R₀)) := by
  have ha : Tendsto (fun ℓ : ℕ ↦ (Real.besselJNatZero ℓ k / R₀) / (ℓ : ℝ))
      atTop (𝓝 (1 / R₀)) :=
    ((tendsto_besselJNatZero_div_order hk).div_const R₀).congr fun _ ↦ div_right_comm _ _ _
  refine (tendsto_sqrt_add_sq_div_natCast (one_div_nonneg.mpr hR₀.le)
    ((m : ℝ) / (2 * R₁)) ha).congr fun _ ↦ ?_
  rw [cylindricalEigenvalue_def, cylindricalEigenSq_def, add_comm]

/-- Squared Laplacian eigenvalue `(m / R₁)² + (ζ^{(ℓ)}_k / R₀)²` on the `2π R₁`-periodic torus. -/
def periodicTorusEigenSq (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) : ℝ :=
  ((m : ℝ) / R₁) ^ 2 + (Real.besselJNatZero ℓ k / R₀) ^ 2

/-- Unfolding formula for `periodicTorusEigenSq`. -/
lemma periodicTorusEigenSq_def (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) :
    periodicTorusEigenSq R₀ R₁ m ℓ k =
      ((m : ℝ) / R₁) ^ 2 + (Real.besselJNatZero ℓ k / R₀) ^ 2 := rfl

@[simp, grind =]
theorem periodicTorusEigenSq_zero_left (R₀ R₁ : ℝ) (ℓ k : ℕ) :
    periodicTorusEigenSq R₀ R₁ 0 ℓ k = (Real.besselJNatZero ℓ k / R₀) ^ 2 := by
  rw [periodicTorusEigenSq_def]; simp

@[simp, grind =]
theorem periodicTorusEigenSq_neg_left (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) :
    periodicTorusEigenSq R₀ R₁ (-m) ℓ k = periodicTorusEigenSq R₀ R₁ m ℓ k := by
  rw [periodicTorusEigenSq_def, periodicTorusEigenSq_def]; push_cast; ring

/-- Periodic-torus modes coincide with even-`m` (`2 * m`) cylindrical longitudinal eigenvalues. -/
theorem periodicTorusEigenSq_eq_cylindricalEigenSq_two_mul (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    periodicTorusEigenSq R₀ R₁ (m : ℤ) ℓ k = cylindricalEigenSq R₀ R₁ (2 * m) ℓ k := by
  rw [periodicTorusEigenSq_def, cylindricalEigenSq_def]; push_cast
  rw [mul_div_mul_left (m : ℝ) R₁ two_ne_zero]

/-! ### Smooth 3D Cartesian Bessel–Fourier eigenmodes and Euclidean Laplacian equations -/

private def transverseProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

private def axialProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2

private lemma transverseProjCLM_eq_toLp (x : EuclideanSpace ℝ (Fin 3)) :
    transverseProjCLM x = WithLp.toLp 2 ![x 0, x 1] := by
  ext i; fin_cases i <;> simp [transverseProjCLM]

private lemma transverseProjCLM_single_two :
    transverseProjCLM (EuclideanSpace.single 2 1) = 0 := by
  ext i; fin_cases i <;> simp [transverseProjCLM]

private lemma laplacian_transverse_comp {X : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hX : ContDiff ℝ 2 X) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (X ∘ transverseProjCLM) x = Δ X (transverseProjCLM x) := by
  set b₃ := EuclideanSpace.basisFun (Fin 3) ℝ
  set b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (X ∘ transverseProjCLM) b₃) x,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis X b₂)
      (transverseProjCLM x), Fin.sum_univ_three, Fin.sum_univ_two,
    transverseProjCLM.iteratedFDeriv_comp_right hX x (i := 2) le_rfl]
  simp only [b₃, b₂, EuclideanSpace.basisFun_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv0 : (fun j : Fin 2 ↦ transverseProjCLM (![EuclideanSpace.single 0 1,
      EuclideanSpace.single 0 1] j)) = ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1] := by
    ext j i; fin_cases j <;> fin_cases i <;> simp [transverseProjCLM]
  have hv1 : (fun j : Fin 2 ↦ transverseProjCLM (![EuclideanSpace.single 1 1,
      EuclideanSpace.single 1 1] j)) = ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] := by
    ext j i; fin_cases j <;> fin_cases i <;> simp [transverseProjCLM]
  have hv2 : (fun j : Fin 2 ↦ transverseProjCLM (![EuclideanSpace.single 2 1,
      EuclideanSpace.single 2 1] j)) = ![0, 0] := by
    ext j i; fin_cases j <;> simp [transverseProjCLM_single_two]
  have hzero : iteratedFDeriv ℝ 2 X (transverseProjCLM x) ![0, 0] = 0 :=
    (iteratedFDeriv ℝ 2 X (transverseProjCLM x)).map_coord_zero 0 rfl
  rw [hv0, hv1, hv2, hzero, add_zero]

private lemma laplacian_axial_comp {Z : ℝ → ℝ} (hZ : ContDiff ℝ 2 Z)
    (x : EuclideanSpace ℝ (Fin 3)) : Δ (Z ∘ axialProjCLM) x = deriv (deriv Z) (x 2) := by
  rw [(hZ.contDiffAt (x := axialProjCLM x)).laplacian_comp axialProjCLM.contDiff.contDiffAt]
  set b₃ := EuclideanSpace.basisFun (Fin 3) ℝ
  have hΔq : Δ (⇑axialProjCLM) x = 0 := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (⇑axialProjCLM) b₃) x]
    have hfq : fderiv ℝ (⇑axialProjCLM) = Function.const _ axialProjCLM :=
      funext fun _ ↦ axialProjCLM.fderiv
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, hfq, fderiv_const, Pi.zero_apply]; simp
  have hnorm : ‖∇ (⇑axialProjCLM) x‖ ^ 2 = 1 := by
    rw [← b₃.sum_sq_inner_left (∇ (⇑axialProjCLM) x), Fin.sum_univ_three]
    simp only [inner_gradient_left, axialProjCLM.fderiv, b₃, EuclideanSpace.basisFun_apply]
    simp [axialProjCLM]
  rw [hΔq, hnorm, mul_one, mul_zero, add_zero]; rfl

private lemma laplacian_separable_complex (ℓ : ℕ) (s κ : ℝ) {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ (⊤ : ℕ∞) Z) (hZ_ode : ∀ z, deriv (deriv Z) z = -κ ^ 2 * Z z)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((Real.unitDiskBesselCosMode ℓ s (WithLp.toLp 2 ![y 0, y 1]) * Z (y 2) : ℝ) : ℂ)) x =
      -(κ ^ 2 + s ^ 2) •
        (((Real.unitDiskBesselCosMode ℓ s (WithLp.toLp 2 ![x 0, x 1]) * Z (x 2) : ℝ) : ℂ)) := by
  let X : EuclideanSpace ℝ (Fin 2) → ℝ := Real.unitDiskBesselCosMode ℓ s
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := X ∘ transverseProjCLM
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := Z ∘ axialProjCLM
  have h2le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_num
  have hX_cd : ContDiff ℝ 2 X := (Real.contDiff_unitDiskBesselCosMode ℓ s).of_le h2le
  have hf_cd : ContDiff ℝ 2 f := hX_cd.comp transverseProjCLM.contDiff
  have hg_cd : ContDiff ℝ 2 g := (hZ.of_le h2le).comp axialProjCLM.contDiff
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((Real.unitDiskBesselCosMode ℓ s (WithLp.toLp 2 ![y 0, y 1]) * Z (y 2) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y ↦ f y * g y) := by
    funext y
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, f, g, X, transverseProjCLM_eq_toLp]
    rfl
  rw [hfun, ((hf_cd.mul hg_cd).contDiffAt (x := x)).laplacian_CLM_comp_left,
    Function.comp_apply, (hf_cd.contDiffAt (x := x)).laplacian_fun_mul (hg_cd.contDiffAt (x := x))]
  have horth : ⟪∇ f x, ∇ g x⟫_ℝ = 0 := by
    set b₃ := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← b₃.sum_inner_mul_inner (∇ f x) (∇ g x), Fin.sum_univ_three]
    simp only [inner_gradient_left, real_inner_comm (∇ g x), inner_gradient_left]
    rw [((hX_cd.differentiable (by norm_num) _).hasFDerivAt.comp x
        transverseProjCLM.hasFDerivAt).fderiv,
      (((hZ.of_le h2le).differentiable (by norm_num) _).hasFDerivAt.comp x
        axialProjCLM.hasFDerivAt).fderiv]
    simp only [b₃, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply,
      transverseProjCLM_single_two, map_zero, zero_mul, add_zero]
    have hp0 : axialProjCLM (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
      simp [axialProjCLM]
    have hp1 : axialProjCLM (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 := by
      simp [axialProjCLM]
    rw [hp0, hp1, map_zero, mul_zero, mul_zero, add_zero]
  rw [horth, mul_zero, add_zero, laplacian_transverse_comp hX_cd x,
    laplacian_axial_comp (hZ.of_le h2le) x,
    Real.laplacian_unitDiskBesselCosMode ℓ s (transverseProjCLM x), hZ_ode (x 2)]
  simp only [Complex.ofRealCLM_apply, f, g, X, Function.comp_apply, transverseProjCLM_eq_toLp,
    Complex.real_smul]
  have hax : axialProjCLM x = x 2 := rfl
  rw [hax]; push_cast; ring

private lemma contDiff_separable_complex (ℓ : ℕ) (s : ℝ) {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ (⊤ : ℕ∞) Z) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((Real.unitDiskBesselCosMode ℓ s (WithLp.toLp 2 ![y 0, y 1]) * Z (y 2) : ℝ) : ℂ)) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((Real.unitDiskBesselCosMode ℓ s (WithLp.toLp 2 ![y 0, y 1]) * Z (y 2) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y ↦
        Real.unitDiskBesselCosMode ℓ s (transverseProjCLM y) * Z (axialProjCLM y)) := by
    funext y
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, transverseProjCLM_eq_toLp]; rfl
  rw [hfun]
  exact Complex.ofRealCLM.contDiff.comp
    (((Real.contDiff_unitDiskBesselCosMode ℓ s).comp transverseProjCLM.contDiff).mul
      (hZ.comp axialProjCLM.contDiff))

private lemma deriv_deriv_sin_div (a b z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.sin (a * t / b))) z = -(a / b) ^ 2 * Real.sin (a * z / b) := by
  have hfun : (fun t : ℝ ↦ Real.sin (a * t / b)) = fun t ↦ Real.sin ((a / b) * t) :=
    funext fun t ↦ by rw [div_mul_eq_mul_div]
  rw [hfun, ← div_mul_eq_mul_div a b z]
  have hd1 : deriv (fun t : ℝ ↦ Real.sin ((a / b) * t)) =
      fun t ↦ (a / b) * Real.cos ((a / b) * t) :=
    funext fun t ↦ (((hasDerivAt_id' t).const_mul (a / b)).sin).congr_deriv (by ring) |>.deriv
  rw [hd1]
  exact ((((hasDerivAt_id' z).const_mul (a / b)).cos).const_mul (a / b)).congr_deriv (by ring)
    |>.deriv

private lemma deriv_deriv_cos_div (a b z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.cos (a * t / b))) z = -(a / b) ^ 2 * Real.cos (a * z / b) := by
  have hfun : (fun t : ℝ ↦ Real.cos (a * t / b)) = fun t ↦ Real.cos ((a / b) * t) :=
    funext fun t ↦ by rw [div_mul_eq_mul_div]
  rw [hfun, ← div_mul_eq_mul_div a b z]
  have hd1 : deriv (fun t : ℝ ↦ Real.cos ((a / b) * t)) =
      fun t ↦ -(a / b) * Real.sin ((a / b) * t) :=
    funext fun t ↦ (((hasDerivAt_id' t).const_mul (a / b)).cos).congr_deriv (by ring) |>.deriv
  rw [hd1]
  exact ((((hasDerivAt_id' z).const_mul (a / b)).sin).const_mul (-(a / b))).congr_deriv (by ring)
    |>.deriv

/-- Smooth 3D Cartesian Dirichlet eigenmode `J_ℓ(ζ^{(ℓ)}_k r / R₀) cos(ℓ θ) sin(m z / (2 R₁))`. -/
def cylindricalDirichletMode (R₀ R₁ : ℝ) (m ℓ k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x 0, x 1]) *
    Real.sin ((m : ℝ) * x 2 / (2 * R₁)) : ℝ) : ℂ)

/-- Unfolding formula for `cylindricalDirichletMode`. -/
lemma cylindricalDirichletMode_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalDirichletMode R₀ R₁ m ℓ k x =
      ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x 0, x 1]) *
        Real.sin ((m : ℝ) * x 2 / (2 * R₁)) : ℝ) : ℂ) := rfl

/-- Cylindrical-coordinate evaluation of `cylindricalDirichletMode`. -/
theorem cylindricalDirichletMode_cylindrical (R₀ R₁ : ℝ) (m ℓ k : ℕ) (r θ z : ℝ) :
    cylindricalDirichletMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) =
      ((Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ k / R₀ * r) * Real.cos ((ℓ : ℝ) * θ) *
        Real.sin ((m : ℝ) * z / (2 * R₁)) : ℝ) : ℂ) := by
  rw [cylindricalDirichletMode_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.unitDiskBesselCosMode_polar]

/-- Smooth 3D Cartesian longitudinal-Neumann eigenmode
`J_ℓ(ζ^{(ℓ)}_k r / R₀) cos(ℓ θ) cos(m z / (2 R₁))`. -/
def cylindricalNeumannMode (R₀ R₁ : ℝ) (m ℓ k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x 0, x 1]) *
    Real.cos ((m : ℝ) * x 2 / (2 * R₁)) : ℝ) : ℂ)

/-- Unfolding formula for `cylindricalNeumannMode`. -/
lemma cylindricalNeumannMode_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNeumannMode R₀ R₁ m ℓ k x =
      ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x 0, x 1]) *
        Real.cos ((m : ℝ) * x 2 / (2 * R₁)) : ℝ) : ℂ) := rfl

/-- Cylindrical-coordinate evaluation of `cylindricalNeumannMode`. -/
theorem cylindricalNeumannMode_cylindrical (R₀ R₁ : ℝ) (m ℓ k : ℕ) (r θ z : ℝ) :
    cylindricalNeumannMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) =
      ((Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ k / R₀ * r) * Real.cos ((ℓ : ℝ) * θ) *
        Real.cos ((m : ℝ) * z / (2 * R₁)) : ℝ) : ℂ) := by
  rw [cylindricalNeumannMode_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.unitDiskBesselCosMode_polar]

/-- Smooth 3D Cartesian real-cosine mode `J_ℓ(ζ^{(ℓ)}_k r / R₀) cos(ℓ θ) cos(m z / R₁)` on the
`2π R₁`-periodic torus (`m : ℤ`). -/
def periodicTorusReMode (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x 0, x 1]) *
    Real.cos ((m : ℝ) * x 2 / R₁) : ℝ) : ℂ)

/-- Unfolding formula for `periodicTorusReMode`. -/
lemma periodicTorusReMode_def (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    periodicTorusReMode R₀ R₁ m ℓ k x =
      ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x 0, x 1]) *
        Real.cos ((m : ℝ) * x 2 / R₁) : ℝ) : ℂ) := rfl

/-- Cylindrical-coordinate evaluation of `periodicTorusReMode`. -/
theorem periodicTorusReMode_cylindrical (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) (r θ z : ℝ) :
    periodicTorusReMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) =
      ((Real.besselJ (ℓ : ℝ) (Real.besselJNatZero ℓ k / R₀ * r) * Real.cos ((ℓ : ℝ) * θ) *
        Real.cos ((m : ℝ) * z / R₁) : ℝ) : ℂ) := by
  rw [periodicTorusReMode_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.unitDiskBesselCosMode_polar]

/-- Global `C^∞` smoothness of `cylindricalDirichletMode` on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop]
theorem contDiff_cylindricalDirichletMode (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cylindricalDirichletMode R₀ R₁ m ℓ k) :=
  contDiff_separable_complex ℓ (Real.besselJNatZero ℓ k / R₀)
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ ↦ Real.sin ((m : ℝ) * z / (2 * R₁)))

/-- Global `C^∞` smoothness of `cylindricalNeumannMode` on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop]
theorem contDiff_cylindricalNeumannMode (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cylindricalNeumannMode R₀ R₁ m ℓ k) :=
  contDiff_separable_complex ℓ (Real.besselJNatZero ℓ k / R₀)
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ ↦ Real.cos ((m : ℝ) * z / (2 * R₁)))

/-- Global `C^∞` smoothness of `periodicTorusReMode` on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop]
theorem contDiff_periodicTorusReMode (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicTorusReMode R₀ R₁ m ℓ k) :=
  contDiff_separable_complex ℓ (Real.besselJNatZero ℓ k / R₀)
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ ↦ Real.cos ((m : ℝ) * z / R₁))

/-- Pointwise 3D Euclidean Laplacian eigenvalue identity for `cylindricalDirichletMode`. -/
theorem laplacian_cylindricalDirichletMode (R₀ R₁ : ℝ) (m ℓ k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (cylindricalDirichletMode R₀ R₁ m ℓ k) x =
      -cylindricalEigenSq R₀ R₁ m ℓ k • cylindricalDirichletMode R₀ R₁ m ℓ k x :=
  laplacian_separable_complex ℓ (Real.besselJNatZero ℓ k / R₀) ((m : ℝ) / (2 * R₁))
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ ↦ Real.sin ((m : ℝ) * z / (2 * R₁)))
    (deriv_deriv_sin_div (m : ℝ) (2 * R₁)) x

/-- Pointwise 3D Euclidean Laplacian eigenvalue identity for `cylindricalNeumannMode`. -/
theorem laplacian_cylindricalNeumannMode (R₀ R₁ : ℝ) (m ℓ k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (cylindricalNeumannMode R₀ R₁ m ℓ k) x =
      -cylindricalEigenSq R₀ R₁ m ℓ k • cylindricalNeumannMode R₀ R₁ m ℓ k x :=
  laplacian_separable_complex ℓ (Real.besselJNatZero ℓ k / R₀) ((m : ℝ) / (2 * R₁))
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ ↦ Real.cos ((m : ℝ) * z / (2 * R₁)))
    (deriv_deriv_cos_div (m : ℝ) (2 * R₁)) x

/-- Pointwise 3D Euclidean Laplacian eigenvalue identity for `periodicTorusReMode`. -/
theorem laplacian_periodicTorusReMode (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (periodicTorusReMode R₀ R₁ m ℓ k) x =
      -periodicTorusEigenSq R₀ R₁ m ℓ k • periodicTorusReMode R₀ R₁ m ℓ k x :=
  laplacian_separable_complex ℓ (Real.besselJNatZero ℓ k / R₀) ((m : ℝ) / R₁)
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ ↦ Real.cos ((m : ℝ) * z / R₁))
    (deriv_deriv_cos_div (m : ℝ) R₁) x

/-! ### Boundary conditions and axial periodicity -/

private lemma unitDiskBesselCosMode_radial_boundary_eq_zero {R₀ : ℝ} {ℓ k : ℕ}
    (hR₀ : 0 < R₀) (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 = R₀ ^ 2) :
    Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀)
      (WithLp.toLp 2 ![x 0, x 1]) = 0 := by
  have hs_pos : 0 < Real.besselJNatZero ℓ k := Real.besselJNatZero_pos ℓ hk
  have hJ0 := Real.besselJ_besselJNatZero ℓ hk
  rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced] at hJ0
  have hred0 : Real.besselJReduced ℓ (Real.besselJNatZero ℓ k ^ 2) = 0 :=
    (mul_eq_zero.mp hJ0).resolve_left (pow_ne_zero ℓ (half_pos hs_pos).ne')
  rw [Real.unitDiskBesselCosMode_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx]
  rw [show (Real.besselJNatZero ℓ k / R₀) ^ 2 * R₀ ^ 2 = Real.besselJNatZero ℓ k ^ 2 by
      field_simp [hR₀.ne'], hred0, mul_zero]

/-- Radial Dirichlet vanishing of `cylindricalDirichletMode` on `x₀² + x₁² = R₀²`. -/
theorem cylindricalDirichletMode_eq_zero_of_radial_boundary {R₀ : ℝ} (R₁ : ℝ) (m : ℕ) {ℓ k : ℕ}
    (hR₀ : 0 < R₀) (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 = R₀ ^ 2) : cylindricalDirichletMode R₀ R₁ m ℓ k x = 0 := by
  rw [cylindricalDirichletMode_def, unitDiskBesselCosMode_radial_boundary_eq_zero hR₀ hk hx,
    zero_mul, Complex.ofReal_zero]

/-- Radial Dirichlet vanishing of `cylindricalNeumannMode` on `x₀² + x₁² = R₀²`. -/
theorem cylindricalNeumannMode_eq_zero_of_radial_boundary {R₀ : ℝ} (R₁ : ℝ) (m : ℕ) {ℓ k : ℕ}
    (hR₀ : 0 < R₀) (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 = R₀ ^ 2) : cylindricalNeumannMode R₀ R₁ m ℓ k x = 0 := by
  rw [cylindricalNeumannMode_def, unitDiskBesselCosMode_radial_boundary_eq_zero hR₀ hk hx,
    zero_mul, Complex.ofReal_zero]

/-- Radial Dirichlet vanishing of `periodicTorusReMode` on `x₀² + x₁² = R₀²`. -/
theorem periodicTorusReMode_eq_zero_of_radial_boundary {R₀ : ℝ} (R₁ : ℝ) (m : ℤ) {ℓ k : ℕ}
    (hR₀ : 0 < R₀) (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 = R₀ ^ 2) : periodicTorusReMode R₀ R₁ m ℓ k x = 0 := by
  rw [periodicTorusReMode_def, unitDiskBesselCosMode_radial_boundary_eq_zero hR₀ hk hx,
    zero_mul, Complex.ofReal_zero]

/-- Bottom pipe-cap Dirichlet vanishing of `cylindricalDirichletMode` at `x₂ = 0`. -/
theorem cylindricalDirichletMode_eq_zero_of_axial_zero (R₀ R₁ : ℝ) (m ℓ k : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    cylindricalDirichletMode R₀ R₁ m ℓ k x = 0 := by
  rw [cylindricalDirichletMode_def, hx, mul_zero, zero_div, Real.sin_zero, mul_zero,
    Complex.ofReal_zero]

/-- Top pipe-cap Dirichlet vanishing of `cylindricalDirichletMode` at `x₂ = 2π R₁`. -/
theorem cylindricalDirichletMode_eq_zero_of_axial_top (R₀ : ℝ) {R₁ : ℝ} (m ℓ k : ℕ)
    (hR₁ : 0 < R₁) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 2 * Real.pi * R₁) :
    cylindricalDirichletMode R₀ R₁ m ℓ k x = 0 := by
  rw [cylindricalDirichletMode_def, hx,
    show (m : ℝ) * (2 * Real.pi * R₁) / (2 * R₁) = (m : ℝ) * Real.pi by field_simp [hR₁.ne'],
    Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]

private lemma hasDerivAt_cylindricalNeumannMode_axial (R₀ R₁ : ℝ) (m ℓ k : ℕ) (x₀ x₁ z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cylindricalNeumannMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![x₀, x₁, t]))
      ((-(Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x₀, x₁]) *
        ((m : ℝ) / (2 * R₁)) * Real.sin ((m : ℝ) * z / (2 * R₁))) : ℝ) : ℂ) z := by
  set C := Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀) (WithLp.toLp 2 ![x₀, x₁])
  have hfun : (fun t : ℝ ↦ cylindricalNeumannMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![x₀, x₁, t])) =
      Complex.ofRealCLM ∘ (fun t : ℝ ↦ C * Real.cos (((m : ℝ) / (2 * R₁)) * t)) := by
    funext t; simp only [cylindricalNeumannMode_def, Function.comp_apply, Complex.ofRealCLM_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, C, div_mul_eq_mul_div]
  rw [hfun]
  have hcos := ((((hasDerivAt_id' z).const_mul ((m : ℝ) / (2 * R₁))).cos).const_mul C).congr_deriv
    (show C * (-Real.sin (((m : ℝ) / (2 * R₁)) * z) * ((m : ℝ) / (2 * R₁) * 1)) =
      -(C * ((m : ℝ) / (2 * R₁)) * Real.sin ((m : ℝ) * z / (2 * R₁))) by
      rw [div_mul_eq_mul_div]; ring)
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hcos).congr_deriv (by simp)

/-- Longitudinal Neumann derivative vanishing of `cylindricalNeumannMode` at `z = 0`. -/
theorem deriv_cylindricalNeumannMode_axial_zero (R₀ R₁ : ℝ) (m ℓ k : ℕ) (x₀ x₁ : ℝ) :
    deriv (fun z : ℝ ↦ cylindricalNeumannMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![x₀, x₁, z])) 0 = 0 := by
  rw [(hasDerivAt_cylindricalNeumannMode_axial R₀ R₁ m ℓ k x₀ x₁ 0).deriv]; simp

/-- Longitudinal Neumann derivative vanishing of `cylindricalNeumannMode` at `z = 2π R₁`. -/
theorem deriv_cylindricalNeumannMode_axial_top (R₀ : ℝ) {R₁ : ℝ} (m ℓ k : ℕ)
    (hR₁ : 0 < R₁) (x₀ x₁ : ℝ) :
    deriv (fun z : ℝ ↦ cylindricalNeumannMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![x₀, x₁, z]))
      (2 * Real.pi * R₁) = 0 := by
  rw [(hasDerivAt_cylindricalNeumannMode_axial R₀ R₁ m ℓ k x₀ x₁ (2 * Real.pi * R₁)).deriv,
    show (m : ℝ) * (2 * Real.pi * R₁) / (2 * R₁) = (m : ℝ) * Real.pi by field_simp [hR₁.ne'],
    Real.sin_nat_mul_pi]; simp

private lemma fderiv_cylindricalNeumannMode_single_two (R₀ R₁ : ℝ) (m ℓ k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (cylindricalNeumannMode R₀ R₁ m ℓ k) x (EuclideanSpace.single 2 1) =
      deriv (fun t : ℝ ↦ cylindricalNeumannMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![x 0, x 1, t]))
        (x 2) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hcurve : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![x 0, x 1, t]) e₂ (x 2) := by
    rw [show (fun t : ℝ ↦ WithLp.toLp 2 ![x 0, x 1, t]) =
        fun t : ℝ ↦ WithLp.toLp 2 ![x 0, x 1, 0] + t • e₂ by
      funext t; ext i; fin_cases i <;> simp [e₂]]
    exact (((hasDerivAt_id' (x 2)).smul_const e₂).const_add _).congr_deriv (by simp)
  have hp : WithLp.toLp 2 ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> simp
  have hcomp := (((contDiff_cylindricalNeumannMode R₀ R₁ m ℓ k).differentiable
      (by simp) (WithLp.toLp 2 ![x 0, x 1, x 2])).hasFDerivAt.comp_hasDerivAt (x 2) hcurve)
  rw [hp] at hcomp; exact hcomp.deriv.symm

/-- Directional Neumann derivative vanishing `∂_{e₂} (cylindricalNeumannMode) x = 0` at `x₂ = 0`. -/
theorem fderiv_cylindricalNeumannMode_axial_zero (R₀ R₁ : ℝ) (m ℓ k : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    fderiv ℝ (cylindricalNeumannMode R₀ R₁ m ℓ k) x (EuclideanSpace.single 2 1) = 0 := by
  rw [fderiv_cylindricalNeumannMode_single_two, hx, deriv_cylindricalNeumannMode_axial_zero]

/-- Directional Neumann derivative vanishing `∂_{e₂} (cylindricalNeumannMode) x = 0` at
`x₂ = 2π R₁` (`0 < R₁`). -/
theorem fderiv_cylindricalNeumannMode_axial_top (R₀ : ℝ) {R₁ : ℝ} (m ℓ k : ℕ)
    (hR₁ : 0 < R₁) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 2 * Real.pi * R₁) :
    fderiv ℝ (cylindricalNeumannMode R₀ R₁ m ℓ k) x (EuclideanSpace.single 2 1) = 0 := by
  rw [fderiv_cylindricalNeumannMode_single_two, hx,
    deriv_cylindricalNeumannMode_axial_top R₀ m ℓ k hR₁]

/-- Axial `2π R₁`-periodicity of `periodicTorusReMode` in 3D Cartesian coordinates. -/
theorem periodicTorusReMode_add_axial_period (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    periodicTorusReMode R₀ R₁ m ℓ k
        (x + (2 * Real.pi * R₁) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
      periodicTorusReMode R₀ R₁ m ℓ k x := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  change periodicTorusReMode R₀ R₁ m ℓ k (x + (2 * Real.pi * R₁) • e₂) =
    periodicTorusReMode R₀ R₁ m ℓ k x
  rw [periodicTorusReMode_def, periodicTorusReMode_def]
  have hc0 : (x + (2 * Real.pi * R₁) • e₂) 0 = x 0 := by simp [e₂]
  have hc1 : (x + (2 * Real.pi * R₁) • e₂) 1 = x 1 := by simp [e₂]
  have hc2 : (x + (2 * Real.pi * R₁) • e₂) 2 = x 2 + 2 * Real.pi * R₁ := by simp [e₂]
  rw [hc0, hc1, hc2]
  rcases eq_or_ne R₁ 0 with rfl | hR₁
  · simp
  · rw [show (m : ℝ) * (x 2 + 2 * Real.pi * R₁) / R₁ =
        (m : ℝ) * x 2 / R₁ + (m : ℝ) * (2 * Real.pi) by field_simp [hR₁],
      Real.cos_add_int_mul_two_pi]

/-- `Function.Periodic` axial `2π R₁`-periodicity of `periodicTorusReMode`. -/
theorem periodic_periodicTorusReMode_axial (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) (x₀ x₁ : ℝ) :
    Function.Periodic
      (fun z : ℝ ↦ periodicTorusReMode R₀ R₁ m ℓ k (WithLp.toLp 2 ![x₀, x₁, z]))
      (2 * Real.pi * R₁) := fun z ↦ by
  dsimp only
  have hshift : WithLp.toLp 2 ![x₀, x₁, z + 2 * Real.pi * R₁] =
      WithLp.toLp 2 ![x₀, x₁, z] +
        (2 * Real.pi * R₁) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    ext i; fin_cases i <;> simp
  rw [hshift, periodicTorusReMode_add_axial_period]

/-! ### `L²` membership and non-zero `PositionSpace` eigenmode lifts -/

private lemma memLp_restrict_cylinderDomain_of_continuous (R₀ R₁ : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (cylinderDomain R₀ R₁)) := by
  obtain ⟨C, hC⟩ := ((Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_cylinderDomain R₀ R₁).closure).image hf.norm).bddAbove
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinderDomain R₀ R₁)] with x hx
  exact hC ⟨x, subset_closure hx, rfl⟩

/-- `L²` integrability of `cylindricalDirichletMode` on `cylinderDomain R₀ R₁`. -/
theorem memLp_cylindricalDirichletMode (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    MemLp (cylindricalDirichletMode R₀ R₁ m ℓ k) 2 (volume.restrict (cylinderDomain R₀ R₁)) :=
  memLp_restrict_cylinderDomain_of_continuous R₀ R₁
    (contDiff_cylindricalDirichletMode R₀ R₁ m ℓ k).continuous 2

/-- `L²` integrability of `cylindricalNeumannMode` on `cylinderDomain R₀ R₁`. -/
theorem memLp_cylindricalNeumannMode (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    MemLp (cylindricalNeumannMode R₀ R₁ m ℓ k) 2 (volume.restrict (cylinderDomain R₀ R₁)) :=
  memLp_restrict_cylinderDomain_of_continuous R₀ R₁
    (contDiff_cylindricalNeumannMode R₀ R₁ m ℓ k).continuous 2

/-- `L²` integrability of `periodicTorusReMode` on `cylinderDomain R₀ R₁`. -/
theorem memLp_periodicTorusReMode (R₀ R₁ : ℝ) (m : ℤ) (ℓ k : ℕ) :
    MemLp (periodicTorusReMode R₀ R₁ m ℓ k) 2 (volume.restrict (cylinderDomain R₀ R₁)) :=
  memLp_restrict_cylinderDomain_of_continuous R₀ R₁
    (contDiff_periodicTorusReMode R₀ R₁ m ℓ k).continuous 2

/-- Lift of `cylindricalDirichletMode` into `PositionSpace R₀ R₁`. -/
def cylindricalDirichletModeLp (R₀ R₁ : ℝ) (m ℓ k : ℕ) : PositionSpace R₀ R₁ :=
  (memLp_cylindricalDirichletMode R₀ R₁ m ℓ k).toLp (cylindricalDirichletMode R₀ R₁ m ℓ k)

/-- Unfolding formula for `cylindricalDirichletModeLp`. -/
lemma cylindricalDirichletModeLp_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    cylindricalDirichletModeLp R₀ R₁ m ℓ k =
      (memLp_cylindricalDirichletMode R₀ R₁ m ℓ k).toLp (cylindricalDirichletMode R₀ R₁ m ℓ k) :=
  rfl

/-- Almost-everywhere coercion of `cylindricalDirichletModeLp` on `cylinderDomain R₀ R₁`. -/
theorem coeFn_cylindricalDirichletModeLp (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    (cylindricalDirichletModeLp R₀ R₁ m ℓ k : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (cylinderDomain R₀ R₁)] cylindricalDirichletMode R₀ R₁ m ℓ k :=
  (memLp_cylindricalDirichletMode R₀ R₁ m ℓ k).coeFn_toLp

/-- Lift of `cylindricalNeumannMode` into `PositionSpace R₀ R₁`. -/
def cylindricalNeumannModeLp (R₀ R₁ : ℝ) (m ℓ k : ℕ) : PositionSpace R₀ R₁ :=
  (memLp_cylindricalNeumannMode R₀ R₁ m ℓ k).toLp (cylindricalNeumannMode R₀ R₁ m ℓ k)

/-- Unfolding formula for `cylindricalNeumannModeLp`. -/
lemma cylindricalNeumannModeLp_def (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    cylindricalNeumannModeLp R₀ R₁ m ℓ k =
      (memLp_cylindricalNeumannMode R₀ R₁ m ℓ k).toLp (cylindricalNeumannMode R₀ R₁ m ℓ k) :=
  rfl

/-- Almost-everywhere coercion of `cylindricalNeumannModeLp` on `cylinderDomain R₀ R₁`. -/
theorem coeFn_cylindricalNeumannModeLp (R₀ R₁ : ℝ) (m ℓ k : ℕ) :
    (cylindricalNeumannModeLp R₀ R₁ m ℓ k : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (cylinderDomain R₀ R₁)] cylindricalNeumannMode R₀ R₁ m ℓ k :=
  (memLp_cylindricalNeumannMode R₀ R₁ m ℓ k).coeFn_toLp

private lemma separable_toLp_ne_zero {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (Z : ℝ → ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf_cont : Continuous f)
    (hmem : MemLp f 2 (volume.restrict (cylinderDomain R₀ R₁)))
    (hf_eq : ∀ x, f x = ((Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀)
      (WithLp.toLp 2 ![x 0, x 1]) * Z (x 2) : ℝ) : ℂ))
    (hZ : ∃ z ∈ Ioo 0 (2 * Real.pi * R₁), Z z ≠ 0) :
    hmem.toLp f ≠ 0 := fun h0 ↦ by
  obtain ⟨p, hp, hp_ne⟩ := Real.exists_mem_ball_unitDiskBesselCosMode_ne_zero ℓ
    (Or.inl (Real.besselJNatZero_pos ℓ hk).ne')
  rw [Metric.mem_ball, dist_zero_right] at hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 < 1 := by
    have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    linarith [(sq_lt_sq₀ (norm_nonneg p) zero_le_one).mpr hp]
  obtain ⟨z, hz, hZz⟩ := hZ
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![R₀ * p 0, R₀ * p 1, z]
  have hx_mem : x ∈ cylinderDomain R₀ R₁ := by
    rw [mem_cylinderDomain]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨?_, hz.1, hz.2⟩
    calc (R₀ * p 0) ^ 2 + (R₀ * p 1) ^ 2 = R₀ ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
      _ < R₀ ^ 2 * 1 := mul_lt_mul_of_pos_left hp_sq (sq_pos_of_pos hR₀)
      _ = R₀ ^ 2 := mul_one _
  have hfx_ne : f x ≠ 0 := by
    rw [hf_eq x]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ne_eq, Complex.ofReal_eq_zero]
    have hscale : Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k / R₀)
        (WithLp.toLp 2 ![R₀ * p 0, R₀ * p 1]) =
        Real.unitDiskBesselCosMode ℓ (Real.besselJNatZero ℓ k) p := by
      rw [Real.unitDiskBesselCosMode_def, Real.unitDiskBesselCosMode_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc : (⟨R₀ * p 0, R₀ * p 1⟩ : ℂ) = (R₀ : ℂ) * (⟨p 0, p 1⟩ : ℂ) :=
        Complex.ext (by simp) (by simp)
      rw [hc, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
        show (Real.besselJNatZero ℓ k / R₀ / 2) ^ ℓ * (R₀ ^ ℓ * ((⟨p 0, p 1⟩ : ℂ) ^ ℓ).re) =
          (Real.besselJNatZero ℓ k / 2) ^ ℓ * ((⟨p 0, p 1⟩ : ℂ) ^ ℓ).re by
          rw [← mul_assoc, ← mul_pow]; congr 2; field_simp [hR₀.ne'],
        show (Real.besselJNatZero ℓ k / R₀) ^ 2 * ((R₀ * p 0) ^ 2 + (R₀ * p 1) ^ 2) =
          Real.besselJNatZero ℓ k ^ 2 * (p 0 ^ 2 + p 1 ^ 2) by field_simp [hR₀.ne']]
    rw [hscale]; exact mul_ne_zero hp_ne hZz
  have hae : f =ᵐ[volume.restrict (cylinderDomain R₀ R₁)] 0 := by
    filter_upwards [hmem.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume.restrict (cylinderDomain R₀ R₁))] with y hy1 hy2
    rw [← hy1, h0, hy2]
  exact hfx_ne (Measure.eqOn_open_of_ae_eq hae (isOpen_cylinderDomain R₀ R₁)
    hf_cont.continuousOn continuousOn_const hx_mem)

/-- Non-vanishing of `cylindricalDirichletModeLp R₀ R₁ m ℓ k` for `0 < R₀`, `0 < R₁`,
`1 ≤ m`, `1 ≤ k`. -/
theorem cylindricalDirichletModeLp_ne_zero {R₀ R₁ : ℝ} {m ℓ k : ℕ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    cylindricalDirichletModeLp R₀ R₁ m ℓ k ≠ 0 := by
  rw [cylindricalDirichletModeLp_def]
  refine separable_toLp_ne_zero hR₀ ℓ hk (fun z ↦ Real.sin ((m : ℝ) * z / (2 * R₁)))
    (contDiff_cylindricalDirichletMode R₀ R₁ m ℓ k).continuous
    (memLp_cylindricalDirichletMode R₀ R₁ m ℓ k) (cylindricalDirichletMode_def R₀ R₁ m ℓ k) ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨Real.pi * R₁ / (m : ℝ), ⟨div_pos (mul_pos Real.pi_pos hR₁) hm_pos, by
    linarith [div_le_self (mul_pos Real.pi_pos hR₁).le hm_ge1, mul_pos Real.pi_pos hR₁]⟩, ?_⟩
  rw [show (m : ℝ) * (Real.pi * R₁ / (m : ℝ)) / (2 * R₁) = Real.pi / 2 by
    field_simp [hm_pos.ne', hR₁.ne'], Real.sin_pi_div_two]
  exact one_ne_zero

/-- Non-vanishing of `cylindricalNeumannModeLp R₀ R₁ m ℓ k` for `0 < R₀`, `0 < R₁`,
`1 ≤ k`, and any `m : ℕ`. -/
theorem cylindricalNeumannModeLp_ne_zero {R₀ R₁ : ℝ} (m : ℕ) {ℓ k : ℕ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hk : 1 ≤ k) :
    cylindricalNeumannModeLp R₀ R₁ m ℓ k ≠ 0 := by
  rw [cylindricalNeumannModeLp_def]
  refine separable_toLp_ne_zero hR₀ ℓ hk (fun z ↦ Real.cos ((m : ℝ) * z / (2 * R₁)))
    (contDiff_cylindricalNeumannMode R₀ R₁ m ℓ k).continuous
    (memLp_cylindricalNeumannMode R₀ R₁ m ℓ k) (cylindricalNeumannMode_def R₀ R₁ m ℓ k) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos_nat
  · exact ⟨Real.pi * R₁, ⟨mul_pos Real.pi_pos hR₁, by nlinarith [Real.pi_pos]⟩, by simp⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    refine ⟨Real.pi * R₁ / (2 * (m : ℝ)), ⟨div_pos (mul_pos Real.pi_pos hR₁) (by positivity), by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
      linarith [div_le_self (mul_pos Real.pi_pos hR₁).le (by linarith : (1 : ℝ) ≤ 2 * (m : ℝ)),
        mul_pos Real.pi_pos hR₁]⟩, ?_⟩
    rw [show (m : ℝ) * (Real.pi * R₁ / (2 * (m : ℝ))) / (2 * R₁) = Real.pi / 4 by
      field_simp [hm_pos.ne', hR₁.ne']; ring, Real.cos_pi_div_four]
    positivity

/-! ### Erratum 6: periodic longitudinal ODE impossibility and spectral disjointness -/

/-- **Erratum 6A (complex-valued form)**: for `0 < R₁` and odd `m : ℕ`, every `C²` function
`Z : ℝ → ℂ` that is `(2π R₁)`-periodic and satisfies `-Z''(z) = (m / (2 R₁))² • Z(z)` on `ℝ`
vanishes identically. -/
theorem eq_zero_of_periodic_axial_helmholtz_odd {R₁ : ℝ} {m : ℕ}
    (hR₁ : 0 < R₁) (hm : Odd m) {Z : ℝ → ℂ} (hZ : ContDiff ℝ 2 Z)
    (hper : Function.Periodic Z (2 * Real.pi * R₁))
    (hode : ∀ z : ℝ, -deriv (deriv Z) z = ((m : ℝ) / (2 * R₁)) ^ 2 • Z z) :
    ∀ z : ℝ, Z z = 0 := by
  obtain ⟨n, rfl⟩ := hm
  set κ : ℝ := ((2 * n + 1 : ℕ) : ℝ) / (2 * R₁)
  have hκ_pos : 0 < κ := div_pos (by positivity) (by positivity)
  have hZd : Differentiable ℝ Z := hZ.differentiable (by norm_num)
  have hZ'd : Differentiable ℝ (deriv Z) := hZ.deriv'.differentiable one_ne_zero
  have hZ'' (z : ℝ) : deriv (deriv Z) z = -(κ ^ 2 • Z z) := by
    simpa [κ] using neg_eq_iff_eq_neg.mp (hode z)
  let I (φ : ℝ) (z : ℝ) : ℂ :=
    Real.cos (κ * z + φ) • Z z - ((1 / κ) * Real.sin (κ * z + φ)) • deriv Z z
  have hI_deriv (φ t : ℝ) : HasDerivAt (I φ) 0 t := by
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cos (κ * y + φ)) (-κ * Real.sin (κ * t + φ)) t :=
      (((hasDerivAt_id' t).const_mul κ).add_const φ).cos.congr_deriv (by ring)
    have hs : HasDerivAt (fun y : ℝ ↦ (1 / κ) * Real.sin (κ * y + φ)) (Real.cos (κ * t + φ)) t :=
      ((((hasDerivAt_id' t).const_mul κ).add_const φ).sin.const_mul (1 / κ)).congr_deriv
        (by field_simp [hκ_pos.ne'])
    refine ((hc.smul (hZd t).hasDerivAt).sub (hs.smul (hZ'd t).hasDerivAt)).congr_deriv ?_
    rw [hZ'' t]; simp only [Complex.real_smul]; push_cast; field_simp [hκ_pos.ne']; ring
  have hI_const (φ z : ℝ) : I φ z = I φ 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hI_deriv φ t).differentiableAt)
      (fun t ↦ (hI_deriv φ t).deriv) z 0
  have hZ_repr (z : ℝ) :
      Z z = Real.cos (κ * z) • I 0 0 + Real.sin (κ * z) • I (-Real.pi / 2) 0 := by
    rw [← hI_const 0 z, ← hI_const (-Real.pi / 2) z]
    dsimp only [I]
    rw [add_zero, show κ * z + -Real.pi / 2 = κ * z - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    have hcs : (Real.cos (κ * z) : ℂ) ^ 2 + (Real.sin (κ * z) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (κ * z)
    linear_combination -Z z * hcs
  intro z
  have hphase : κ * (z + 2 * Real.pi * R₁) = κ * z + Real.pi + (n : ℝ) * (2 * Real.pi) := by
    dsimp only [κ]; push_cast; field_simp [hR₁.ne']; ring
  have hanti : Z (z + 2 * Real.pi * R₁) = -Z z := by
    rw [hZ_repr (z + 2 * Real.pi * R₁), hZ_repr z, hphase,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, neg_smul, neg_smul, ← neg_add]
  have htwo : (2 : ℂ) * Z z = 0 := by linear_combination (hper z).symm.trans hanti
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Erratum 6A (real-valued form)**: for `0 < R₁` and odd `m : ℕ`, every `C²` function
`Z : ℝ → ℝ` that is `(2π R₁)`-periodic and satisfies `-Z''(z) = (m / (2 R₁))² * Z(z)` on `ℝ`
vanishes identically. -/
theorem eq_zero_of_periodic_axial_helmholtz_odd_real {R₁ : ℝ} {m : ℕ}
    (hR₁ : 0 < R₁) (hm : Odd m) {Z : ℝ → ℝ} (hZ : ContDiff ℝ 2 Z)
    (hper : Function.Periodic Z (2 * Real.pi * R₁))
    (hode : ∀ z : ℝ, -deriv (deriv Z) z = ((m : ℝ) / (2 * R₁)) ^ 2 * Z z) :
    ∀ z : ℝ, Z z = 0 := by
  let Zc : ℝ → ℂ := Complex.ofRealCLM ∘ Z
  have hZd : Differentiable ℝ Z := hZ.differentiable (by norm_num)
  have hZ'd : Differentiable ℝ (deriv Z) := hZ.deriv'.differentiable one_ne_zero
  have hd1 : deriv Zc = Complex.ofRealCLM ∘ deriv Z := funext fun z ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hZd z).hasDerivAt).deriv
  have hd2 (z : ℝ) : deriv (deriv Zc) z = ((deriv (deriv Z) z : ℝ) : ℂ) := by
    rw [hd1]; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hZ'd z).hasDerivAt).deriv
  have hodec (z : ℝ) : -deriv (deriv Zc) z = ((m : ℝ) / (2 * R₁)) ^ 2 • Zc z := by
    rw [hd2 z, ← Complex.ofReal_neg, hode z]; simp [Zc, Complex.real_smul]
  intro z
  exact Complex.ofReal_eq_zero.mp (eq_zero_of_periodic_axial_helmholtz_odd hR₁ hm
    (Complex.ofRealCLM.contDiff.comp hZ) (fun t ↦ congrArg Complex.ofRealCLM (hper t)) hodec z)

/-- **Erratum 6B (spectral disjointness)**: for `0 < R₀` and `R₀ ≤ R₁`, the ground cylindrical
eigenvalue `cylindricalEigenSq R₀ R₁ 1 0 1` does NOT equal
`periodicTorusEigenSq R₀ R₁ m' ℓ' k'` for any `m' : ℤ`, `ℓ' : ℕ`, and `1 ≤ k'`. -/
theorem cylindricalEigenSq_ground_ne_periodicTorusEigenSq {R₀ R₁ : ℝ}
    (hR₀ : 0 < R₀) (hR₀₁ : R₀ ≤ R₁) (m' : ℤ) (ℓ' : ℕ) {k' : ℕ} (hk' : 1 ≤ k') :
    cylindricalEigenSq R₀ R₁ 1 0 1 ≠ periodicTorusEigenSq R₀ R₁ m' ℓ' k' := by
  have hR₁ : 0 < R₁ := hR₀.trans_le hR₀₁
  rw [cylindricalEigenSq_def, periodicTorusEigenSq_def]
  intro heq
  rcases ne_or_eq m' 0 with hm' | rfl
  · have hm_sq : (1 : ℝ) ≤ (m' : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ m' ^ 2 := (Int.one_le_abs hm').trans (by
        have habs : (0 : ℤ) ≤ |m'| := abs_nonneg m'
        rw [← sq_abs]; nlinarith)
      exact_mod_cast h1
    have hz_lt : ((1 : ℕ) : ℝ) ^ 2 / (2 * R₁) ^ 2 < (m' : ℝ) ^ 2 / R₁ ^ 2 := by
      have hden : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁
      rw [Nat.cast_one, one_pow, show (2 * R₁) ^ 2 = 4 * R₁ ^ 2 by ring]
      exact ((div_lt_div_iff₀ (by positivity) hden).mpr (by nlinarith)).trans_le
        (div_le_div_of_nonneg_right hm_sq hden.le)
    have hr_le : (Real.besselJNatZero 0 1 / R₀) ^ 2 ≤ (Real.besselJNatZero ℓ' k' / R₀) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.besselJNatZero_pos 0 le_rfl).le hR₀.le)
        (div_le_div_of_nonneg_right (besselJNatZero_zero_one_le hk') hR₀.le) 2
    rw [div_pow ((1 : ℕ) : ℝ), div_pow (m' : ℝ)] at heq; linarith
  · simp only [Int.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at heq
    by_cases h01 : ℓ' = 0 ∧ k' = 1
    · rcases h01 with ⟨rfl, rfl⟩
      linarith [show 0 < (((1 : ℕ) : ℝ) / (2 * R₁)) ^ 2 by positivity]
    · have hj11_gt3 : 3 < Real.besselJNatZero ℓ' k' := by
        have hpi_le : Real.pi ≤ Real.besselJNatZero 1 1 := by
          simpa [Real.besselJOrderZero_natCast] using
            Real.pi_le_besselJOrderZero_one (by norm_num : (1 / 2 : ℝ) ≤ 1)
        exact Real.pi_gt_three.trans_le
          (hpi_le.trans (besselJNatZero_one_one_le_of_ne hk' (by omega)))
      have hsq_gt9 : 9 < Real.besselJNatZero ℓ' k' ^ 2 := by nlinarith
      have hsq_lt8 : Real.besselJNatZero 0 1 ^ 2 < 8 := besselJNatZero_zero_one_sq_lt_eight
      have hdiff_gt : 1 / R₀ ^ 2 <
          (Real.besselJNatZero ℓ' k' / R₀) ^ 2 - (Real.besselJNatZero 0 1 / R₀) ^ 2 := by
        rw [div_pow, div_pow, ← sub_div]
        exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hR₀)
      have hz_lt : (((1 : ℕ) : ℝ) / (2 * R₁)) ^ 2 < 1 / R₀ ^ 2 := by
        rw [Nat.cast_one, div_pow, one_pow, show (2 * R₁) ^ 2 = 4 * R₁ ^ 2 by ring,
          div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hR₀)]
        nlinarith [sq_pos_of_pos hR₀]
      linarith

end CylindricalEigenmodes

end Papers.arxiv_2309_01085

end
