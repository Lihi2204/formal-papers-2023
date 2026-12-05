module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.ReductionHilbertBridge
public import Papers.arxiv_2302_05108.PoleDynamics
public import Papers.arxiv_2302_05108.SolitonBilinear
public import Papers.arxiv_2302_05108.SolitonHilbertBridge

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Unconditional Hilbert Bridges for Pole Reductions (Proposition 4.1 and Remark 4.2)

Discharges the Hilbert-transform hypothesis `hH` unconditionally for both the periodic
cotangent pole representation (Proposition 4.1) and the rational pole representation
(Remark 4.2):

- **Proposition 4.1 (`(4.2)`–`(4.5)`)**: `prop4_1_pole_dynamics_matsunoHilbertPV`,
  `prop4_1_pole_dynamics_periodicHilbertPVCentered`, and `prop4_1_pole_dynamics_periodicHilbertPV`
  (requiring the PDE only on `(-π / k, π / k)`).
- **Remark 4.2 (`(4.9)`–`(4.11)`)**: `matsunoHilbertPV_normSq_deriv_rationalPoleAnsatz`,
  `hilbertTransform_normSq_deriv_rationalPoleAnsatz`,
  `remark4_2_rational_pole_dynamics_matsunoHilbertPV`, and
  `remark4_2_rational_pole_dynamics_hilbertTransform`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`), Sections 4.1 and 4.2.

## Formalization Notes

- Incorporates the repaired ODEs `(4.3)`–`(4.4)` and constraint sum index `(4.11)`.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory Topology Finset

public section

noncomputable section

/-! ### Unconditional Proposition 4.1 bridges (`(1.1b)` and `(1.1c)`) -/

/-- Unconditional Proposition 4.1 (`(4.2)`–`(4.5)`) with the real-line principal-value Hilbert
transform `(1.1b)` (`matsunoHilbertPV`). -/
theorem prop4_1_pole_dynamics_matsunoHilbertPV {N : ℕ} {k β : ℝ} (hk : 0 < k)
    {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (him : ∀ j : Fin N, (x_pole j t).im < 0)
    (hdist : ∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0)
    (hsol : ∀ x : ℝ,
      fnnlsResidual matsunoHilbertPV
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) :
    (∀ j : Fin N,
      deriv (x_pole j) t =
        2 * (β : ℂ) / c j t +
          (2 * Complex.I / c j t) *
            ∑ l ∈ Finset.univ.erase j, c l t * cotKernel k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      deriv (c j) t =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j t - c l t) * cotKernelDeriv k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      1 - (β : ℂ) * c j t +
        Complex.I * c j t *
          ∑ l : Fin N, cotKernel k (x_pole j t - star (x_pole l t)) * star (c l t) = 0) :=
  prop4_1_pole_dynamics hk.ne' matsunoHilbertPV hc_diff hx_diff him hdist hc_ne
    (matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz hk _ _ him) hsol

/-- Unconditional Proposition 4.1 (`(4.2)`–`(4.5)`) with the centered periodic principal-value
Hilbert transform `(1.1c)` (`periodicHilbertPVCentered`). -/
theorem prop4_1_pole_dynamics_periodicHilbertPVCentered {N : ℕ} {k β : ℝ} (hk : 0 < k)
    {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (him : ∀ j : Fin N, (x_pole j t).im < 0)
    (hdist : ∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0)
    (hsol : ∀ x : ℝ,
      fnnlsResidual (periodicHilbertPVCentered (Real.pi / k))
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) :
    (∀ j : Fin N,
      deriv (x_pole j) t =
        2 * (β : ℂ) / c j t +
          (2 * Complex.I / c j t) *
            ∑ l ∈ Finset.univ.erase j, c l t * cotKernel k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      deriv (c j) t =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j t - c l t) * cotKernelDeriv k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      1 - (β : ℂ) * c j t +
        Complex.I * c j t *
          ∑ l : Fin N, cotKernel k (x_pole j t - star (x_pole l t)) * star (c l t) = 0) :=
  prop4_1_pole_dynamics hk.ne' (periodicHilbertPVCentered (Real.pi / k)) hc_diff hx_diff him
    hdist hc_ne (periodicHilbertPVCentered_normSq_deriv_periodicPoleAnsatz hk _ _ him) hsol

private lemma cotKernel_periodic {k : ℝ} (hk : k ≠ 0) (a : ℂ) :
    Function.Periodic (fun y : ℝ ↦ cotKernel k ((y : ℂ) - a)) (2 * (Real.pi / k)) := by
  intro y
  simp only [cotKernel_def]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have harg : (k : ℂ) * (((y + 2 * (Real.pi / k) : ℝ) : ℂ) - a) / 2 =
      (k : ℂ) * ((y : ℂ) - a) / 2 + (Real.pi : ℂ) := by
    push_cast; field_simp [hkc]; ring
  rw [harg, Complex.sin_add_pi, Complex.cos_add_pi]
  simp [neg_div_neg_eq]

private lemma cotKernelDeriv_periodic_real {k : ℝ} (hk : k ≠ 0) (a : ℂ) :
    Function.Periodic (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) (2 * (Real.pi / k)) := by
  intro y
  simp only [cotKernelDeriv_def]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have harg : (k : ℂ) * (((y + 2 * (Real.pi / k) : ℝ) : ℂ) - a) / 2 =
      (k : ℂ) * ((y : ℂ) - a) / 2 + (Real.pi : ℂ) := by
    push_cast; field_simp [hkc]; ring
  rw [harg, Complex.sin_add_pi, neg_sq]

private lemma continuous_cotKernel_of_im_ne_zero {k : ℝ} (hk : k ≠ 0) {a : ℂ} (ha : a.im ≠ 0) :
    Continuous (fun y : ℝ ↦ cotKernel k ((y : ℂ) - a)) := by
  simp_rw [cotKernel_def]
  refine (continuous_const.mul (Complex.continuous_cos.comp (by fun_prop))).div
    (Complex.continuous_sin.comp (by fun_prop)) fun y ↦
      sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [ha])

private lemma continuous_cotKernelDeriv_real_of_im_ne_zero {k : ℝ} (hk : k ≠ 0) {a : ℂ}
    (ha : a.im ≠ 0) : Continuous (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) := by
  simp_rw [cotKernelDeriv_def]
  refine continuous_const.div ((Complex.continuous_sin.comp (by fun_prop)).pow 2) fun y ↦
    pow_ne_zero 2 (sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [ha]))

/-- Unconditional Proposition 4.1 (`(4.2)`–`(4.5)`) with the periodic principal-value Hilbert
transform `(1.1c)` (`periodicHilbertPV (π / k)`) on the fundamental domain `(-π / k, π / k)`. -/
theorem prop4_1_pole_dynamics_periodicHilbertPV {N : ℕ} {k β : ℝ} (hk : 0 < k)
    {c x_pole : Fin N → ℝ → ℂ} {t : ℝ}
    (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (him : ∀ j : Fin N, (x_pole j t).im < 0)
    (hdist : ∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0)
    (hsol : ∀ x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k),
      fnnlsResidual (periodicHilbertPV (Real.pi / k))
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) :
    (∀ j : Fin N,
      deriv (x_pole j) t =
        2 * (β : ℂ) / c j t +
          (2 * Complex.I / c j t) *
            ∑ l ∈ Finset.univ.erase j, c l t * cotKernel k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      deriv (c j) t =
        -2 * Complex.I *
          ∑ l ∈ Finset.univ.erase j,
            (c j t - c l t) * cotKernelDeriv k (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N,
      1 - (β : ℂ) * c j t +
        Complex.I * c j t *
          ∑ l : Fin N, cotKernel k (x_pole j t - star (x_pole l t)) * star (c l t) = 0) := by
  let u : ℝ → ℝ → ℂ := fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y
  let R_fn : ℝ → ℂ := fun x ↦ fnnlsResidual matsunoHilbertPV u x t
  have hR_Ioo : ∀ x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k), R_fn x = 0 := by
    intro x hx
    have hH1 := periodicHilbertPV_normSq_deriv_periodicPoleAnsatz (β := β) hk (fun j ↦ c j t)
      (fun j ↦ x_pole j t) him hx
    have hH2 := matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz (β := β) hk (fun j ↦ c j t)
      (fun j ↦ x_pole j t) him x
    have hres_eq : R_fn x = fnnlsResidual (periodicHilbertPV (Real.pi / k)) u x t := by
      dsimp only [R_fn, u]
      rw [fnnlsResidual_apply, fnnlsResidual_apply, hH1, hH2]
    rw [hres_eq]
    exact hsol x hx
  let c_t : Fin N → ℂ := fun j ↦ c j t
  let x_t : Fin N → ℂ := fun j ↦ x_pole j t
  let dx_t : Fin N → ℂ := fun j ↦ deriv (x_pole j) t
  let dc_t : Fin N → ℂ := fun j ↦ deriv (c j) t
  let A : Fin N → ℂ := poleAmpA k β c_t x_t
  have hsin_x (x : ℝ) (j : Fin N) : Complex.sin ((k : ℂ) * ((x : ℂ) - x_t j) / 2) ≠ 0 :=
    sin_half_mul_ne_zero_of_im_ne_zero hk.ne' (by simp [Complex.sub_im]; linarith [him j])
  have hut (x : ℝ) : deriv (fun s ↦ u x s) t = Complex.I * ∑ j : Fin N,
      (dc_t j * cotKernel k ((x : ℂ) - x_t j) -
        c_t j * dx_t j * cotKernelDeriv k ((x : ℂ) - x_t j)) := by
    have hd_sum :
        HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N, c j s * cotKernel k ((x : ℂ) - x_pole j s))
          (∑ j : Fin N, (dc_t j * cotKernel k ((x : ℂ) - x_t j) -
            c_t j * dx_t j * cotKernelDeriv k ((x : ℂ) - x_t j))) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hcot : HasDerivAt (fun s : ℝ ↦ cotKernel k ((x : ℂ) - x_pole j s))
          ((0 - dx_t j) * cotKernelDeriv k ((x : ℂ) - x_t j)) t := by
        simpa [Function.comp_def, smul_eq_mul] using
          (hasDerivAt_cotKernel (hsin_x x j)).scomp t
            ((hasDerivAt_const t (x : ℂ)).sub (hx_diff j).hasDerivAt)
      convert (hc_diff j).hasDerivAt.mul hcot using 1; ring
    rw [show (fun s ↦ u x s) = fun s ↦ (β : ℂ) +
        Complex.I * ∑ j : Fin N, c j s * cotKernel k ((x : ℂ) - x_pole j s) from
      funext fun s ↦ periodicPoleAnsatz_def k β (fun j ↦ c j s) (fun j ↦ x_pole j s) x,
      ((hasDerivAt_const t (β : ℂ)).fun_add (hd_sum.const_mul Complex.I)).deriv]
    ring
  have hux_fn (y : ℝ) : deriv (fun z ↦ u z t) y =
      Complex.I * ∑ j : Fin N, c_t j * cotKernelDeriv k ((y : ℂ) - x_t j) := by
    have hd_sum :
        HasDerivAt (fun z : ℝ ↦ ∑ j : Fin N, c_t j * cotKernel k ((z : ℂ) - x_t j))
          (∑ j : Fin N, c_t j * cotKernelDeriv k ((y : ℂ) - x_t j)) y := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      simpa [Function.comp_def, smul_eq_mul] using
        ((hasDerivAt_cotKernel (hsin_x y j)).scomp y
          ((HasDerivAt.ofReal_comp (hasDerivAt_id y)).sub_const (x_t j))).const_mul (c_t j)
    rw [show (fun z ↦ u z t) = fun z : ℝ ↦ (β : ℂ) +
        Complex.I * ∑ j : Fin N, c_t j * cotKernel k ((z : ℂ) - x_t j) from
      funext fun z ↦ periodicPoleAnsatz_def k β c_t x_t z,
      ((hasDerivAt_const y (β : ℂ)).fun_add (hd_sum.const_mul Complex.I)).deriv]
    ring
  have huxx (x : ℝ) : deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = Complex.I * ∑ j : Fin N,
      c_t j * (2 * (cotKernel k ((x : ℂ) - x_t j)) ^ 3 +
        ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k ((x : ℂ) - x_t j)) := by
    rw [funext hux_fn]
    have hd_sum :
        HasDerivAt (fun y : ℝ ↦ ∑ j : Fin N, c_t j * cotKernelDeriv k ((y : ℂ) - x_t j))
          (∑ j : Fin N, c_t j * (2 * (cotKernel k ((x : ℂ) - x_t j)) ^ 3 +
            ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k ((x : ℂ) - x_t j))) x := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      simpa [Function.comp_def, smul_eq_mul] using ((hasDerivAt_cotKernelDeriv (hsin_x x j)).scomp x
        ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).sub_const (x_t j))).const_mul (c_t j)
    rw [(hd_sum.const_mul Complex.I).deriv]
  have hR_eq (x : ℝ) : R_fn x =
      Complex.I * (Complex.I * ∑ j : Fin N, (dc_t j * cotKernel k ((x : ℂ) - x_t j) -
          c_t j * dx_t j * cotKernelDeriv k ((x : ℂ) - x_t j))) -
        Complex.I * ∑ j : Fin N, c_t j * (2 * (cotKernel k ((x : ℂ) - x_t j)) ^ 3 +
          ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k ((x : ℂ) - x_t j)) +
        Complex.I * ((β : ℂ) + Complex.I * ∑ j : Fin N, c_t j * cotKernel k ((x : ℂ) - x_t j)) *
          (2 * ∑ m : Fin N, A m * cotKernelDeriv k ((x : ℂ) - x_t m)) := by
    have hH_sub :
        deriv (fun y : ℝ ↦ (Complex.normSq (u y t) : ℂ)) x -
          Complex.I * matsunoHilbertPV (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x =
          2 * ∑ m : Fin N, A m * cotKernelDeriv k ((x : ℂ) - x_t m) := by
      dsimp only [u]
      rw [(hasDerivAt_normSq_periodicPoleAnsatz hk.ne' c_t x_t him x).deriv,
        matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz hk c_t x_t him x]
      linear_combination -(∑ m : Fin N, A m * cotKernelDeriv k ((x : ℂ) - x_t m) -
        ∑ m : Fin N, star (A m) * cotKernelDeriv k ((x : ℂ) - star (x_t m))) * Complex.I_sq
    dsimp only [R_fn]; rw [fnnlsResidual_apply, hut, huxx, hH_sub]
    dsimp only [u]; rw [periodicPoleAnsatz_def]
  have hR_cont : Continuous R_fn := by
    have hc1 (j : Fin N) : Continuous (fun y : ℝ ↦ cotKernel k ((y : ℂ) - x_t j)) :=
      continuous_cotKernel_of_im_ne_zero hk.ne' (him j).ne
    have hc2 (j : Fin N) : Continuous (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - x_t j)) :=
      continuous_cotKernelDeriv_real_of_im_ne_zero hk.ne' (him j).ne
    have hc_fn : Continuous (fun x : ℝ ↦
        Complex.I * (Complex.I * ∑ j : Fin N, (dc_t j * cotKernel k ((x : ℂ) - x_t j) -
            c_t j * dx_t j * cotKernelDeriv k ((x : ℂ) - x_t j))) -
          Complex.I * ∑ j : Fin N, c_t j * (2 * (cotKernel k ((x : ℂ) - x_t j)) ^ 3 +
            ((k ^ 2 / 2 : ℝ) : ℂ) * cotKernel k ((x : ℂ) - x_t j)) +
          Complex.I * ((β : ℂ) + Complex.I * ∑ j : Fin N, c_t j * cotKernel k ((x : ℂ) - x_t j)) *
            (2 * ∑ m : Fin N, A m * cotKernelDeriv k ((x : ℂ) - x_t m))) := by
      refine (((continuous_finsetSum _ fun j _ ↦
        ((hc1 j).const_mul (dc_t j)).sub ((hc2 j).const_mul (c_t j * dx_t j))).const_mul
        Complex.I).const_mul Complex.I).sub ((continuous_finsetSum _ fun j _ ↦
          ((((hc1 j).pow 3).const_mul 2).add ((hc1 j).const_mul _)).const_mul
            (c_t j)).const_mul Complex.I) |>.add
        (((((continuous_finsetSum _ fun j _ ↦ (hc1 j).const_mul (c_t j)).const_mul
          Complex.I).const_add (β : ℂ)).const_mul Complex.I).mul
          ((continuous_finsetSum _ fun m _ ↦ (hc2 m).const_mul (A m)).const_mul 2))
    exact hc_fn.congr fun x ↦ (hR_eq x).symm
  have hR_per : Function.Periodic R_fn (2 * (Real.pi / k)) := by
    intro y
    rw [hR_eq, hR_eq]
    have hp1 (j : Fin N) := cotKernel_periodic hk.ne' (x_t j) y
    have hp2 (j : Fin N) := cotKernelDeriv_periodic_real hk.ne' (x_t j) y
    simp only [hp1, hp2]
  let L : ℝ := Real.pi / k
  have hL : 0 < L := div_pos Real.pi_pos hk
  have hR_negL : R_fn (-L) = 0 := by
    have hseq : Tendsto (fun n : ℕ ↦ -L + L / ((n : ℝ) + 2)) Filter.atTop (𝓝 (-L)) := by
      have h0 : Tendsto (fun n : ℕ ↦ L / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    refine tendsto_nhds_unique (hR_cont.continuousAt.tendsto.comp hseq)
      (tendsto_const_nhds.congr (fun n ↦ ?_))
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < L / ((n : ℝ) + 2) := div_pos hL (by linarith)
    have hlt : L / ((n : ℝ) + 2) < L := div_lt_self hL (by linarith)
    exact (hR_Ioo _ ⟨by linarith, by linarith⟩).symm
  have hR_all : ∀ x : ℝ, R_fn x = 0 := by
    intro x
    let m : ℤ := Int.floor ((x + L) / (2 * L))
    let y : ℝ := x - (m : ℝ) * (2 * L)
    have hm1 : (m : ℝ) ≤ (x + L) / (2 * L) := Int.floor_le _
    have hm2 : (x + L) / (2 * L) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2L : 0 < 2 * L := by linarith
    have hy_lo : -L ≤ y := by
      have := (le_div_iff₀ h2L).mp hm1
      dsimp only [y]; linarith
    have hy_hi : y < L := by
      have := (div_lt_iff₀ h2L).mp hm2
      dsimp only [y]; linarith
    have hy0 : R_fn y = 0 := by
      rcases eq_or_lt_of_le hy_lo with hy_eq | hy_gt
      · rw [← hy_eq, hR_negL]
      · exact hR_Ioo y ⟨hy_gt, hy_hi⟩
    have hper_x : R_fn x = R_fn y := by
      have hx_eq : x = y + m • (2 * L) := by
        dsimp only [y]; rw [zsmul_eq_mul]; ring
      rw [hx_eq, hR_per.zsmul]
    rw [hper_x, hy0]
  exact prop4_1_pole_dynamics_matsunoHilbertPV hk hc_diff hx_diff him hdist hc_ne hR_all

/-! ### Unconditional Remark 4.2 rational pole bridges (`(4.9)`–`(4.11)`) -/

private lemma hasDerivAt_normSq_rationalPoleAnsatz {N : ℕ} (c x_pole : Fin N → ℂ)
    (him : ∀ j : Fin N, (x_pole j).im < 0) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ))
      (-∑ j : Fin N, (∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))) /
          ((y : ℂ) - x_pole j) ^ 2 -
        ∑ l : Fin N, star (∑ j : Fin N, c l * star (c j) / (x_pole l - star (x_pole j))) /
          ((y : ℂ) - star (x_pole l)) ^ 2) y := by
  have hdiff_im (j l : Fin N) : x_pole j - star (x_pole l) ≠ 0 := fun h0 ↦ by
    have him0 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him0
    linarith [him j, him l]
  have hne_pole (j : Fin N) (z : ℝ) : (z : ℂ) - x_pole j ≠ 0 := fun h0 ↦ by
    have him0 := congrArg Complex.im h0; simp at him0; linarith [him j]
  have hne_star (l : Fin N) (z : ℝ) : (z : ℂ) - star (x_pole l) ≠ 0 := fun h0 ↦ by
    have him0 := congrArg Complex.im h0; simp at him0; linarith [him l]
  let A : Fin N → ℂ := fun j ↦ ∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))
  have hnorm_eq (z : ℝ) :
      (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ) =
        ∑ j : Fin N, A j / ((z : ℂ) - x_pole j) +
          ∑ l : Fin N, star (A l) / ((z : ℂ) - star (x_pole l)) := by
    rw [Complex.normSq_eq_conj_mul_self, rationalPoleAnsatz_apply, map_sum]
    simp_rw [map_div₀, map_sub, Complex.conj_ofReal, ← Complex.star_def]
    rw [Finset.sum_mul_sum]
    have hsplit : (∑ l : Fin N, ∑ j : Fin N,
        (star (c l) / ((z : ℂ) - star (x_pole l))) * (c j / ((z : ℂ) - x_pole j))) =
        ∑ j : Fin N, ∑ l : Fin N,
          ((c j * star (c l) / (x_pole j - star (x_pole l))) / ((z : ℂ) - x_pole j) -
            (c j * star (c l) / (x_pole j - star (x_pole l))) / ((z : ℂ) - star (x_pole l))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hpart : ((z : ℂ) - x_pole j)⁻¹ - ((z : ℂ) - star (x_pole l))⁻¹ =
          (x_pole j - star (x_pole l)) *
            (((z : ℂ) - x_pole j)⁻¹ * ((z : ℂ) - star (x_pole l))⁻¹) := by
        rw [inv_sub_inv (hne_pole j z) (hne_star l z), div_eq_mul_inv, mul_inv,
          mul_comm ((z : ℂ) - x_pole j)⁻¹]
        ring
      calc (star (c l) / ((z : ℂ) - star (x_pole l))) * (c j / ((z : ℂ) - x_pole j))
          = (c j * star (c l)) *
              (((z : ℂ) - x_pole j)⁻¹ * ((z : ℂ) - star (x_pole l))⁻¹) := by ring
        _ = (c j * star (c l) / (x_pole j - star (x_pole l))) *
              ((x_pole j - star (x_pole l)) *
                (((z : ℂ) - x_pole j)⁻¹ * ((z : ℂ) - star (x_pole l))⁻¹)) := by
            rw [← mul_assoc (c j * star (c l) / (x_pole j - star (x_pole l))),
              div_mul_cancel₀ _ (hdiff_im j l), mul_assoc]
        _ = (c j * star (c l) / (x_pole j - star (x_pole l))) *
              (((z : ℂ) - x_pole j)⁻¹ - ((z : ℂ) - star (x_pole l))⁻¹) := by rw [← hpart]
        _ = (c j * star (c l) / (x_pole j - star (x_pole l))) / ((z : ℂ) - x_pole j) -
              (c j * star (c l) / (x_pole j - star (x_pole l))) / ((z : ℂ) - star (x_pole l)) := by
            ring
    rw [hsplit]
    simp_rw [Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [A]; rw [Finset.sum_div]
    · simp_rw [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [A]
      rw [star_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : star (c l * star (c j) / (x_pole l - star (x_pole j))) =
          -(c j * star (c l) / (x_pole j - star (x_pole l))) := by
        rw [star_div₀, star_mul, star_star, star_sub, star_star,
          ← neg_sub (x_pole j), div_neg]
      rw [hterm, neg_div]
  have hd1 : HasDerivAt (fun z : ℝ ↦ ∑ j : Fin N, A j / ((z : ℂ) - x_pole j))
      (-∑ j : Fin N, A j / ((y : ℂ) - x_pole j) ^ 2) y := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    refine ((hasDerivAt_const y (A j)).div
      ((hasDerivAt_id' y).ofReal_comp.sub_const (x_pole j)) (hne_pole j y)).congr_deriv ?_
    push_cast; field_simp [hne_pole j y]; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ ∑ l : Fin N, star (A l) / ((z : ℂ) - star (x_pole l)))
      (-∑ l : Fin N, star (A l) / ((y : ℂ) - star (x_pole l)) ^ 2) y := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    refine ((hasDerivAt_const y (star (A l))).div
      ((hasDerivAt_id' y).ofReal_comp.sub_const (star (x_pole l))) (hne_star l y)).congr_deriv ?_
    push_cast; field_simp [hne_star l y]; ring
  refine ((hd1.fun_add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by dsimp only; exact hnorm_eq z)).congr_deriv ?_
  ring

private lemma hasMatsunoHilbertPVAt_inv_sub_sq {a : ℂ} (ha : a.im < 0) (x : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ ((y : ℂ) - a)⁻¹ ^ 2) x
      (Complex.I * ((x : ℂ) - a)⁻¹ ^ 2) := by
  let g : ℂ → ℂ := fun z ↦ (z - a)⁻¹ ^ 2
  have hne {z : ℂ} (hz : 0 ≤ z.im) : z - a ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hdiff : DifferentiableOn ℂ g {z : ℂ | z - a ≠ 0} :=
    ((differentiable_id.sub (differentiable_const a)).differentiableOn.inv fun _ h ↦ h).pow 2
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im} := hdiff.continuousOn.mono fun _ hz ↦ hne hz
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} :=
    hdiff.mono fun _ hz ↦ hne (le_of_lt hz)
  have hg_at : DifferentiableAt ℂ g (x : ℂ) :=
    hdiff.differentiableAt (((continuous_id.sub continuous_const).isOpen_preimage _
      isOpen_ne).mem_nhds (hne (by simp)))
  let δ : ℝ := -a.im
  have hδ : 0 < δ := neg_pos.mpr ha
  let C : ℝ := δ⁻¹ + ‖a‖ * δ⁻¹ ^ 2
  have hg_dec : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ * ‖g z‖ ≤ C := fun z hz ↦ by
    have hza : δ ≤ ‖z - a‖ := by
      have him := Complex.abs_im_le_norm (z - a)
      have hsub : δ ≤ (z - a).im := by simp [δ, hz]
      exact hsub.trans (le_trans (le_abs_self _) him)
    have hnorm : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    have hza_pos : 0 < ‖z - a‖ := lt_of_lt_of_le hδ hza
    rw [show ‖g z‖ = ‖z - a‖⁻¹ ^ 2 by simp [g]]
    calc ‖z‖ * ‖z - a‖⁻¹ ^ 2 ≤ (‖z - a‖ + ‖a‖) * ‖z - a‖⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = ‖z - a‖⁻¹ + ‖a‖ * ‖z - a‖⁻¹ ^ 2 := by field_simp [hza_pos.ne']
      _ ≤ δ⁻¹ + ‖a‖ * δ⁻¹ ^ 2 := by gcongr
  exact hasMatsunoHilbertPVAt_of_decay_upperHalfPlane hg_cont hg_diff hg_at ⟨C, hg_dec⟩

private lemma hasMatsunoHilbertPVAt_sum_fin {ι : Type*} (s : Finset ι)
    {u : ι → ℝ → ℂ} {v : ι → ℂ} {x : ℝ} (hcont : ∀ i ∈ s, Continuous (u i))
    (hu : ∀ i ∈ s, HasMatsunoHilbertPVAt (u i) x (v i)) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ ∑ i ∈ s, u i y) x (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMatsunoHilbertPVAt_zero x
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasMatsunoHilbertPVAt_add (hcont a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))
      (hu a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)))

private lemma continuous_inv_sub_sq {a : ℂ} (ha : a.im ≠ 0) :
    Continuous (fun y : ℝ ↦ ((y : ℂ) - a)⁻¹ ^ 2) := by
  have hne (y : ℝ) : (y : ℂ) - a ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    exact ha him
  exact ((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).pow 2

private lemma norm_inv_sub_sq_decay {a : ℂ} (ha : a.im ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, (1 + |y|) * ‖((y : ℂ) - a)⁻¹ ^ 2‖ ≤ C := by
  let δ : ℝ := |a.im|
  have hδ : 0 < δ := abs_pos.mpr ha
  refine ⟨δ⁻¹ ^ 2 + δ⁻¹ + ‖a‖ * δ⁻¹ ^ 2, by positivity, fun y ↦ ?_⟩
  have hya : δ ≤ ‖(y : ℂ) - a‖ := by
    have him := Complex.abs_im_le_norm ((y : ℂ) - a)
    simpa [δ] using him
  have hya_pos : 0 < ‖(y : ℂ) - a‖ := lt_of_lt_of_le hδ hya
  have hynorm : |y| ≤ ‖(y : ℂ) - a‖ + ‖a‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le ((y : ℂ) - a) a
  rw [norm_pow, norm_inv]
  have h1 : ‖(y : ℂ) - a‖⁻¹ ^ 2 ≤ δ⁻¹ ^ 2 := by gcongr
  have h2 : |y| * ‖(y : ℂ) - a‖⁻¹ ^ 2 ≤ δ⁻¹ + ‖a‖ * δ⁻¹ ^ 2 := by
    calc |y| * ‖(y : ℂ) - a‖⁻¹ ^ 2
        ≤ (‖(y : ℂ) - a‖ + ‖a‖) * ‖(y : ℂ) - a‖⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hynorm (by positivity)
      _ = ‖(y : ℂ) - a‖⁻¹ + ‖a‖ * ‖(y : ℂ) - a‖⁻¹ ^ 2 := by field_simp [hya_pos.ne']
      _ ≤ δ⁻¹ + ‖a‖ * δ⁻¹ ^ 2 := by gcongr
  rw [add_mul, one_mul]
  linarith

/-- Real-line principal-value Hilbert transform `(1.1b)` (`matsunoHilbertPV`) of `(|u|^2)_x`
for the rational pole ansatz `(4.9)`. -/
theorem matsunoHilbertPV_normSq_deriv_rationalPoleAnsatz {N : ℕ} (c x_pole : Fin N → ℂ)
    (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ)) y) x =
      -Complex.I * ∑ j : Fin N,
          (∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))) /
            ((x : ℂ) - x_pole j) ^ 2 +
        Complex.I * ∑ l : Fin N,
          star (∑ j : Fin N, c l * star (c j) / (x_pole l - star (x_pole j))) /
            ((x : ℂ) - star (x_pole l)) ^ 2 := by
  let A : Fin N → ℂ := fun j ↦ ∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))
  have h1 : HasMatsunoHilbertPVAt
      (fun y : ℝ ↦ ∑ j : Fin N, (-A j) * ((y : ℂ) - x_pole j)⁻¹ ^ 2) x
      (∑ j : Fin N, (-A j) * (Complex.I * ((x : ℂ) - x_pole j)⁻¹ ^ 2)) :=
    hasMatsunoHilbertPVAt_sum_fin Finset.univ
      (u := fun j y ↦ (-A j) * ((y : ℂ) - x_pole j)⁻¹ ^ 2)
      (fun j _ ↦ (continuous_inv_sub_sq (him j).ne).const_mul (-A j))
      (fun j _ ↦ hasMatsunoHilbertPVAt_const_mul (-A j)
        (hasMatsunoHilbertPVAt_inv_sub_sq (him j) x))
  have h2_term (l : Fin N) : HasMatsunoHilbertPVAt (fun y : ℝ ↦ ((y : ℂ) - star (x_pole l))⁻¹ ^ 2)
      x (-Complex.I * ((x : ℂ) - star (x_pole l))⁻¹ ^ 2) := by
    have hs := hasMatsunoHilbertPVAt_star (continuous_inv_sub_sq (him l).ne)
      (hasMatsunoHilbertPVAt_inv_sub_sq (him l) x)
    have hfn : (fun y : ℝ ↦ star (((y : ℂ) - x_pole l)⁻¹ ^ 2)) =
        fun y : ℝ ↦ ((y : ℂ) - star (x_pole l))⁻¹ ^ 2 := by
      ext y; simp [star_pow]
    have hval : star (Complex.I * ((x : ℂ) - x_pole l)⁻¹ ^ 2) =
        -Complex.I * ((x : ℂ) - star (x_pole l))⁻¹ ^ 2 := by
      simp [star_mul, star_pow, mul_comm]
    rwa [hfn, hval] at hs
  have h2 : HasMatsunoHilbertPVAt
      (fun y : ℝ ↦ ∑ l : Fin N, (-star (A l)) * ((y : ℂ) - star (x_pole l))⁻¹ ^ 2) x
      (∑ l : Fin N, (-star (A l)) * (-Complex.I * ((x : ℂ) - star (x_pole l))⁻¹ ^ 2)) :=
    hasMatsunoHilbertPVAt_sum_fin Finset.univ
      (u := fun l y ↦ (-star (A l)) * ((y : ℂ) - star (x_pole l))⁻¹ ^ 2)
      (fun l _ ↦ (continuous_inv_sub_sq (by simp [(him l).ne])).const_mul (-star (A l)))
      (fun l _ ↦ hasMatsunoHilbertPVAt_const_mul (-star (A l)) (h2_term l))
  have htot := hasMatsunoHilbertPVAt_add
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_inv_sub_sq (him j).ne).const_mul (-A j))
    (continuous_finsetSum Finset.univ fun l _ ↦
      (continuous_inv_sub_sq (by simp [(him l).ne])).const_mul (-star (A l)))
    h1 h2
  have hfn : (fun y : ℝ ↦ deriv (fun z : ℝ ↦
      (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ)) y) =
      fun y : ℝ ↦ (∑ j : Fin N, (-A j) * ((y : ℂ) - x_pole j)⁻¹ ^ 2) +
        ∑ l : Fin N, (-star (A l)) * ((y : ℂ) - star (x_pole l))⁻¹ ^ 2 := by
    ext y; rw [(hasDerivAt_normSq_rationalPoleAnsatz c x_pole him y).deriv, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]; ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]; ring
  rw [hfn, htot.eq, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]; ring
  · refine Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]; ring

/-- Canonical Cauchy principal-value Hilbert transform `hilbertTransform`
(`-Complex.hilbertTransformPV`) of `(|u|^2)_x` for the rational pole ansatz `(4.9)`. -/
theorem hilbertTransform_normSq_deriv_rationalPoleAnsatz {N : ℕ} (c x_pole : Fin N → ℂ)
    (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ) :
    hilbertTransform (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ)) y) x =
      -Complex.I * ∑ j : Fin N,
          (∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))) /
            ((x : ℂ) - x_pole j) ^ 2 +
        Complex.I * ∑ l : Fin N,
          star (∑ j : Fin N, c l * star (c j) / (x_pole l - star (x_pole j))) /
            ((x : ℂ) - star (x_pole l)) ^ 2 := by
  let A : Fin N → ℂ := fun j ↦ ∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))
  let g : ℝ → ℂ := fun y ↦
    deriv (fun z : ℝ ↦ (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ)) y
  have hg_eq : g = fun y : ℝ ↦
      -(∑ j : Fin N, A j * ((y : ℂ) - x_pole j)⁻¹ ^ 2) -
        ∑ l : Fin N, star (A l) * ((y : ℂ) - star (x_pole l))⁻¹ ^ 2 := by
    ext y; rw [show g y = _ from (hasDerivAt_normSq_rationalPoleAnsatz c x_pole him y).deriv]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]
    · refine Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, div_eq_mul_inv]
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_inv_sub_sq (him j).ne)).neg.sub
      (continuous_finsetSum Finset.univ fun l _ ↦
        continuous_const.mul (continuous_inv_sub_sq (by simp [(him l).ne])))
  have hne_im {a : ℂ} (ha : a.im ≠ 0) : (x : ℂ) - a ≠ 0 := fun h0 ↦ by
    have him0 := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him0
    exact ha him0
  have hg_diff : DifferentiableAt ℝ g x := by
    rw [hg_eq]
    have hinv_diff {a : ℂ} (ha : a.im ≠ 0) :
        DifferentiableAt ℝ (fun y : ℝ ↦ ((y : ℂ) - a)⁻¹ ^ 2) x :=
      ((((hasDerivAt_id' x).ofReal_comp.sub_const a).differentiableAt).inv (hne_im ha)).pow 2
    exact (DifferentiableAt.fun_sum fun j _ ↦ (hinv_diff (him j).ne).const_mul (A j)).neg.sub
      (DifferentiableAt.fun_sum fun l _ ↦
        (hinv_diff (by simp [(him l).ne])).const_mul (star (A l)))
  have hbd_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, (1 + |y|) * ‖g y‖ ≤ C := by
    choose C₁ hC₁_nn hC₁ using fun j : Fin N ↦ norm_inv_sub_sq_decay (him j).ne
    choose C₂ hC₂_nn hC₂ using fun l : Fin N ↦ norm_inv_sub_sq_decay (a := star (x_pole l))
      (by simp [(him l).ne])
    let C : ℝ := (∑ j : Fin N, ‖A j‖ * C₁ j) + ∑ l : Fin N, ‖A l‖ * C₂ l
    refine ⟨C, add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hC₁_nn j))
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _) (hC₂_nn l)), fun y ↦ ?_⟩
    rw [hg_eq]
    have htri := norm_sub_le (-(∑ j : Fin N, A j * ((y : ℂ) - x_pole j)⁻¹ ^ 2))
      (∑ l : Fin N, star (A l) * ((y : ℂ) - star (x_pole l))⁻¹ ^ 2)
    rw [norm_neg] at htri
    have h_mul := mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))) (by positivity : 0 ≤ 1 + |y|)
    refine h_mul.trans ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun l _ ↦ ?_)
    · rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hC₁ j y) (norm_nonneg _)
    · rw [norm_mul, norm_star, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hC₂ l y) (norm_nonneg _)
  obtain ⟨C, hC_nn, hC_bd⟩ := hbd_sum
  have hint_on : IntegrableOn (fun y : ℝ ↦ g y / ((y - x : ℝ) : ℂ)) {y : ℝ | 1 ≤ |x - y|} :=
    integrableOn_div_sub_of_decay hC_nn hg_cont hC_bd x
  rw [← matsunoHilbertPV_eq_hilbertTransform_of_differentiableAt_of_integrableOn hg_cont hg_diff
    hint_on, matsunoHilbertPV_normSq_deriv_rationalPoleAnsatz c x_pole him x]

private lemma hPlus_rationalPoleAnsatz_eq {N : ℕ} (c x_pole : Fin N → ℂ)
    (him : ∀ j : Fin N, (x_pole j).im < 0) (H : (ℝ → ℂ) → ℝ → ℂ) (x : ℝ)
    (hH_val : H (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ)) y) x =
      -Complex.I * ∑ j : Fin N,
          (∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))) /
            ((x : ℂ) - x_pole j) ^ 2 +
        Complex.I * ∑ l : Fin N,
          star (∑ j : Fin N, c l * star (c j) / (x_pole l - star (x_pole j))) /
            ((x : ℂ) - star (x_pole l)) ^ 2) :
    deriv (fun y : ℝ ↦
        (Complex.normSq (rationalPoleAnsatz c x_pole (y : ℂ)) : ℂ)) x -
      Complex.I * H (fun y ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (rationalPoleAnsatz c x_pole (z : ℂ)) : ℂ)) y) x =
      -2 * ∑ j : Fin N, (∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))) /
        ((x : ℂ) - x_pole j) ^ 2 := by
  rw [(hasDerivAt_normSq_rationalPoleAnsatz c x_pole him x).deriv, hH_val]
  let S₁ : ℂ := ∑ j : Fin N, (∑ l : Fin N, c j * star (c l) / (x_pole j - star (x_pole l))) /
    ((x : ℂ) - x_pole j) ^ 2
  let S₂ : ℂ := ∑ l : Fin N,
    star (∑ j : Fin N, c l * star (c j) / (x_pole l - star (x_pole j))) /
      ((x : ℂ) - star (x_pole l)) ^ 2
  change -S₁ - S₂ - Complex.I * (-Complex.I * S₁ + Complex.I * S₂) = -2 * S₁
  linear_combination (S₁ - S₂) * Complex.I_sq

/-- Unconditional Remark 4.2 (`(4.9)`–`(4.11)`) with `matsunoHilbertPV` (`(1.1b)`). -/
theorem remark4_2_rational_pole_dynamics_matsunoHilbertPV {N : ℕ} (c x_pole : Fin N → ℝ → ℂ)
    (t : ℝ) (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0) (hx_im : ∀ j : Fin N, (x_pole j t).im < 0)
    (hx_inj : Function.Injective (fun j : Fin N ↦ x_pole j t))
    (hres : ∀ x : ℝ, fnnlsResidual matsunoHilbertPV
      (fun y s ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) x t = 0) :
    (∀ j : Fin N, deriv (x_pole j) t = (2 * Complex.I / c j t) *
        ∑ l ∈ Finset.univ.erase j, c l t / (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N, deriv (c j) t = 2 * Complex.I *
        ∑ l ∈ Finset.univ.erase j, (c j t - c l t) / (x_pole j t - x_pole l t) ^ 2) ∧
    (∀ j : Fin N, 1 + Complex.I * c j t *
      ∑ l : Fin N, star (c l t) / (x_pole j t - star (x_pole l t)) = 0) :=
  remark4_2_rational_pole_dynamics c x_pole matsunoHilbertPV t hc_diff hx_diff hc_ne hx_im hx_inj
    hres fun x ↦ hPlus_rationalPoleAnsatz_eq (fun j ↦ c j t) (fun j ↦ x_pole j t) hx_im
      matsunoHilbertPV x
      (matsunoHilbertPV_normSq_deriv_rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t)
        hx_im x)

/-- Unconditional Remark 4.2 (`(4.9)`–`(4.11)`) with the canonical `hilbertTransform`. -/
theorem remark4_2_rational_pole_dynamics_hilbertTransform {N : ℕ} (c x_pole : Fin N → ℝ → ℂ)
    (t : ℝ) (hc_diff : ∀ j : Fin N, DifferentiableAt ℝ (c j) t)
    (hx_diff : ∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t)
    (hc_ne : ∀ j : Fin N, c j t ≠ 0) (hx_im : ∀ j : Fin N, (x_pole j t).im < 0)
    (hx_inj : Function.Injective (fun j : Fin N ↦ x_pole j t))
    (hres : ∀ x : ℝ, fnnlsResidual hilbertTransform
      (fun y s ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) x t = 0) :
    (∀ j : Fin N, deriv (x_pole j) t = (2 * Complex.I / c j t) *
        ∑ l ∈ Finset.univ.erase j, c l t / (x_pole j t - x_pole l t)) ∧
    (∀ j : Fin N, deriv (c j) t = 2 * Complex.I *
        ∑ l ∈ Finset.univ.erase j, (c j t - c l t) / (x_pole j t - x_pole l t) ^ 2) ∧
    (∀ j : Fin N, 1 + Complex.I * c j t *
      ∑ l : Fin N, star (c l t) / (x_pole j t - star (x_pole l t)) = 0) :=
  remark4_2_rational_pole_dynamics c x_pole hilbertTransform t hc_diff hx_diff hc_ne hx_im hx_inj
    hres fun x ↦ hPlus_rationalPoleAnsatz_eq (fun j ↦ c j t) (fun j ↦ x_pole j t) hx_im
      hilbertTransform x
      (hilbertTransform_normSq_deriv_rationalPoleAnsatz (fun j ↦ c j t) (fun j ↦ x_pole j t)
        hx_im x)

/-! ### Non-vacuity of Proposition 4.1 / Remark 4.2 and `matsunoHilbertPV` `(4.3)`–`(4.4)` -/

private def poleWitnessC (_ : Fin 2) (_ : ℝ) : ℂ := 1

private def poleWitnessX (j : Fin 2) (t : ℝ) : ℂ :=
  (if j = 0 then 0 else (Real.pi : ℂ)) - Complex.I * (Real.log 2 : ℂ) -
    (4 / 15 : ℂ) * (t : ℂ)

private lemma poleWitnessX_zero (s : ℝ) :
    poleWitnessX 0 s = -Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (s : ℂ) := by
  simp [poleWitnessX]

private lemma poleWitnessX_one (s : ℝ) :
    poleWitnessX 1 s = (Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) -
      (4 / 15 : ℂ) * (s : ℂ) := by
  simp [poleWitnessX]

private lemma poleWitnessX_hasDeriv (j : Fin 2) (t : ℝ) :
    HasDerivAt (poleWitnessX j) (-(4 / 15 : ℂ)) t := by
  have hc : HasDerivAt (fun _ : ℝ ↦ (if j = 0 then 0 else (Real.pi : ℂ)) -
      Complex.I * (Real.log 2 : ℂ)) 0 t := hasDerivAt_const t _
  have hl : HasDerivAt (fun s : ℝ ↦ (4 / 15 : ℂ) * (s : ℂ)) (4 / 15 : ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (4 / 15 : ℂ)
  change HasDerivAt (fun s : ℝ ↦ (if j = 0 then 0 else (Real.pi : ℂ)) -
      Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (s : ℂ)) (-(4 / 15 : ℂ)) t
  simpa using hc.fun_sub hl

private lemma poleWitnessX_im_neg (j : Fin 2) (t : ℝ) : (poleWitnessX j t).im < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [poleWitnessX, show (4 / 15 : ℂ) * (t : ℂ) = ((4 / 15 * t : ℝ) : ℂ) by push_cast; rfl]
  split_ifs <;> simp only [Complex.sub_im, Complex.ofReal_im, Complex.neg_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub] <;> linarith

private lemma poleWitnessFin2 (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma poleWitnessX_dist (j l : Fin 2) (hjl : j ≠ l) (t : ℝ) :
    Complex.sin (((1 : ℝ) : ℂ) * (poleWitnessX j t - poleWitnessX l t) / 2) ≠ 0 := by
  rcases poleWitnessFin2 j with rfl | rfl <;> rcases poleWitnessFin2 l with rfl | rfl
  · exact absurd rfl hjl
  · rw [poleWitnessX_zero, poleWitnessX_one, show ((1 : ℝ) : ℂ) *
        ((-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ)) -
          ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ))) / 2 =
        -((Real.pi : ℂ) / 2) by push_cast; ring, Complex.sin_neg, Complex.sin_pi_div_two]
    norm_num
  · rw [poleWitnessX_one, poleWitnessX_zero, show ((1 : ℝ) : ℂ) *
        (((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ)) -
          (-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * (t : ℂ))) / 2 =
        (Real.pi : ℂ) / 2 by push_cast; ring, Complex.sin_pi_div_two]
    norm_num
  · exact absurd rfl hjl

private lemma cotKernel_one_neg_two_I_log2' :
    cotKernel 1 (-2 * Complex.I * (Real.log 2 : ℂ)) = (5 / 6 : ℂ) * Complex.I := by
  rw [cotKernel_def, show ((1 : ℝ) : ℂ) * (-2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
      -Complex.I * (Real.log 2 : ℂ) by push_cast; ring, mul_div_assoc,
    ← Complex.cot_eq_cos_div_sin, Complex.cot_eq_exp_ratio]
  have hexp : Complex.exp (2 * Complex.I * (-Complex.I * (Real.log 2 : ℂ))) = 4 := by
    rw [show 2 * Complex.I * (-Complex.I * (Real.log 2 : ℂ)) =
        -(2 * Complex.I ^ 2 * (Real.log 2 : ℂ)) by ring, Complex.I_sq,
      show -(2 * (-1 : ℂ) * (Real.log 2 : ℂ)) = ((2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; simp,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]; push_cast; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

private lemma cotKernel_one_pi_sub_two_I_log2' :
    cotKernel 1 ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) =
      (3 / 10 : ℂ) * Complex.I := by
  rw [cotKernel_def,
    show ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
      (Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ) by push_cast; ring,
    mul_div_assoc, ← Complex.cot_eq_cos_div_sin, Complex.cot_eq_exp_ratio]
  have hexp :
      Complex.exp (2 * Complex.I * ((Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ))) = -4 := by
    rw [show 2 * Complex.I * ((Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ)) =
        ((Real.pi : ℂ) * Complex.I) - 2 * Complex.I ^ 2 * (Real.log 2 : ℂ) by ring, Complex.I_sq,
      show ((Real.pi : ℂ) * Complex.I) - 2 * (-1 : ℂ) * (Real.log 2 : ℂ) =
        ((Real.pi : ℂ) * Complex.I) + ((2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; simp,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hexp]; push_cast; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

private lemma poleWitness_amp_eq_I (j : Fin 2) :
    poleAmpA 1 (-2 / 15) (fun i ↦ poleWitnessC i 0) (fun i ↦ poleWitnessX i 0) j =
      Complex.I := by
  rw [poleAmpA_def, Fin.sum_univ_two]
  have h00 : poleWitnessX 0 0 - star (poleWitnessX 0 0) = -2 * Complex.I * (Real.log 2 : ℂ) := by
    simp only [poleWitnessX_zero, Complex.star_def, map_sub, map_mul, map_neg, map_div₀,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have h11 : poleWitnessX 1 0 - star (poleWitnessX 1 0) = -2 * Complex.I * (Real.log 2 : ℂ) := by
    simp only [poleWitnessX_one, Complex.star_def, map_sub, map_mul, map_div₀, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have h10 : poleWitnessX 1 0 - star (poleWitnessX 0 0) =
      (Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ) := by
    simp only [poleWitnessX_one, poleWitnessX_zero, Complex.star_def, map_sub, map_mul, map_neg,
      map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have h01 : poleWitnessX 0 0 - star (poleWitnessX 1 0) =
      -((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ)) := by
    simp only [poleWitnessX_zero, poleWitnessX_one, Complex.star_def, map_sub, map_mul, map_div₀,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hneg_pi : cotKernel 1 (-((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ))) =
      (3 / 10 : ℂ) * Complex.I := by
    have heq : -(cotKernel 1 ((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ))) =
        cotKernel 1 ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) := by
      rw [cotKernel_def, cotKernel_def,
        show ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) + 2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
          (Real.pi : ℂ) / 2 + Complex.I * (Real.log 2 : ℂ) by push_cast; ring,
        show ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) - 2 * Complex.I * (Real.log 2 : ℂ)) / 2 =
          (Real.pi : ℂ) / 2 - Complex.I * (Real.log 2 : ℂ) by push_cast; ring,
        Complex.sin_add, Complex.cos_add, Complex.sin_sub, Complex.cos_sub,
        Complex.sin_pi_div_two, Complex.cos_pi_div_two]
      ring
    rw [cotKernel_neg, heq, cotKernel_one_pi_sub_two_I_log2']
  rcases poleWitnessFin2 j with rfl | rfl <;> dsimp only [poleWitnessC] <;>
    simp only [star_one, mul_one]
  · rw [h00, h01, cotKernel_one_neg_two_I_log2', hneg_pi]; push_cast; ring
  · rw [h10, h11, cotKernel_one_neg_two_I_log2', cotKernel_one_pi_sub_two_I_log2']; push_cast; ring

private lemma poleWitness_cot_pair_cancel (z : ℂ)
    (hz0 : Complex.sin (z / 2) ≠ 0) (hz1 : Complex.sin ((z - Real.pi) / 2) ≠ 0) :
    cotKernel 1 (z - Real.pi) * cotKernelDeriv 1 z +
      cotKernel 1 z * cotKernelDeriv 1 (z - Real.pi) = 0 := by
  have hsin_shift : Complex.sin ((z - Real.pi) / 2) = -Complex.cos (z / 2) := by
    rw [show (z - Real.pi) / 2 = z / 2 - Real.pi / 2 by ring, Complex.sin_sub_pi_div_two]
  have hcos_shift : Complex.cos ((z - Real.pi) / 2) = Complex.sin (z / 2) := by
    rw [show (z - Real.pi) / 2 = z / 2 - Real.pi / 2 by ring, Complex.cos_sub_pi_div_two]
  have hc : Complex.cos (z / 2) ≠ 0 := by simpa [hsin_shift] using hz1
  have h0_mul : cotKernel 1 (z - Real.pi) = -(1 / 4 : ℂ) / cotKernel 1 z := by
    rw [cotKernel_def, cotKernel_def, Complex.ofReal_one, one_mul, hsin_shift, hcos_shift]
    push_cast; field_simp [hz0, hc]; ring
  have hcz : cotKernel 1 z ≠ 0 := by
    rw [cotKernel_def, Complex.ofReal_one, one_mul]
    exact div_ne_zero (mul_ne_zero (by norm_num) hc) hz0
  rw [cotKernelDeriv_eq_neg_sq (k := 1) (by simpa using hz0),
    cotKernelDeriv_eq_neg_sq (k := 1) (by simpa using hz1), h0_mul]
  push_cast; field_simp [hcz]; ring

private lemma poleWitness_sol_matsuno (x : ℝ) :
    fnnlsResidual matsunoHilbertPV
      (fun y s ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j s)
        (fun j ↦ poleWitnessX j s) y) x 0 = 0 := by
  let z₀ : ℂ := (x : ℂ) - poleWitnessX 0 0; let z₁ : ℂ := (x : ℂ) - poleWitnessX 1 0
  have hsin_y (y : ℝ) (j : Fin 2) :
      Complex.sin (((1 : ℝ) : ℂ) * ((y : ℂ) - poleWitnessX j 0) / 2) ≠ 0 :=
    sin_half_mul_ne_zero_of_im_ne_zero (by norm_num)
      (by simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
          linarith [poleWitnessX_im_neg j 0])
  have hu_t : deriv (fun s ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j s)
      (fun j ↦ poleWitnessX j s) x) 0 =
      Complex.I * ((4 / 15 : ℂ) * cotKernelDeriv 1 z₀ + (4 / 15 : ℂ) * cotKernelDeriv 1 z₁) := by
    have hd (j : Fin 2) : HasDerivAt (fun s : ℝ ↦ cotKernel 1 ((x : ℂ) - poleWitnessX j s))
        ((4 / 15 : ℂ) * cotKernelDeriv 1 ((x : ℂ) - poleWitnessX j 0)) 0 := by
      refine ((hasDerivAt_cotKernel (hsin_y x j)).scomp 0
        ((hasDerivAt_const 0 (x : ℂ)).fun_sub (poleWitnessX_hasDeriv j 0))).congr_deriv ?_
      simp [smul_eq_mul]
    rw [show (fun s ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j s)
        (fun j ↦ poleWitnessX j s) x) = fun s ↦ ((-2 / 15 : ℝ) : ℂ) +
        Complex.I * (cotKernel 1 ((x : ℂ) - poleWitnessX 0 s) +
          cotKernel 1 ((x : ℂ) - poleWitnessX 1 s)) from
      funext fun s ↦ by simp [periodicPoleAnsatz_def, Fin.sum_univ_two, poleWitnessC]]
    exact ((hasDerivAt_const 0 _).fun_add ((hd 0 |>.fun_add (hd 1)).const_mul Complex.I)
      |>.congr_deriv (by ring)).deriv
  have hu_x (y : ℝ) : deriv (fun z : ℝ ↦ periodicPoleAnsatz 1 (-2 / 15)
      (fun j ↦ poleWitnessC j 0) (fun j ↦ poleWitnessX j 0) z) y =
      Complex.I * (cotKernelDeriv 1 ((y : ℂ) - poleWitnessX 0 0) +
        cotKernelDeriv 1 ((y : ℂ) - poleWitnessX 1 0)) := by
    have hd (j : Fin 2) : HasDerivAt (fun z : ℝ ↦ cotKernel 1 ((z : ℂ) - poleWitnessX j 0))
        (cotKernelDeriv 1 ((y : ℂ) - poleWitnessX j 0)) y := by
      simpa [Function.comp_def, smul_eq_mul] using (hasDerivAt_cotKernel (hsin_y y j)).scomp y
        ((hasDerivAt_id' y).ofReal_comp.sub_const (poleWitnessX j 0))
    rw [show (fun z : ℝ ↦ periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j 0)
        (fun j ↦ poleWitnessX j 0) z) = fun z : ℝ ↦ ((-2 / 15 : ℝ) : ℂ) +
        Complex.I * (cotKernel 1 ((z : ℂ) - poleWitnessX 0 0) +
          cotKernel 1 ((z : ℂ) - poleWitnessX 1 0)) from
      funext fun z ↦ by simp [periodicPoleAnsatz_def, Fin.sum_univ_two, poleWitnessC]]
    exact ((hasDerivAt_const y _).fun_add ((hd 0 |>.fun_add (hd 1)).const_mul Complex.I)
      |>.congr_deriv (by ring)).deriv
  have hu_xx : deriv (fun y ↦ deriv (fun z ↦ periodicPoleAnsatz 1 (-2 / 15)
      (fun j ↦ poleWitnessC j 0) (fun j ↦ poleWitnessX j 0) z) y) x =
      Complex.I * ((2 * cotKernel 1 z₀ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₀) +
        (2 * cotKernel 1 z₁ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₁)) := by
    rw [funext hu_x]
    have hd (j : Fin 2) : HasDerivAt (fun y : ℝ ↦ cotKernelDeriv 1 ((y : ℂ) - poleWitnessX j 0))
        (2 * cotKernel 1 ((x : ℂ) - poleWitnessX j 0) ^ 3 +
          (1 / 2 : ℂ) * cotKernel 1 ((x : ℂ) - poleWitnessX j 0)) x := by
      simpa [Function.comp_def, smul_eq_mul, Complex.ofReal_one, one_pow] using
        (hasDerivAt_cotKernelDeriv (hsin_y x j)).scomp x
          ((hasDerivAt_id' x).ofReal_comp.sub_const (poleWitnessX j 0))
    exact ((hd 0 |>.fun_add (hd 1)).const_mul Complex.I).deriv
  have hnorm : deriv (fun y : ℝ ↦ (Complex.normSq (periodicPoleAnsatz 1 (-2 / 15)
        (fun j ↦ poleWitnessC j 0) (fun j ↦ poleWitnessX j 0) y) : ℂ)) x -
      Complex.I * matsunoHilbertPV (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq
        (periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j 0)
          (fun j ↦ poleWitnessX j 0) z) : ℂ)) y) x =
      2 * Complex.I * (cotKernelDeriv 1 z₀ + cotKernelDeriv 1 z₁) := by
    rw [(hasDerivAt_normSq_periodicPoleAnsatz (by norm_num) (fun j ↦ poleWitnessC j 0)
        (fun j ↦ poleWitnessX j 0) (fun j ↦ poleWitnessX_im_neg j 0) x).deriv,
      matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz (by norm_num)
        (fun j ↦ poleWitnessC j 0) (fun j ↦ poleWitnessX j 0) (fun j ↦ poleWitnessX_im_neg j 0) x,
      Fin.sum_univ_two, Fin.sum_univ_two, poleWitness_amp_eq_I 0, poleWitness_amp_eq_I 1,
      show star Complex.I = -Complex.I by simp]
    linear_combination -(Complex.I * (cotKernelDeriv 1 z₀ + cotKernelDeriv 1 z₁) +
      Complex.I * (cotKernelDeriv 1 ((x : ℂ) - star (poleWitnessX 0 0)) +
        cotKernelDeriv 1 ((x : ℂ) - star (poleWitnessX 1 0)))) * Complex.I_sq
  have hz1_eq : z₁ = z₀ - Real.pi := by
    dsimp only [z₀, z₁]; rw [poleWitnessX_zero, poleWitnessX_one]; ring
  have hpair := poleWitness_cot_pair_cancel z₀ (by simpa using hsin_y x 0)
    (by simpa [← hz1_eq] using hsin_y x 1)
  rw [← hz1_eq] at hpair
  have h0 := cotKernelDeriv_eq_neg_sq (hsin_y x 0)
  have h1 := cotKernelDeriv_eq_neg_sq (hsin_y x 1)
  have hu0 : periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j 0)
      (fun j ↦ poleWitnessX j 0) x =
      (-2 / 15 : ℂ) + Complex.I * (cotKernel 1 z₀ + cotKernel 1 z₁) := by
    simp [periodicPoleAnsatz_def, Fin.sum_univ_two, poleWitnessC, z₀, z₁]
  rw [fnnlsResidual_apply, hu_t, hu_xx, hnorm, hu0]
  have hI2 : Complex.I ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  push_cast at h0 h1 ⊢
  linear_combination 2 * Complex.I * Complex.I ^ 2 *
    (cotKernel 1 z₀ * h0 + cotKernel 1 z₁ * h1 + hpair) -
    Complex.I * (2 * cotKernel 1 z₀ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₀ +
      2 * cotKernel 1 z₁ ^ 3 + (1 / 2 : ℂ) * cotKernel 1 z₁) * hI2

/-- Non-vacuity witness for `prop4_1_pole_dynamics_matsunoHilbertPV`,
`prop4_1_pole_dynamics_periodicHilbertPVCentered`, and `prop4_1_pole_dynamics_periodicHilbertPV`:
all hypotheses are jointly inhabited on a genuine 2-pole solution (`k = 1`, `β = -2 / 15`). -/
theorem prop4_1_pole_dynamics_nonvacuous :
    ∃ (c x_pole : Fin 2 → ℝ → ℂ) (k β t : ℝ), 0 < k ∧
      (∀ j : Fin 2, DifferentiableAt ℝ (c j) t) ∧
      (∀ j : Fin 2, DifferentiableAt ℝ (x_pole j) t) ∧
      (∀ j : Fin 2, (x_pole j t).im < 0) ∧
      (∀ j l : Fin 2, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0) ∧
      (∀ j : Fin 2, c j t ≠ 0) ∧
      (∀ x : ℝ, fnnlsResidual matsunoHilbertPV
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) ∧
      (∀ x : ℝ, fnnlsResidual (periodicHilbertPVCentered (Real.pi / k))
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) ∧
      (∀ x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k), fnnlsResidual (periodicHilbertPV (Real.pi / k))
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) := by
  refine ⟨poleWitnessC, poleWitnessX, 1, -2 / 15, 0, one_pos,
    fun _ ↦ differentiableAt_const _, fun j ↦ (poleWitnessX_hasDeriv j 0).differentiableAt,
    fun j ↦ poleWitnessX_im_neg j 0, fun j l hjl ↦ poleWitnessX_dist j l hjl 0,
    fun _ ↦ one_ne_zero, poleWitness_sol_matsuno, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hH : periodicHilbertPVCentered (Real.pi / 1) (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j 0)
          (fun j ↦ poleWitnessX j 0) z) : ℂ)) y) x =
        matsunoHilbertPV (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz 1
          (-2 / 15) (fun j ↦ poleWitnessC j 0) (fun j ↦ poleWitnessX j 0) z) : ℂ)) y) x := by
      rw [periodicHilbertPVCentered_normSq_deriv_periodicPoleAnsatz one_pos _ _
          (fun j ↦ poleWitnessX_im_neg j 0),
        matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz one_pos _ _
          (fun j ↦ poleWitnessX_im_neg j 0)]
    rw [fnnlsResidual_apply] at ⊢
    have hres := poleWitness_sol_matsuno x
    rw [fnnlsResidual_apply] at hres
    rw [hH]
    exact hres
  · have hH : periodicHilbertPV (Real.pi / 1) (fun y : ℝ ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (periodicPoleAnsatz 1 (-2 / 15) (fun j ↦ poleWitnessC j 0)
          (fun j ↦ poleWitnessX j 0) z) : ℂ)) y) x =
        matsunoHilbertPV (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz 1
          (-2 / 15) (fun j ↦ poleWitnessC j 0) (fun j ↦ poleWitnessX j 0) z) : ℂ)) y) x := by
      rw [periodicHilbertPV_normSq_deriv_periodicPoleAnsatz one_pos _ _
          (fun j ↦ poleWitnessX_im_neg j 0) hx,
        matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz one_pos _ _
          (fun j ↦ poleWitnessX_im_neg j 0)]
    have hres := poleWitness_sol_matsuno x
    rw [fnnlsResidual_apply] at hres ⊢
    rw [hH]
    exact hres

/-- Disproof of literal `(4.3)` (`preprintR.tex:568`) directly for `H = matsunoHilbertPV`. -/
theorem erratum_4_3_ode_kernel_typo_matsuno :
    ¬ ∀ {N : ℕ} {k β : ℝ} (_hk : 0 < k) {c x_pole : Fin N → ℝ → ℂ} {t : ℝ},
      (∀ j : Fin N, DifferentiableAt ℝ (c j) t) →
      (∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t) →
      (∀ j : Fin N, (x_pole j t).im < 0) →
      (∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0) →
      (∀ j : Fin N, c j t ≠ 0) →
      (∀ x : ℝ, fnnlsResidual matsunoHilbertPV
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) →
      ∀ j : Fin N, deriv (x_pole j) t = 2 * (β : ℂ) / c j t + (2 * Complex.I / c j t) *
        ∑ l ∈ Finset.univ.erase j, c l t * cotKernelDeriv k (x_pole j t - x_pole l t) := by
  intro h
  have h0 := h (N := 2) (k := 1) (β := -2 / 15) one_pos (fun _ ↦ differentiableAt_const _)
    (fun j ↦ (poleWitnessX_hasDeriv j 0).differentiableAt) (fun j ↦ poleWitnessX_im_neg j 0)
    (fun j l hjl ↦ poleWitnessX_dist j l hjl 0) (fun _ ↦ one_ne_zero)
    poleWitness_sol_matsuno 0
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hkd : cotKernelDeriv 1 (poleWitnessX 0 0 - poleWitnessX 1 0) = -(1 / 4 : ℂ) := by
    rw [cotKernelDeriv_def, poleWitnessX_zero, poleWitnessX_one,
      show ((1 : ℝ) : ℂ) * ((-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * ((0 : ℝ) : ℂ)) -
        ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * ((0 : ℝ) : ℂ))) / 2 =
        -((Real.pi : ℂ) / 2) by push_cast; ring, Complex.sin_neg, Complex.sin_pi_div_two]
    push_cast; norm_num
  rw [(poleWitnessX_hasDeriv 0 0).deriv, he0, Finset.sum_singleton, hkd] at h0
  change -(4 / 15 : ℂ) = 2 * ((-2 / 15 : ℝ) : ℂ) / (1 : ℂ) +
    2 * Complex.I / (1 : ℂ) * ((1 : ℂ) * -(1 / 4 : ℂ)) at h0
  push_cast at h0
  exact Complex.I_ne_zero (by linear_combination 2 * h0)

/-- Disproof of literal `(4.4)` (`preprintR.tex:569`) directly for `H = matsunoHilbertPV`. -/
theorem erratum_4_4_residue_ode_typo_matsuno :
    ¬ ∀ {N : ℕ} {k β : ℝ} (_hk : 0 < k) {c x_pole : Fin N → ℝ → ℂ} {t : ℝ},
      (∀ j : Fin N, DifferentiableAt ℝ (c j) t) →
      (∀ j : Fin N, DifferentiableAt ℝ (x_pole j) t) →
      (∀ j : Fin N, (x_pole j t).im < 0) →
      (∀ j l : Fin N, j ≠ l → Complex.sin ((k : ℂ) * (x_pole j t - x_pole l t) / 2) ≠ 0) →
      (∀ j : Fin N, c j t ≠ 0) →
      (∀ x : ℝ, fnnlsResidual matsunoHilbertPV
        (fun y s ↦ periodicPoleAnsatz k β (fun j ↦ c j s) (fun j ↦ x_pole j s) y) x t = 0) →
      ∀ j : Fin N, deriv (c j) t = -2 * Complex.I *
        ∑ l ∈ Finset.univ.erase j, star (c l t) * cotKernelDeriv k (x_pole j t - x_pole l t) := by
  intro h
  have h0 := h (N := 2) (k := 1) (β := -2 / 15) one_pos (fun _ ↦ differentiableAt_const _)
    (fun j ↦ (poleWitnessX_hasDeriv j 0).differentiableAt) (fun j ↦ poleWitnessX_im_neg j 0)
    (fun j l hjl ↦ poleWitnessX_dist j l hjl 0) (fun _ ↦ one_ne_zero)
    poleWitness_sol_matsuno 0
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hkd : cotKernelDeriv 1 (poleWitnessX 0 0 - poleWitnessX 1 0) = -(1 / 4 : ℂ) := by
    rw [cotKernelDeriv_def, poleWitnessX_zero, poleWitnessX_one,
      show ((1 : ℝ) : ℂ) * ((-Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * ((0 : ℝ) : ℂ)) -
        ((Real.pi : ℂ) - Complex.I * (Real.log 2 : ℂ) - (4 / 15 : ℂ) * ((0 : ℝ) : ℂ))) / 2 =
        -((Real.pi : ℂ) / 2) by push_cast; ring, Complex.sin_neg, Complex.sin_pi_div_two]
    push_cast; norm_num
  rw [deriv_const, he0, Finset.sum_singleton, hkd] at h0
  change (0 : ℂ) = -2 * Complex.I * (star (1 : ℂ) * -(1 / 4 : ℂ)) at h0
  simp only [star_one, one_mul] at h0
  exact Complex.I_ne_zero (by linear_combination -2 * h0)

/-- Non-vacuity witness for `remark4_2_rational_pole_dynamics_matsunoHilbertPV` and
`remark4_2_rational_pole_dynamics_hilbertTransform` on the rational 1-soliton solution. -/
theorem remark4_2_rational_pole_dynamics_nonvacuous :
    ∃ (c x_pole : Fin 1 → ℝ → ℂ) (t : ℝ),
      (∀ j : Fin 1, DifferentiableAt ℝ (c j) t) ∧
      (∀ j : Fin 1, DifferentiableAt ℝ (x_pole j) t) ∧
      (∀ j : Fin 1, c j t ≠ 0) ∧
      (∀ j : Fin 1, (x_pole j t).im < 0) ∧
      Function.Injective (fun j : Fin 1 ↦ x_pole j t) ∧
      (∀ x : ℝ, fnnlsResidual matsunoHilbertPV
        (fun y s ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) x t = 0) ∧
      (∀ x : ℝ, fnnlsResidual hilbertTransform
        (fun y s ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) x t =
          0) := by
  let S : SolitonParams 1 := ⟨![0], ![0], 1, 0⟩
  have hS : IsAdmissibleSolitonParams S :=
    (isAdmissibleSolitonParams_iff S).mpr ⟨by simp [S], by simp [S],
      fun j hj ↦ absurd (Subsingleton.elim j 0) hj, Subsingleton.strictMono _⟩
  let c : Fin 1 → ℝ → ℂ := fun _ _ ↦ -Complex.I * (Real.sqrt 2 : ℂ)
  let x_pole : Fin 1 → ℝ → ℂ := fun _ _ ↦ -Complex.I
  have heq : (fun y s : ℝ ↦ rationalPoleAnsatz (fun j ↦ c j s) (fun j ↦ x_pole j s) (y : ℂ)) =
      fun y s : ℝ ↦ nSolitonSol S (y : ℂ) (s : ℂ) := by
    ext y s
    rw [rationalPoleAnsatz_apply, nSolitonSol_def, solitonTauG_def, solitonTauF_def,
      Matrix.det_fin_one, Matrix.det_fin_one, solitonMatrixG_apply, solitonMatrixF_apply,
      solitonG0_def, solitonXi_apply]
    simp [c, x_pole, S, sub_neg_eq_add]
  refine ⟨c, x_pole, 0, fun _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _,
    fun _ ↦ mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'),
    fun _ ↦ by simp [x_pole], Function.injective_of_subsingleton _, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [heq]; exact nSolitonSol_solves_fNNLS hS x 0
  · rw [heq]
    have hsol := nSolitonSol_solves_fNNLS_hilbertTransform hS
    rw [IsFnnlsSolution_def] at hsol
    exact hsol x 0

/-- Non-vacuity witness for `IsAdmissibleSolitonParams` (`N = 2`). -/
theorem exists_admissibleSolitonParams_two :
    ∃ S : SolitonParams 2, IsAdmissibleSolitonParams S := by
  let S : SolitonParams 2 := ⟨![0, 1], ![0, 0], 1, 0⟩
  refine ⟨S, (isAdmissibleSolitonParams_iff S).mpr ⟨by simp [S], by simp [S], ?_, ?_⟩⟩
  · intro j hj; fin_cases j
    · exact absurd rfl hj
    · simp [S]
  · intro j l hjl; fin_cases j <;> fin_cases l <;>
      first | exact absurd hjl (by decide) | simp [S]

/-- Non-vacuity witness for `IsAdmissibleDefocSolitonParams` (`N = 2`). -/
theorem exists_admissibleDefocSolitonParams_two :
    ∃ D : DefocSolitonParams 2, IsAdmissibleDefocSolitonParams D := by
  let D : DefocSolitonParams 2 := ⟨![-1 / 2, -1 / 3], ![3 / 8, 5 / 18], ![0, 0], 0⟩
  refine ⟨D, (isAdmissibleDefocSolitonParams_iff D).mpr ⟨?_, ?_⟩⟩
  · intro j; fin_cases j <;> simp [D] <;> norm_num
  · intro j l hjl; fin_cases j <;> fin_cases l <;> simp [D] at hjl ⊢ <;> linarith

/-- Non-vacuity witness for `IsAdmissibleEqualWavenumberParams` (`N = 2`). -/
theorem exists_admissibleEqualWavenumberParams_two :
    ∃ E : EqualWavenumberParams 2, IsAdmissibleEqualWavenumberParams E := by
  let E : EqualWavenumberParams 2 := ⟨1, ![-1, 2], ![0, 0], 1, 0⟩
  refine ⟨E, (isAdmissibleEqualWavenumberParams_iff E).mpr
    ⟨by norm_num, by norm_num, by simp [E], ?_, ?_⟩⟩
  · intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num [E]
  · intro j l hj hjl; fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hj | exact absurd hjl (by decide)

end

end

end Papers.arxiv_2302_05108
