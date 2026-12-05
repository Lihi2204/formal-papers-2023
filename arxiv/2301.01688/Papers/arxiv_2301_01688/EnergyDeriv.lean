module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iasson Karafyllis, Filippos Vokos, and Miroslav Krstic, "Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension", arXiv:2301.01688 (2023-01-04),
https://arxiv.org/abs/2301.01688v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_01688.EnergyReg

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time Derivatives of the Energy Functionals `E`, `W`, and CLF `V`

Exact time-differentiation identities for `E(h[t], v[t])`, `W(h[t], v[t])`, and
`V(ξ(t), w(t), h[t], v[t])` along classical solutions of the viscous Saint-Venant tank-liquid
system with surface tension for all `t > 0`.

Differentiation proceeds by truncating spatial integrals to `[aₙ, bₙ] ⊂ (0, L)` using
`Papers.arxiv_2301_01688.EnergyReg`, integrating by parts on `[aₙ, bₙ]` via Schwarz symmetry
and the mass and momentum PDEs, and passing to the limit via uniform convergence of derivatives.

## Main declarations

* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.lemma2_energyE_deriv`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.lemma2_energyW_deriv`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.hasDerivAt_lyapV`

Together with the public exports of `Papers.arxiv_2301_01688.EnergyReg`:
`hasDerivAt_integral_h_eq_zero`, `continuousOn_energyE`, `continuousOn_energyW`,
`continuousOn_lyapV`, `intervalIntegrable_h_mul_deriv_v_sq`, and
`intervalIntegrable_iteratedDeriv_two_h_weighted`.

## Source correspondence

* `main.tex`: Lemma 2, equations `(36)-(37)` and
  `(49)-(57)`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_01688

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Real Topology

namespace TankParameters

variable {P : TankParameters}

private lemma exists_bounds_on_compact {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ∃ Minv Mh Mv Mhx Mht Mvx Mf : ℝ,
      0 ≤ Minv ∧ 0 ≤ Mh ∧ 0 ≤ Mv ∧ 0 ≤ Mhx ∧ 0 ≤ Mht ∧ 0 ≤ Mvx ∧ 0 ≤ Mf ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |(h t x)⁻¹| ≤ Minv) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |h t x| ≤ Mh) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |v t x| ≤ Mv) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |hxCont P h (t, x)| ≤ Mhx) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |htCont P h (t, x)| ≤ Mht) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |vxCont P v (t, x)| ≤ Mvx) ∧
      (∀ t ∈ Icc t₁ t₂, |f t| ≤ Mf) := by
  have hcomp_K : IsCompact (Icc t₁ t₂ ×ˢ Icc 0 P.L) := isCompact_Icc.prod isCompact_Icc
  have hK_oi : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ioi 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun s hs ↦ ht₁.trans_le hs.1) Subset.rfl
  have hK_ci : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ici 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun s hs ↦ (ht₁.trans_le hs.1).le) Subset.rfl
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (Function.uncurry h p)⁻¹)
      (Icc t₁ t₂ ×ˢ Icc 0 P.L) :=
    (sol.h_contDiff_base.continuousOn.mono hK_ci).inv₀ fun p hp ↦
      (sol.h_pos p.1 (hK_ci hp).1 p.2 (hK_ci hp).2).ne'
  obtain ⟨Minv, hMinv⟩ := hcomp_K.exists_bound_of_continuousOn hinv_cont
  obtain ⟨Mh, hMh⟩ := hcomp_K.exists_bound_of_continuousOn
    (sol.h_contDiff_base.continuousOn.mono hK_ci)
  obtain ⟨Mv, hMv⟩ := hcomp_K.exists_bound_of_continuousOn (sol.v_cont.mono hK_ci)
  obtain ⟨Mhx, hMhx⟩ := hcomp_K.exists_bound_of_continuousOn
    ((continuousOn_hxCont sol).mono hK_ci)
  obtain ⟨Mht, hMht⟩ := hcomp_K.exists_bound_of_continuousOn
    ((continuousOn_htCont sol).mono hK_ci)
  obtain ⟨Mvx, hMvx⟩ := hcomp_K.exists_bound_of_continuousOn
    ((continuousOn_vxCont sol).mono hK_oi)
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (sol.f_cont.mono fun s hs ↦ (ht₁.trans_le hs.1).le)
  exact ⟨max Minv 0, max Mh 0, max Mv 0, max Mhx 0, max Mht 0, max Mvx 0, max Mf 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun s hs x hx ↦ (hMinv (s, x) ⟨hs, hx⟩).trans (le_max_left _ _),
    fun s hs x hx ↦ (hMh (s, x) ⟨hs, hx⟩).trans (le_max_left _ _),
    fun s hs x hx ↦ (hMv (s, x) ⟨hs, hx⟩).trans (le_max_left _ _),
    fun s hs x hx ↦ (hMhx (s, x) ⟨hs, hx⟩).trans (le_max_left _ _),
    fun s hs x hx ↦ (hMht (s, x) ⟨hs, hx⟩).trans (le_max_left _ _),
    fun s hs x hx ↦ (hMvx (s, x) ⟨hs, hx⟩).trans (le_max_left _ _),
    fun s hs ↦ (hMf s hs).trans (le_max_left _ _)⟩

/-! ### 1. Time Derivative of Mechanical Energy `E` (`(36)`) -/

private def truncE (P : TankParameters) (h v : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in truncA P n..truncB P n, h t x * v t x ^ 2) +
    (P.g / 2) * (∫ x in truncA P n..truncB P n, (h t x - P.hStar) ^ 2) +
    P.σ * (∫ x in truncA P n..truncB P n, (Real.sqrt (1 + deriv (h t) x ^ 2) - 1))

private def bdyE (P : TankParameters) (h v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * h t x * v t x ^ 3 - P.g * (h t x - P.hStar) * h t x * v t x +
    P.σ * v t x * h t x * iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) +
    P.σ * deriv (h t) x * deriv (fun s ↦ h s x) t / Real.sqrt (1 + deriv (h t) x ^ 2) +
    P.μ * v t x * h t x * deriv (v t) x

private lemma hasDerivAt_bdyE {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (bdyE P h v t)
      (((1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t * v t x ^ 2 +
          2 * h t x * v t x * deriv (fun s ↦ v s x) t) +
        (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
        P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
          Real.sqrt (1 + deriv (h t) x ^ 2))) -
        (-P.μ * h t x * deriv (v t) x ^ 2 + f t * (h t x * v t x))) x := by
  have hh_at : HasDerivAt (h t) (deriv (h t) x) x :=
    ((h_slice_contDiffOn_int sol ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hv_at : HasDerivAt (v t) (deriv (v t) x) x :=
    ((sol.v_slice_contDiff t ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hdv_at := differentiableAt_deriv_v sol ht hx
  obtain ⟨hu_at, hκ_diff, hht_at⟩ := hasDerivAt_sigma_u_and_ht sol ht hx
  let κ : ℝ → ℝ := fun y ↦ iteratedDeriv 2 (h t) y / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ)
  have hκ_at : HasDerivAt κ (deriv κ x) x := hκ_diff.hasDerivAt
  have hv3 : HasDerivAt (fun y ↦ v t y ^ 3) (3 * v t x ^ 2 * deriv (v t) x) x := by
    simpa [mul_assoc] using hv_at.fun_pow 3
  have hp1 : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * h t y * v t y ^ 3)
      (-(1 / 2 : ℝ) * (deriv (h t) x * v t x ^ 3 + h t x * (3 * v t x ^ 2 * deriv (v t) x))) x := by
    have hm := (hh_at.fun_mul hv3).const_mul (-(1 / 2 : ℝ))
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hhv_at : HasDerivAt (fun y ↦ h t y * v t y)
      (deriv (h t) x * v t x + h t x * deriv (v t) x) x := hh_at.fun_mul hv_at
  have hp2 : HasDerivAt (fun y ↦ -P.g * (h t y - P.hStar) * h t y * v t y)
      (-P.g * (deriv (h t) x * (h t x * v t x) +
        (h t x - P.hStar) * (deriv (h t) x * v t x + h t x * deriv (v t) x))) x := by
    have hm := ((hh_at.sub_const P.hStar).fun_mul hhv_at).const_mul (-P.g)
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hp3 : HasDerivAt (fun y ↦ P.σ * v t y * h t y * κ y)
      (P.σ * ((deriv (v t) x * h t x + v t x * deriv (h t) x) * κ x +
        (v t x * h t x) * deriv κ x)) x := by
    have hm := ((hv_at.fun_mul hh_at).fun_mul hκ_at).const_mul P.σ
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hp4 : HasDerivAt
      (fun y ↦ P.σ * deriv (h t) y * deriv (fun s ↦ h s y) t / Real.sqrt (1 + deriv (h t) y ^ 2))
      (P.σ * (κ x * deriv (fun s ↦ h s x) t +
        (deriv (h t) x / Real.sqrt (1 + deriv (h t) x ^ 2)) *
          deriv (fun y ↦ deriv (fun s ↦ h s y) t) x)) x := by
    have hm := (hu_at.fun_mul hht_at).const_mul P.σ
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hp5 : HasDerivAt (fun y ↦ P.μ * v t y * h t y * deriv (v t) y)
      (P.μ * (deriv (v t) x * (h t x * deriv (v t) x) +
        v t x * deriv (fun y ↦ h t y * deriv (v t) y) x)) x := by
    have hhv'_diff : DifferentiableAt ℝ (fun y ↦ h t y * deriv (v t) y) x :=
      hh_at.differentiableAt.mul hdv_at
    have hm := (hv_at.fun_mul hhv'_diff.hasDerivAt).const_mul P.μ
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hsum := (((hp1.fun_add hp2).fun_add hp3).fun_add hp4).fun_add hp5
  have hmass : deriv (fun s ↦ h s x) t = -(deriv (h t) x * v t x + h t x * deriv (v t) x) := by
    rw [deriv_h_time_eq_neg_deriv_hv sol ht hx, hhv_at.deriv]
  have hpde := sol.mom_pde t ht x hx
  have hpde' : P.σ * h t x * deriv κ x + P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x =
      deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
        deriv (h t) x * v t x ^ 2 + 2 * h t x * v t x * deriv (v t) x +
        P.g * h t x * deriv (h t) x - h t x * f t := by
    dsimp only [κ] at hpde ⊢
    linarith [hpde, deriv_hv_time_eq sol ht hx, deriv_mom_flux_space_eq sol ht hx]
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · dsimp only [bdyE, κ]
    ring
  · calc -(1 / 2 : ℝ) * (deriv (h t) x * v t x ^ 3 + h t x * (3 * v t x ^ 2 * deriv (v t) x)) +
          -P.g * (deriv (h t) x * (h t x * v t x) +
            (h t x - P.hStar) * (deriv (h t) x * v t x + h t x * deriv (v t) x)) +
          P.σ * ((deriv (v t) x * h t x + v t x * deriv (h t) x) * κ x +
            v t x * h t x * deriv κ x) +
          P.σ * (κ x * deriv (fun s ↦ h s x) t +
            deriv (h t) x / Real.sqrt (1 + deriv (h t) x ^ 2) *
              deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) +
          P.μ * (deriv (v t) x * (h t x * deriv (v t) x) +
            v t x * deriv (fun y ↦ h t y * deriv (v t) y) x)
        = -(1 / 2 : ℝ) * (deriv (h t) x * v t x ^ 3 + h t x * (3 * v t x ^ 2 * deriv (v t) x)) -
            P.g * (deriv (h t) x * (h t x * v t x) +
              (h t x - P.hStar) * (-deriv (fun s ↦ h s x) t)) +
            P.σ * ((-deriv (fun s ↦ h s x) t) * κ x + κ x * deriv (fun s ↦ h s x) t) +
            v t x * (P.σ * h t x * deriv κ x + P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x) +
            P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
              Real.sqrt (1 + deriv (h t) x ^ 2)) +
            P.μ * h t x * deriv (v t) x ^ 2 := by
          rw [hmass]
          ring
      _ = ((1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t * v t x ^ 2 +
              2 * h t x * v t x * deriv (fun s ↦ v s x) t) +
            (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
            P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
              Real.sqrt (1 + deriv (h t) x ^ 2))) -
            (-P.μ * h t x * deriv (v t) x ^ 2 + f t * (h t x * v t x)) := by
          rw [hpde', hmass]
          ring

private lemma hasDerivAt_truncE {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (truncE P h v n)
      (-P.μ * (∫ x in truncA P n..truncB P n, h t x * deriv (v t) x ^ 2) +
        f t * (∫ x in truncA P n..truncB P n, h t x * v t x) +
        (bdyE P h v t (truncB P n) - bdyE P h v t (truncA P n))) t := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 P.L
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hsub : {t} ×ˢ uIcc (truncA P n) (truncB P n) ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff] at hs
    exact ⟨hs ▸ ht, uIcc_trunc_subset_Ioo P n hx⟩
  have hG1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ h p.1 p.2 * v p.1 p.2 ^ 2) U :=
    (sol.h_contDiff_int.of_le (by norm_num)).mul
      ((sol.v_contDiff_space.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)).pow 2)
  obtain ⟨hii1, hd1⟩ := hasDerivAt_intervalIntegral_of_contDiffOn_eq hU hG1 hsub
    (G' := fun x ↦ deriv (fun s ↦ h s x) t * v t x ^ 2 +
      2 * h t x * v t x * deriv (fun s ↦ v s x) t) fun x hx ↦ by
      have hxI := uIcc_trunc_subset_Ioo P n hx
      have h1 := hasDerivAt_h_time sol ht (Ioo_subset_Icc_self hxI)
      have h2 := hasDerivAt_v_time sol ht (Ioo_subset_Icc_self hxI)
      have h1' : HasDerivAt (fun s ↦ h s x) (deriv (fun s ↦ h s x) t) t := by
        simpa [h1.deriv] using h1
      have h2' : HasDerivAt (fun s ↦ v s x) (deriv (fun s ↦ v s x) t) t := by
        simpa [h2.deriv] using h2
      have h2sq : HasDerivAt (fun s ↦ v s x ^ 2) (2 * v t x * deriv (fun s ↦ v s x) t) t := by
        simpa [mul_assoc] using h2'.fun_pow 2
      exact (h1'.fun_mul h2sq).congr_deriv (by ring)
  obtain ⟨hii2, hd2⟩ := hasDerivAt_trunc_h_sub_hStar_sq sol n ht
  obtain ⟨hii3, hd3⟩ := hasDerivAt_trunc_surf sol n ht
  have hd_tot := ((hd1.const_mul (1 / 2 : ℝ)).fun_add (hd2.const_mul (P.g / 2))).fun_add
    (hd3.const_mul P.σ)
  have hbdy_deriv : ∀ x ∈ uIcc (truncA P n) (truncB P n),
      HasDerivAt (bdyE P h v t)
        (((1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t * v t x ^ 2 +
            2 * h t x * v t x * deriv (fun s ↦ v s x) t) +
          (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
          P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2))) -
          (-P.μ * h t x * deriv (v t) x ^ 2 + f t * (h t x * v t x))) x :=
    fun x hx ↦ hasDerivAt_bdyE sol ht (uIcc_trunc_subset_Ioo P n hx)
  have hsub_uIcc : uIcc (truncA P n) (truncB P n) ⊆ uIcc 0 P.L :=
    uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨(truncA_pos P n).le,
        ((truncA_lt_truncB P n).trans (truncB_lt_L P n)).le⟩))
      (mem_uIcc.2 (Or.inl ⟨((truncA_pos P n).trans (truncA_lt_truncB P n)).le,
        (truncB_lt_L P n).le⟩))
  have hiA : IntervalIntegrable (fun x ↦ h t x * deriv (v t) x ^ 2)
      volume (truncA P n) (truncB P n) :=
    (sol.intervalIntegrable_h_mul_deriv_v_sq ht).mono_set hsub_uIcc
  have hiB : IntervalIntegrable (fun x ↦ h t x * v t x) volume (truncA P n) (truncB P n) := by
    have hc : ContinuousOn (fun x ↦ h t x * v t x) (Icc 0 P.L) :=
      (sol.h_slice_contDiffOn ht.le).continuousOn.mul
        (sol.v_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hy ↦ ⟨ht.le, hy⟩)
    exact (hc.intervalIntegrable_of_Icc P.L_pos.le).mono_set hsub_uIcc
  have hii_rhs : IntervalIntegrable
      (fun x ↦ -P.μ * h t x * deriv (v t) x ^ 2 + f t * (h t x * v t x))
      volume (truncA P n) (truncB P n) :=
    ((hiA.const_mul (-P.μ)).congr_ae (Eventually.of_forall fun _ ↦ by ring)).add
      (hiB.const_mul (f t))
  have hii_lhs : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t * v t x ^ 2 +
          2 * h t x * v t x * deriv (fun s ↦ v s x) t) +
        (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
        P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
          Real.sqrt (1 + deriv (h t) x ^ 2)))
      volume (truncA P n) (truncB P n) :=
    ((hii1.const_mul (1 / 2 : ℝ)).add (hii2.const_mul (P.g / 2))).add (hii3.const_mul P.σ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hbdy_deriv (hii_lhs.sub hii_rhs)
  rw [intervalIntegral.integral_sub hii_lhs hii_rhs] at hftc
  have hcomb :
      (1 / 2 : ℝ) * (∫ x in truncA P n..truncB P n,
          deriv (fun s ↦ h s x) t * v t x ^ 2 + 2 * h t x * v t x * deriv (fun s ↦ v s x) t) +
        (P.g / 2) * (∫ x in truncA P n..truncB P n,
          2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
        P.σ * (∫ x in truncA P n..truncB P n,
          deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2)) =
      ∫ x in truncA P n..truncB P n,
        ((1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t * v t x ^ 2 +
            2 * h t x * v t x * deriv (fun s ↦ v s x) t) +
          (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
          P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hii1.const_mul _) (hii2.const_mul _),
      ← intervalIntegral.integral_add ((hii1.const_mul _).add (hii2.const_mul _))
        (hii3.const_mul _)]
  have hrhs :
      ∫ x in truncA P n..truncB P n, (-P.μ * h t x * deriv (v t) x ^ 2 + f t * (h t x * v t x)) =
      -P.μ * (∫ x in truncA P n..truncB P n, h t x * deriv (v t) x ^ 2) +
        f t * (∫ x in truncA P n..truncB P n, h t x * v t x) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦
          (-P.μ) * (h t x * deriv (v t) x ^ 2) + f t * (h t x * v t x)) (fun _ _ ↦ by ring),
      intervalIntegral.integral_add (hiA.const_mul (-P.μ)) (hiB.const_mul (f t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine hd_tot.congr_deriv ?_
  rw [hcomb]
  linarith [hftc, hrhs]

private lemma tendstoUniformlyOn_bdyE_zero {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    TendstoUniformlyOn (fun n t ↦ bdyE P h v t (truncB P n) - bdyE P h v t (truncA P n))
      (fun _ ↦ 0) atTop (Icc t₁ t₂) := by
  obtain ⟨M2, _, hM2⟩ := exists_bound_iteratedDeriv_two sol ht₁ (t₂ := t₂)
  obtain ⟨_, M_h, M_v, _, M_ht, M_vx, _, _, hMh_nn, hMv_nn, _, _, hMvx_nn, _,
    _, hMh, hMv, _, hMht, hMvx, _⟩ := exists_bounds_on_compact sol ht₁ (t₂ := t₂)
  have hK_ci : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ici 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun t ht ↦ (ht₁.trans_le ht.1).le) Subset.rfl
  have hv_zero := tendstoUniformlyOn_bdy_zero P (sol.v_cont.mono hK_ci)
    (fun t ht ↦ sol.v_bc_left t (ht₁.trans_le ht.1).le)
    (fun t ht ↦ sol.v_bc_right t (ht₁.trans_le ht.1).le)
  have hhx_cont : ContinuousOn (Function.uncurry fun t x ↦ hxCont P h (t, x))
      (Icc t₁ t₂ ×ˢ Icc 0 P.L) :=
    ((continuousOn_hxCont sol).mono hK_ci).congr fun _ _ ↦ rfl
  have hhx_zero := tendstoUniformlyOn_bdy_zero P hhx_cont
    (fun t ht ↦ hxCont_zero_left sol (ht₁.trans_le ht.1).le)
    (fun t ht ↦ hxCont_zero_right sol (ht₁.trans_le ht.1).le)
  let cV (t x : ℝ) : ℝ :=
    -(1 / 2 : ℝ) * h t x * v t x ^ 2 - P.g * (h t x - P.hStar) * h t x +
      P.σ * h t x * iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) +
      P.μ * h t x * deriv (v t) x
  let cHx (t x : ℝ) : ℝ := P.σ * deriv (fun s ↦ h s x) t / Real.sqrt (1 + deriv (h t) x ^ 2)
  have hsig_nn : 0 ≤ P.σ := P.sigma_pos.le
  have hmu_nn : 0 ≤ P.μ := P.mu_pos.le
  have hg_nn : 0 ≤ P.g := P.g_pos.le
  let MV := (1 / 2 : ℝ) * M_h * M_v ^ 2 + P.g * (M_h + |P.hStar|) * M_h +
    P.σ * M_h * M2 + P.μ * M_h * M_vx
  let MHx := P.σ * M_ht
  have hcV_bd : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |cV t x| ≤ MV := by
    intro t ht x hx
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hxI := Ioo_subset_Icc_self hx
    have hh_bd : |h t x| ≤ M_h := hMh t ht x hxI
    have hv_bd : |v t x| ≤ M_v := hMv t ht x hxI
    have h2_bd : |iteratedDeriv 2 (h t) x| ≤ M2 := hM2 t ht x hx
    have hvx_bd : |deriv (v t) x| ≤ M_vx := by
      rw [deriv_v_eq_vxCont sol ht_pos hx]
      exact hMvx t ht x hxI
    have hden_ge : 1 ≤ (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.one_rpow (3 / 2 : ℝ)]
      exact Real.rpow_le_rpow zero_le_one (by linarith [sq_nonneg (deriv (h t) x)]) (by norm_num)
    have h1 : |-(1 / 2 : ℝ) * h t x * v t x ^ 2| ≤ (1 / 2 : ℝ) * M_h * M_v ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
      gcongr
    have h2 : |P.g * (h t x - P.hStar) * h t x| ≤ P.g * (M_h + |P.hStar|) * M_h := by
      rw [abs_mul, abs_mul, abs_of_pos P.g_pos]
      have hsub := abs_sub (h t x) P.hStar
      gcongr
      linarith
    have h3 : |P.σ * h t x * iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)| ≤
        P.σ * M_h * M2 := by
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_mul, abs_mul,
        abs_of_pos P.sigma_pos]
      refine (div_le_self (by positivity) hden_ge).trans ?_
      gcongr
    have h4 : |P.μ * h t x * deriv (v t) x| ≤ P.μ * M_h * M_vx := by
      rw [abs_mul, abs_mul, abs_of_pos P.mu_pos]
      gcongr
    dsimp only [cV, MV]
    have ht1 := abs_add_le (-(1 / 2 : ℝ) * h t x * v t x ^ 2 - P.g * (h t x - P.hStar) * h t x +
      P.σ * h t x * iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ))
      (P.μ * h t x * deriv (v t) x)
    have ht2 := abs_add_le (-(1 / 2 : ℝ) * h t x * v t x ^ 2 - P.g * (h t x - P.hStar) * h t x)
      (P.σ * h t x * iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ))
    have ht3 := abs_sub (-(1 / 2 : ℝ) * h t x * v t x ^ 2) (P.g * (h t x - P.hStar) * h t x)
    linarith
  have hcHx_bd : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |cHx t x| ≤ MHx := by
    intro t ht x hx
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hxI := Ioo_subset_Icc_self hx
    have hht_bd : |deriv (fun s ↦ h s x) t| ≤ M_ht := by
      rw [(hasDerivAt_h_time sol ht_pos hxI).deriv]
      exact hMht t ht x hxI
    have hden_ge : 1 ≤ Real.sqrt (1 + deriv (h t) x ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [sq_nonneg (deriv (h t) x)]
    dsimp only [cHx, MHx]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos P.sigma_pos]
    exact (div_le_self (by positivity) hden_ge).trans (by gcongr)
  have hVA := tendstoUniformlyOn_mul_zero (M := MV)
    (fun n t ht ↦ hcV_bd t ht (truncA P n) (uIcc_trunc_subset_Ioo P n (left_mem_uIcc))) hv_zero.1
  have hVB := tendstoUniformlyOn_mul_zero (M := MV)
    (fun n t ht ↦ hcV_bd t ht (truncB P n) (uIcc_trunc_subset_Ioo P n (right_mem_uIcc))) hv_zero.2
  have hHA := tendstoUniformlyOn_mul_zero (M := MHx)
    (fun n t ht ↦ hcHx_bd t ht (truncA P n) (uIcc_trunc_subset_Ioo P n (left_mem_uIcc))) hhx_zero.1
  have hHB := tendstoUniformlyOn_mul_zero (M := MHx)
    (fun n t ht ↦ hcHx_bd t ht (truncB P n) (uIcc_trunc_subset_Ioo P n (right_mem_uIcc))) hhx_zero.2
  have h_eq : ∀ (n : ℕ) (t : ℝ), t ∈ Icc t₁ t₂ →
      bdyE P h v t (truncB P n) - bdyE P h v t (truncA P n) =
        (cV t (truncB P n) * v t (truncB P n) +
          cHx t (truncB P n) * hxCont P h (t, truncB P n)) -
        (cV t (truncA P n) * v t (truncA P n) +
          cHx t (truncA P n) * hxCont P h (t, truncA P n)) := by
    intro n t ht
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hA_int := uIcc_trunc_subset_Ioo P n (left_mem_uIcc)
    have hB_int := uIcc_trunc_subset_Ioo P n (right_mem_uIcc)
    dsimp only [bdyE, cV, cHx]
    rw [deriv_h_eq_hxCont sol ht_pos.le hA_int, deriv_h_eq_hxCont sol ht_pos.le hB_int]
    ring
  have hsum := ((hVB.add hHB).sub (hVA.add hHA)).congr_right (g := fun _ ↦ 0) fun _ _ ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, add_zero, sub_zero]
  exact hsum.congr (Eventually.of_forall fun n t ht ↦ (h_eq n t ht).symm)

/-- **Lemma 2 (`(36)`)**: For every classical solution and all `t > 0`, the time derivative of
the mechanical energy `E(h[t], v[t])` equals
`-μ ∫₀ᴸ h(t, x) vₓ(t, x)² dx + f(t) ∫₀ᴸ h(t, x) v(t, x) dx`. -/
theorem IsTankClassicalSolution.lemma2_energyE_deriv
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ P.energyE (h s) (v s))
      (-P.μ * (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) +
        f t * (∫ x in (0 : ℝ)..P.L, h t x * v t x)) t := by
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := t + 1
  have ht₁ : 0 < t₁ := half_pos ht
  have ht_mem : t ∈ Ioo t₁ t₂ := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩
  obtain ⟨_, M_h, M_v, M_hx, _, M_vx, M_f, _, hMh_nn, hMv_nn, _, _, hMvx_nn, _,
    _, hMh, hMv, hMhx, _, hMvx, hMf⟩ := exists_bounds_on_compact sol ht₁ (t₂ := t₂)
  have h_unif_vx : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, h s x * deriv (v s) x ^ 2)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x * deriv (v s) x ^ 2) atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P (M := M_h * M_vx ^ 2)
      (fun s hs ↦ sol.intervalIntegrable_h_mul_deriv_v_sq (ht₁.trans_le hs.1))
      fun s hs x hx ↦ ?_
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hxI := Ioo_subset_Icc_self hx
    have hh_bd : |h s x| ≤ M_h := hMh s hs x hxI
    have hvx_bd : |deriv (v s) x| ≤ M_vx := by
      rw [deriv_v_eq_vxCont sol hs_pos hx]
      exact hMvx s hs x hxI
    rw [abs_mul, abs_pow]
    gcongr
  have h_unif_hv : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, h s x * v s x)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x * v s x) atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P (M := M_h * M_v)
      (fun s hs ↦ by
        have hc : ContinuousOn (fun x ↦ h s x * v s x) (Icc 0 P.L) :=
          (sol.h_slice_contDiffOn (ht₁.trans_le hs.1).le).continuousOn.mul
            (sol.v_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ hy ↦ ⟨(ht₁.trans_le hs.1).le, hy⟩)
        exact hc.intervalIntegrable_of_Icc P.L_pos.le)
      fun s hs x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self hx
    have hh_bd : |h s x| ≤ M_h := hMh s hs x hxI
    have hv_bd : |v s x| ≤ M_v := hMv s hs x hxI
    rw [abs_mul]
    gcongr
  have h_unif_1 := tendstoUniformlyOn_bounded_mul (c := fun _ ↦ -P.μ) (M := P.μ)
    (fun _ _ ↦ by rw [abs_neg, abs_of_pos P.mu_pos]) h_unif_vx
  have h_unif_2 := tendstoUniformlyOn_bounded_mul (c := f) (M := M_f) hMf h_unif_hv
  have h_unif_bdy := tendstoUniformlyOn_bdyE_zero sol (t₂ := t₂) ht₁
  have h_unif_deriv : TendstoUniformlyOn
      (fun n s ↦ -P.μ * (∫ x in truncA P n..truncB P n, h s x * deriv (v s) x ^ 2) +
        f s * (∫ x in truncA P n..truncB P n, h s x * v s x) +
        (bdyE P h v s (truncB P n) - bdyE P h v s (truncA P n)))
      (fun s ↦ -P.μ * (∫ x in (0 : ℝ)..P.L, h s x * deriv (v s) x ^ 2) +
        f s * (∫ x in (0 : ℝ)..P.L, h s x * v s x)) atTop (Ioo t₁ t₂) :=
    ((h_unif_1.add h_unif_2).add h_unif_bdy).mono Ioo_subset_Icc_self |>.congr_right
      fun _ _ ↦ by simp only [Pi.add_apply, add_zero]
  have h_unif_E1 : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, h s x * v s x ^ 2)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x * v s x ^ 2) atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P (M := M_h * M_v ^ 2)
      (fun s hs ↦ (sol.memS (ht₁.trans_le hs.1).le).intervalIntegrable_h_mul_v_sq)
      fun s hs x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self hx
    have hh_bd : |h s x| ≤ M_h := hMh s hs x hxI
    have hv_bd : |v s x| ≤ M_v := hMv s hs x hxI
    rw [abs_mul, abs_pow]
    gcongr
  have h_unif_E2 := tendstoUniformlyOn_trunc_h_sub_hStar_sq sol ht₁ hMh
  have h_unif_E3 := tendstoUniformlyOn_trunc_surf sol ht₁ hMhx
  have h_pt_E : ∀ s ∈ Ioo t₁ t₂,
      Tendsto (fun n ↦ truncE P h v n s) atTop (𝓝 (P.energyE (h s) (v s))) := by
    intro s hs
    have hs_icc := Ioo_subset_Icc_self hs
    have h1 := ((tendstoUniformlyOn_bounded_mul (c := fun _ ↦ (1 / 2 : ℝ)) (M := 1 / 2)
      (fun _ _ ↦ by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
      h_unif_E1).tendsto_at hs_icc)
    have h2 := ((tendstoUniformlyOn_bounded_mul (c := fun _ ↦ P.g / 2) (M := P.g / 2)
      (fun _ _ ↦ by rw [abs_of_nonneg (div_nonneg P.g_pos.le zero_le_two)])
      h_unif_E2).tendsto_at hs_icc)
    have h3 := ((tendstoUniformlyOn_bounded_mul (c := fun _ ↦ P.σ) (M := P.σ)
      (fun _ _ ↦ by rw [abs_of_pos P.sigma_pos]) h_unif_E3).tendsto_at hs_icc)
    rw [energyE_def]
    exact (h1.add h2).add h3
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif_deriv
    (Eventually.of_forall fun n s hs ↦ hasDerivAt_truncE sol n (ht₁.trans hs.1))
    h_pt_E ht_mem

/-! ### 2. Time Derivatives of Modified Energy `W` (`(37)`) and CLF `V` -/

private def truncW (P : TankParameters) (h v : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (∫ x in truncA P n..truncB P n, (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) ^ 2) +
    (P.g / 2) * (∫ x in truncA P n..truncB P n, (h t x - P.hStar) ^ 2) +
    P.σ * (∫ x in truncA P n..truncB P n, (Real.sqrt (1 + deriv (h t) x ^ 2) - 1))

private def bdyW (P : TankParameters) (h v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (h t x)⁻¹ * v t x * (h t x * v t x + P.μ * deriv (h t) x) ^ 2 -
    P.g * (h t x - P.hStar) * h t x * v t x +
    P.σ * (h t x * v t x + P.μ * deriv (h t) x) * iteratedDeriv 2 (h t) x /
      (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) +
    P.σ * deriv (h t) x * deriv (fun s ↦ h s x) t / Real.sqrt (1 + deriv (h t) x ^ 2)

private lemma hasDerivAt_bdyW {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (bdyW P h v t)
      ((-(1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t / h t x ^ 2) *
          (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
        (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) *
          (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
            P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) +
        (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
        P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
          Real.sqrt (1 + deriv (h t) x ^ 2))) -
        (-P.μ * P.g * deriv (h t) x ^ 2 -
          P.μ * P.σ * (iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
          f t * (h t x * v t x + P.μ * deriv (h t) x))) x := by
  have hh_pos : 0 < h t x := sol.h_pos t ht.le x (Ioo_subset_Icc_self hx)
  have hh_at : HasDerivAt (h t) (deriv (h t) x) x :=
    ((h_slice_contDiffOn_int sol ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hdh_at : HasDerivAt (deriv (h t)) (iteratedDeriv 2 (h t) x) x := by
    have hmap : ContDiff ℝ 2 (fun y : ℝ ↦ (t, y)) := by fun_prop
    have hcd : ContDiffOn ℝ 2 (deriv (h t)) (Ioo 0 P.L) :=
      ((contDiffOn_deriv_h_int sol).comp hmap.contDiffOn
        fun y hy ↦ ⟨ht, hy⟩).congr fun _ _ ↦ rfl
    have ha := ((hcd.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hv_at : HasDerivAt (v t) (deriv (v t) x) x :=
    ((sol.v_slice_contDiff t ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hdv_at := differentiableAt_deriv_v sol ht hx
  obtain ⟨hu_at, hκ_diff, hht_at⟩ := hasDerivAt_sigma_u_and_ht sol ht hx
  let κ : ℝ → ℝ := fun y ↦ iteratedDeriv 2 (h t) y / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ)
  have hκ_at : HasDerivAt κ (deriv κ x) x := hκ_diff.hasDerivAt
  let φ : ℝ → ℝ := fun y ↦ h t y * v t y + P.μ * deriv (h t) y
  have hhv_at : HasDerivAt (fun y ↦ h t y * v t y)
      (deriv (h t) x * v t x + h t x * deriv (v t) x) x := hh_at.fun_mul hv_at
  have hφ_at : HasDerivAt φ
      (deriv (h t) x * v t x + h t x * deriv (v t) x + P.μ * iteratedDeriv 2 (h t) x) x :=
    hhv_at.fun_add (hdh_at.const_mul P.μ)
  have hinv_at : HasDerivAt (fun y ↦ (h t y)⁻¹) (-(deriv (h t) x) / h t x ^ 2) x :=
    hh_at.fun_inv hh_pos.ne'
  have hp1 : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * (h t y)⁻¹ * v t y * φ y ^ 2)
      (-(1 / 2 : ℝ) * ((-(deriv (h t) x / h t x ^ 2) * v t x + (h t x)⁻¹ * deriv (v t) x) *
          φ x ^ 2 +
        ((h t x)⁻¹ * v t x) * (2 * φ x *
          (deriv (h t) x * v t x + h t x * deriv (v t) x + P.μ * iteratedDeriv 2 (h t) x)))) x := by
    have h1 := (hinv_at.fun_mul hv_at).fun_mul (hφ_at.fun_pow 2)
    have h2 := h1.const_mul (-(1 / 2 : ℝ))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
      |>.congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y ↦ -P.g * (h t y - P.hStar) * h t y * v t y)
      (-P.g * (deriv (h t) x * (h t x * v t x) +
        (h t x - P.hStar) * (deriv (h t) x * v t x + h t x * deriv (v t) x))) x := by
    have hm := ((hh_at.sub_const P.hStar).fun_mul hhv_at).const_mul (-P.g)
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hp3 : HasDerivAt (fun y ↦ P.σ * φ y * κ y)
      (P.σ * ((deriv (h t) x * v t x + h t x * deriv (v t) x + P.μ * iteratedDeriv 2 (h t) x) *
        κ x + φ x * deriv κ x)) x := by
    have hm := (hφ_at.fun_mul hκ_at).const_mul P.σ
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hp4 : HasDerivAt
      (fun y ↦ P.σ * deriv (h t) y * deriv (fun s ↦ h s y) t / Real.sqrt (1 + deriv (h t) y ^ 2))
      (P.σ * (κ x * deriv (fun s ↦ h s x) t +
        (deriv (h t) x / Real.sqrt (1 + deriv (h t) x ^ 2)) *
          deriv (fun y ↦ deriv (fun s ↦ h s y) t) x)) x := by
    have hm := (hu_at.fun_mul hht_at).const_mul P.σ
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hsum := ((hp1.fun_add hp2).fun_add hp3).fun_add hp4
  have hmass : deriv (fun s ↦ h s x) t = -(deriv (h t) x * v t x + h t x * deriv (v t) x) := by
    rw [deriv_h_time_eq_neg_deriv_hv sol ht hx, hhv_at.deriv]
  have h_mu_mix :
      P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x +
        P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x =
      -P.μ * (iteratedDeriv 2 (h t) x * v t x + deriv (h t) x * deriv (v t) x) := by
    have hhv'_at : HasDerivAt (fun y ↦ h t y * deriv (v t) y)
        (deriv (fun y ↦ h t y * deriv (v t) y) x) x :=
      (hh_at.differentiableAt.mul hdv_at).hasDerivAt
    have hLHS : HasDerivAt
        (fun y ↦ P.μ * deriv (fun s ↦ h s y) t + P.μ * (h t y * deriv (v t) y))
        (P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x +
          P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x) x :=
      (hht_at.const_mul P.μ).fun_add (hhv'_at.const_mul P.μ)
    have hRHS : HasDerivAt (fun y ↦ -P.μ * deriv (h t) y * v t y)
        (-P.μ * (iteratedDeriv 2 (h t) x * v t x + deriv (h t) x * deriv (v t) x)) x := by
      have hm := (hdh_at.fun_mul hv_at).const_mul (-P.μ)
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
    have hev : (fun y ↦ P.μ * deriv (fun s ↦ h s y) t + P.μ * (h t y * deriv (v t) y)) =ᶠ[𝓝 x]
        fun y ↦ -P.μ * deriv (h t) y * v t y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hy_mass := deriv_h_time_eq_neg_deriv_hv sol ht hy
      have hy_h : HasDerivAt (h t) (deriv (h t) y) y :=
        ((h_slice_contDiffOn_int sol ht).differentiableOn (by norm_num) y hy).differentiableAt
          (isOpen_Ioo.mem_nhds hy) |>.hasDerivAt
      have hy_v : HasDerivAt (v t) (deriv (v t) y) y :=
        ((sol.v_slice_contDiff t ht).differentiableOn (by norm_num) y hy).differentiableAt
          (isOpen_Ioo.mem_nhds hy) |>.hasDerivAt
      rw [hy_mass, (hy_h.fun_mul hy_v).deriv]
      ring
    exact (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  have hpde := sol.mom_pde t ht x hx
  have hphi_t :
      deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
        P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x =
      -(deriv (h t) x * v t x ^ 2 + 2 * h t x * v t x * deriv (v t) x +
          P.g * h t x * deriv (h t) x) +
        (-P.μ * (iteratedDeriv 2 (h t) x * v t x + deriv (h t) x * deriv (v t) x)) +
        P.σ * h t x * deriv κ x + h t x * f t := by
    dsimp only [κ] at hpde ⊢
    linarith [hpde, deriv_hv_time_eq sol ht hx, deriv_mom_flux_space_eq sol ht hx, h_mu_mix]
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · dsimp only [bdyW, κ, φ]
    ring
  · dsimp only [φ, κ]
    rw [hphi_t, hmass]
    have h_ne : h t x ≠ 0 := hh_pos.ne'
    field_simp [h_ne]
    ring

private lemma hasDerivAt_trunc_inv_h_phi_sq {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable
        (fun x ↦ -(deriv (fun s ↦ h s x) t / h t x ^ 2) *
            (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
          (h t x)⁻¹ * (2 * (h t x * v t x + P.μ * deriv (h t) x) *
            (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
              P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x)))
        volume (truncA P n) (truncB P n) ∧
      HasDerivAt
        (fun s ↦ ∫ x in truncA P n..truncB P n,
          (h s x)⁻¹ * (h s x * v s x + P.μ * deriv (h s) x) ^ 2)
        (∫ x in truncA P n..truncB P n,
          -(deriv (fun s ↦ h s x) t / h t x ^ 2) *
              (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
            (h t x)⁻¹ * (2 * (h t x * v t x + P.μ * deriv (h t) x) *
              (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
                P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x))) t := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 P.L
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hsub : {t} ×ˢ uIcc (truncA P n) (truncB P n) ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff] at hs
    exact ⟨hs ▸ ht, uIcc_trunc_subset_Ioo P n hx⟩
  have h_cd1 : ContDiffOn ℝ 1 (Function.uncurry h) U :=
    (sol.h_contDiff_int.of_le (by norm_num))
  have v_cd1 : ContDiffOn ℝ 1 (Function.uncurry v) U :=
    sol.v_contDiff_space.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hx_cd1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (h p.1) p.2) U :=
    (contDiffOn_deriv_h_int sol).of_le (by norm_num)
  have h_inv_cd1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (h p.1 p.2)⁻¹) U :=
    h_cd1.inv fun p hp ↦ (sol.h_pos p.1 hp.1.le p.2 (Ioo_subset_Icc_self hp.2)).ne'
  have hG1 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ (h p.1 p.2)⁻¹ * (h p.1 p.2 * v p.1 p.2 + P.μ * deriv (h p.1) p.2) ^ 2) U :=
    h_inv_cd1.mul (((h_cd1.mul v_cd1).add (contDiffOn_const.mul hx_cd1)).pow 2)
  refine hasDerivAt_intervalIntegral_of_contDiffOn_eq hU hG1 hsub fun x hx ↦ ?_
  have hxI := uIcc_trunc_subset_Ioo P n hx
  have hh_pos := sol.h_pos t ht.le x (Ioo_subset_Icc_self hxI)
  have h1 := hasDerivAt_h_time sol ht (Ioo_subset_Icc_self hxI)
  have h2 := hasDerivAt_v_time sol ht (Ioo_subset_Icc_self hxI)
  have h1' : HasDerivAt (fun s ↦ h s x) (deriv (fun s ↦ h s x) t) t := by
    simpa [h1.deriv] using h1
  have h2' : HasDerivAt (fun s ↦ v s x) (deriv (fun s ↦ v s x) t) t := by
    simpa [h2.deriv] using h2
  have hdh := hasDerivAt_deriv_h_time sol ht hxI
  have hφ := (h1'.fun_mul h2').fun_add (hdh.const_mul P.μ)
  exact ((h1'.fun_inv hh_pos.ne').fun_mul (hφ.fun_pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_truncW {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (truncW P h v n)
      (-P.μ * P.g * (∫ x in truncA P n..truncB P n, deriv (h t) x ^ 2) -
        P.μ * P.σ * (∫ x in truncA P n..truncB P n,
          iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
        f t * (∫ x in truncA P n..truncB P n, (h t x * v t x + P.μ * deriv (h t) x)) +
        (bdyW P h v t (truncB P n) - bdyW P h v t (truncA P n))) t := by
  obtain ⟨hii1, hd1⟩ := hasDerivAt_trunc_inv_h_phi_sq sol n ht
  obtain ⟨hii2, hd2⟩ := hasDerivAt_trunc_h_sub_hStar_sq sol n ht
  obtain ⟨hii3, hd3⟩ := hasDerivAt_trunc_surf sol n ht
  have hd_tot := ((hd1.const_mul (1 / 2 : ℝ)).fun_add (hd2.const_mul (P.g / 2))).fun_add
    (hd3.const_mul P.σ)
  have hbdy_deriv : ∀ x ∈ uIcc (truncA P n) (truncB P n),
      HasDerivAt (bdyW P h v t)
        ((-(1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t / h t x ^ 2) *
            (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
          (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) *
            (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
              P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) +
          (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
          P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2))) -
          (-P.μ * P.g * deriv (h t) x ^ 2 -
            P.μ * P.σ * (iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
            f t * (h t x * v t x + P.μ * deriv (h t) x))) x :=
    fun x hx ↦ hasDerivAt_bdyW sol ht (uIcc_trunc_subset_Ioo P n hx)
  have hsub_uIcc : uIcc (truncA P n) (truncB P n) ⊆ uIcc 0 P.L :=
    uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨(truncA_pos P n).le,
        ((truncA_lt_truncB P n).trans (truncB_lt_L P n)).le⟩))
      (mem_uIcc.2 (Or.inl ⟨((truncA_pos P n).trans (truncA_lt_truncB P n)).le,
        (truncB_lt_L P n).le⟩))
  have hiA : IntervalIntegrable (fun x ↦ deriv (h t) x ^ 2) volume (truncA P n) (truncB P n) :=
    (sol.memS ht.le).intervalIntegrable_deriv_h_sq.mono_set hsub_uIcc
  have hiB : IntervalIntegrable
      (fun x ↦ iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ))
      volume (truncA P n) (truncB P n) :=
    (sol.intervalIntegrable_iteratedDeriv_two_h_weighted ht).mono_set hsub_uIcc
  have hiC : IntervalIntegrable (fun x ↦ h t x * v t x + P.μ * deriv (h t) x)
      volume (truncA P n) (truncB P n) := by
    have h1 : IntervalIntegrable (fun x ↦ h t x * v t x) volume 0 P.L := by
      have hc : ContinuousOn (fun x ↦ h t x * v t x) (Icc 0 P.L) :=
        (sol.h_slice_contDiffOn ht.le).continuousOn.mul
          (sol.v_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun _ hy ↦ ⟨ht.le, hy⟩)
      exact hc.intervalIntegrable_of_Icc P.L_pos.le
    have h2 : IntervalIntegrable (fun x ↦ P.μ * deriv (h t) x) volume 0 P.L :=
      (sol.memS ht.le).intervalIntegrable_deriv_h.const_mul P.μ
    exact (h1.add h2).mono_set hsub_uIcc
  have hii_rhs : IntervalIntegrable
      (fun x ↦ -P.μ * P.g * deriv (h t) x ^ 2 -
        P.μ * P.σ * (iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
        f t * (h t x * v t x + P.μ * deriv (h t) x))
      volume (truncA P n) (truncB P n) :=
    (((hiA.const_mul (-P.μ * P.g)).congr_ae (Eventually.of_forall fun _ ↦ by ring)).sub
      ((hiB.const_mul (P.μ * P.σ)).congr_ae (Eventually.of_forall fun _ ↦ by ring))).add
      (hiC.const_mul (f t))
  have hii_1' : IntervalIntegrable
      (fun x ↦ -(1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t / h t x ^ 2) *
          (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
        (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) *
          (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
            P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x))
      volume (truncA P n) (truncB P n) :=
    (hii1.const_mul (1 / 2 : ℝ)).congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hii_lhs : IntervalIntegrable
      (fun x ↦ -(1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t / h t x ^ 2) *
          (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
        (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) *
          (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
            P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) +
        (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
        P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
          Real.sqrt (1 + deriv (h t) x ^ 2)))
      volume (truncA P n) (truncB P n) :=
    (hii_1'.add (hii2.const_mul (P.g / 2))).add (hii3.const_mul P.σ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hbdy_deriv (hii_lhs.sub hii_rhs)
  rw [intervalIntegral.integral_sub hii_lhs hii_rhs] at hftc
  have hcomb :
      (1 / 2 : ℝ) * (∫ x in truncA P n..truncB P n,
          -(deriv (fun s ↦ h s x) t / h t x ^ 2) * (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
          (h t x)⁻¹ * (2 * (h t x * v t x + P.μ * deriv (h t) x) *
            (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
              P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x))) +
        (P.g / 2) * (∫ x in truncA P n..truncB P n,
          2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
        P.σ * (∫ x in truncA P n..truncB P n,
          deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2)) =
      ∫ x in truncA P n..truncB P n,
        (-(1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t / h t x ^ 2) *
            (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
          (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) *
            (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
              P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) +
          (P.g / 2) * (2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) +
          P.σ * (deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have heq1 :
        (∫ x in truncA P n..truncB P n, (1 / 2 : ℝ) *
          (-(deriv (fun s ↦ h s x) t / h t x ^ 2) * (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
            (h t x)⁻¹ * (2 * (h t x * v t x + P.μ * deriv (h t) x) *
              (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
                P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x)))) =
        ∫ x in truncA P n..truncB P n,
          (-(1 / 2 : ℝ) * (deriv (fun s ↦ h s x) t / h t x ^ 2) *
              (h t x * v t x + P.μ * deriv (h t) x) ^ 2 +
            (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) *
              (deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t +
                P.μ * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x)) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [heq1, ← intervalIntegral.integral_add hii_1' (hii2.const_mul _),
      ← intervalIntegral.integral_add (hii_1'.add (hii2.const_mul _)) (hii3.const_mul _)]
  have hrhs :
      ∫ x in truncA P n..truncB P n,
        (-P.μ * P.g * deriv (h t) x ^ 2 -
          P.μ * P.σ * (iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
          f t * (h t x * v t x + P.μ * deriv (h t) x)) =
      -P.μ * P.g * (∫ x in truncA P n..truncB P n, deriv (h t) x ^ 2) -
        P.μ * P.σ * (∫ x in truncA P n..truncB P n,
          iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
        f t * (∫ x in truncA P n..truncB P n, (h t x * v t x + P.μ * deriv (h t) x)) := by
    rw [intervalIntegral.integral_add ((hiA.const_mul (-P.μ * P.g)).sub (hiB.const_mul (P.μ * P.σ)))
        (hiC.const_mul (f t)),
      intervalIntegral.integral_sub (hiA.const_mul (-P.μ * P.g)) (hiB.const_mul (P.μ * P.σ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  refine hd_tot.congr_deriv ?_
  rw [hcomb]
  linarith [hftc, hrhs]

private lemma tendstoUniformlyOn_bdyW_zero {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    TendstoUniformlyOn (fun n t ↦ bdyW P h v t (truncB P n) - bdyW P h v t (truncA P n))
      (fun _ ↦ 0) atTop (Icc t₁ t₂) := by
  obtain ⟨M2, _, hM2⟩ := exists_bound_iteratedDeriv_two sol ht₁ (t₂ := t₂)
  obtain ⟨M_inv, M_h, M_v, M_hx, M_ht, _, _, hMinv_nn, hMh_nn, hMv_nn, hMhx_nn, _, _, _,
    hMinv, hMh, hMv, hMhx, hMht, _, _⟩ := exists_bounds_on_compact sol ht₁ (t₂ := t₂)
  have hK_ci : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ici 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun t ht ↦ (ht₁.trans_le ht.1).le) Subset.rfl
  have hv_zero := tendstoUniformlyOn_bdy_zero P (sol.v_cont.mono hK_ci)
    (fun t ht ↦ sol.v_bc_left t (ht₁.trans_le ht.1).le)
    (fun t ht ↦ sol.v_bc_right t (ht₁.trans_le ht.1).le)
  have hhx_cont : ContinuousOn (Function.uncurry fun t x ↦ hxCont P h (t, x))
      (Icc t₁ t₂ ×ˢ Icc 0 P.L) :=
    ((continuousOn_hxCont sol).mono hK_ci).congr fun _ _ ↦ rfl
  have hhx_zero := tendstoUniformlyOn_bdy_zero P hhx_cont
    (fun t ht ↦ hxCont_zero_left sol (ht₁.trans_le ht.1).le)
    (fun t ht ↦ hxCont_zero_right sol (ht₁.trans_le ht.1).le)
  have hphi_cont : ContinuousOn
      (Function.uncurry fun t x ↦ h t x * v t x + P.μ * hxCont P h (t, x))
      (Icc t₁ t₂ ×ˢ Icc 0 P.L) :=
    ((sol.h_contDiff_base.continuousOn.mono hK_ci).mul (sol.v_cont.mono hK_ci)).add
      (continuousOn_const.mul ((continuousOn_hxCont sol).mono hK_ci))
  have hphi_zero := tendstoUniformlyOn_bdy_zero P hphi_cont
    (fun t ht ↦ by
      simp [sol.v_bc_left t (ht₁.trans_le ht.1).le, hxCont_zero_left sol (ht₁.trans_le ht.1).le])
    (fun t ht ↦ by
      simp [sol.v_bc_right t (ht₁.trans_le ht.1).le,
        hxCont_zero_right sol (ht₁.trans_le ht.1).le])
  let cV (t x : ℝ) : ℝ :=
    -(1 / 2 : ℝ) * (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) ^ 2 -
      P.g * (h t x - P.hStar) * h t x
  let cPhi (t x : ℝ) : ℝ := P.σ * iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)
  let cHx (t x : ℝ) : ℝ := P.σ * deriv (fun s ↦ h s x) t / Real.sqrt (1 + deriv (h t) x ^ 2)
  have hsig_nn : 0 ≤ P.σ := P.sigma_pos.le
  have hmu_nn : 0 ≤ P.μ := P.mu_pos.le
  have hg_nn : 0 ≤ P.g := P.g_pos.le
  let MV := (1 / 2 : ℝ) * M_inv * (M_h * M_v + P.μ * M_hx) ^ 2 + P.g * (M_h + |P.hStar|) * M_h
  let MPhi := P.σ * M2
  let MHx := P.σ * M_ht
  have hcV_bd : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |cV t x| ≤ MV := by
    intro t ht x hx
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hxI := Ioo_subset_Icc_self hx
    have hinv_bd : |(h t x)⁻¹| ≤ M_inv := hMinv t ht x hxI
    have hh_bd : |h t x| ≤ M_h := hMh t ht x hxI
    have hv_bd : |v t x| ≤ M_v := hMv t ht x hxI
    have hhx_bd : |deriv (h t) x| ≤ M_hx := by
      rw [deriv_h_eq_hxCont sol ht_pos.le hx]
      exact hMhx t ht x hxI
    have hphi_bd : |h t x * v t x + P.μ * deriv (h t) x| ≤ M_h * M_v + P.μ * M_hx := by
      have htri := abs_add_le (h t x * v t x) (P.μ * deriv (h t) x)
      rw [abs_mul, abs_mul, abs_of_pos P.mu_pos] at htri
      have : |h t x| * |v t x| + P.μ * |deriv (h t) x| ≤ M_h * M_v + P.μ * M_hx := by gcongr
      linarith
    have h1 : |-(1 / 2 : ℝ) * (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) ^ 2| ≤
        (1 / 2 : ℝ) * M_inv * (M_h * M_v + P.μ * M_hx) ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_pow]
      have hsq : |h t x * v t x + P.μ * deriv (h t) x| ^ 2 ≤ (M_h * M_v + P.μ * M_hx) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hphi_bd 2
      gcongr
    have h2 : |P.g * (h t x - P.hStar) * h t x| ≤ P.g * (M_h + |P.hStar|) * M_h := by
      rw [abs_mul, abs_mul, abs_of_pos P.g_pos]
      have hsub := abs_sub (h t x) P.hStar
      gcongr
      linarith
    dsimp only [cV, MV]
    have htri := abs_sub (-(1 / 2 : ℝ) * (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) ^ 2)
      (P.g * (h t x - P.hStar) * h t x)
    linarith
  have hcPhi_bd : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |cPhi t x| ≤ MPhi := by
    intro t ht x hx
    have h2_bd : |iteratedDeriv 2 (h t) x| ≤ M2 := hM2 t ht x hx
    have hden_ge : 1 ≤ (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.one_rpow (3 / 2 : ℝ)]
      exact Real.rpow_le_rpow zero_le_one (by linarith [sq_nonneg (deriv (h t) x)]) (by norm_num)
    dsimp only [cPhi, MPhi]
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_mul,
      abs_of_pos P.sigma_pos]
    exact (div_le_self (by positivity) hden_ge).trans (by gcongr)
  have hcHx_bd : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |cHx t x| ≤ MHx := by
    intro t ht x hx
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hxI := Ioo_subset_Icc_self hx
    have hht_bd : |deriv (fun s ↦ h s x) t| ≤ M_ht := by
      rw [(hasDerivAt_h_time sol ht_pos hxI).deriv]
      exact hMht t ht x hxI
    have hden_ge : 1 ≤ Real.sqrt (1 + deriv (h t) x ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [sq_nonneg (deriv (h t) x)]
    dsimp only [cHx, MHx]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos P.sigma_pos]
    exact (div_le_self (by positivity) hden_ge).trans (by gcongr)
  have hVA := tendstoUniformlyOn_mul_zero (M := MV)
    (fun n t ht ↦ hcV_bd t ht (truncA P n) (uIcc_trunc_subset_Ioo P n (left_mem_uIcc))) hv_zero.1
  have hVB := tendstoUniformlyOn_mul_zero (M := MV)
    (fun n t ht ↦ hcV_bd t ht (truncB P n) (uIcc_trunc_subset_Ioo P n (right_mem_uIcc))) hv_zero.2
  have hPA := tendstoUniformlyOn_mul_zero (M := MPhi)
    (fun n t ht ↦ hcPhi_bd t ht (truncA P n) (uIcc_trunc_subset_Ioo P n (left_mem_uIcc)))
    hphi_zero.1
  have hPB := tendstoUniformlyOn_mul_zero (M := MPhi)
    (fun n t ht ↦ hcPhi_bd t ht (truncB P n) (uIcc_trunc_subset_Ioo P n (right_mem_uIcc)))
    hphi_zero.2
  have hHA := tendstoUniformlyOn_mul_zero (M := MHx)
    (fun n t ht ↦ hcHx_bd t ht (truncA P n) (uIcc_trunc_subset_Ioo P n (left_mem_uIcc))) hhx_zero.1
  have hHB := tendstoUniformlyOn_mul_zero (M := MHx)
    (fun n t ht ↦ hcHx_bd t ht (truncB P n) (uIcc_trunc_subset_Ioo P n (right_mem_uIcc))) hhx_zero.2
  have h_eq : ∀ (n : ℕ) (t : ℝ), t ∈ Icc t₁ t₂ →
      bdyW P h v t (truncB P n) - bdyW P h v t (truncA P n) =
        (cV t (truncB P n) * v t (truncB P n) +
          cPhi t (truncB P n) * (h t (truncB P n) * v t (truncB P n) +
            P.μ * hxCont P h (t, truncB P n)) +
          cHx t (truncB P n) * hxCont P h (t, truncB P n)) -
        (cV t (truncA P n) * v t (truncA P n) +
          cPhi t (truncA P n) * (h t (truncA P n) * v t (truncA P n) +
            P.μ * hxCont P h (t, truncA P n)) +
          cHx t (truncA P n) * hxCont P h (t, truncA P n)) := by
    intro n t ht
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hA_int := uIcc_trunc_subset_Ioo P n (left_mem_uIcc)
    have hB_int := uIcc_trunc_subset_Ioo P n (right_mem_uIcc)
    dsimp only [bdyW, cV, cPhi, cHx]
    rw [deriv_h_eq_hxCont sol ht_pos.le hA_int, deriv_h_eq_hxCont sol ht_pos.le hB_int]
    ring
  have hsum := (((hVB.add hPB).add hHB).sub ((hVA.add hPA).add hHA)).congr_right
    (g := fun _ ↦ 0) fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply, add_zero, sub_zero]
  exact hsum.congr (Eventually.of_forall fun n t ht ↦ (h_eq n t ht).symm)

/-- **Lemma 2 (`(37)`)**: For every classical solution and all `t > 0`, the time derivative of
the modified energy `W(h[t], v[t])` equals
`-μ g ∫₀ᴸ hₓ(t, x)² dx - μ σ ∫₀ᴸ hₓₓ(t, x)² / (1 + hₓ(t, x)²)^{3/2} dx +
f(t) ∫₀ᴸ (h(t, x) v(t, x) + μ hₓ(t, x)) dx`. -/
theorem IsTankClassicalSolution.lemma2_energyW_deriv
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ P.energyW (h s) (v s))
      (-P.μ * P.g * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) -
        P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
        f t * (∫ x in (0 : ℝ)..P.L, (h t x * v t x + P.μ * deriv (h t) x))) t := by
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := t + 1
  have ht₁ : 0 < t₁ := half_pos ht
  have ht_mem : t ∈ Ioo t₁ t₂ := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩
  obtain ⟨M2, _, hM2⟩ := exists_bound_iteratedDeriv_two sol ht₁ (t₂ := t₂)
  obtain ⟨M_inv, M_h, M_v, M_hx, _, _, M_f, hMinv_nn, hMh_nn, hMv_nn, hMhx_nn, _, _, _,
    hMinv, hMh, hMv, hMhx, _, _, hMf⟩ := exists_bounds_on_compact sol ht₁ (t₂ := t₂)
  have hmu_nn : 0 ≤ P.μ := P.mu_pos.le
  have h_unif_hx2 : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, deriv (h s) x ^ 2)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, deriv (h s) x ^ 2) atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P (M := M_hx ^ 2)
      (fun s hs ↦ (sol.memS (ht₁.trans_le hs.1).le).intervalIntegrable_deriv_h_sq)
      fun s hs x hx ↦ ?_
    rw [deriv_h_eq_hxCont sol (ht₁.trans_le hs.1).le hx, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMhx s hs x (Ioo_subset_Icc_self hx)) 2
  have h_unif_h2w : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n,
        iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ))
      (fun s ↦ ∫ x in (0 : ℝ)..P.L,
        iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ))
      atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P (M := M2 ^ 2)
      (fun s hs ↦ sol.intervalIntegrable_iteratedDeriv_two_h_weighted (ht₁.trans_le hs.1))
      fun s hs x hx ↦ ?_
    have hbd := hM2 s hs x hx
    have hden_ge : 1 ≤ (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.one_rpow (3 / 2 : ℝ)]
      exact Real.rpow_le_rpow zero_le_one (by linarith [sq_nonneg (deriv (h s) x)]) (by norm_num)
    have hnn : 0 ≤ iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    rw [abs_of_nonneg hnn]
    refine (div_le_self (sq_nonneg _) hden_ge).trans ?_
    rw [← sq_abs (iteratedDeriv 2 (h s) x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have h_unif_phi : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, (h s x * v s x + P.μ * deriv (h s) x))
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, (h s x * v s x + P.μ * deriv (h s) x))
      atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P (M := M_h * M_v + P.μ * M_hx)
      (fun s hs ↦ by
        have hc : ContinuousOn (fun x ↦ h s x * v s x) (Icc 0 P.L) :=
          (sol.h_slice_contDiffOn (ht₁.trans_le hs.1).le).continuousOn.mul
            (sol.v_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ hy ↦ ⟨(ht₁.trans_le hs.1).le, hy⟩)
        exact (hc.intervalIntegrable_of_Icc P.L_pos.le).add
          ((sol.memS (ht₁.trans_le hs.1).le).intervalIntegrable_deriv_h.const_mul P.μ))
      fun s hs x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self hx
    have hh_bd : |h s x| ≤ M_h := hMh s hs x hxI
    have hv_bd : |v s x| ≤ M_v := hMv s hs x hxI
    have hhx_bd : |deriv (h s) x| ≤ M_hx := by
      rw [deriv_h_eq_hxCont sol (ht₁.trans_le hs.1).le hx]
      exact hMhx s hs x hxI
    have htri := abs_add_le (h s x * v s x) (P.μ * deriv (h s) x)
    rw [abs_mul, abs_mul, abs_of_pos P.mu_pos] at htri
    have : |h s x| * |v s x| + P.μ * |deriv (h s) x| ≤ M_h * M_v + P.μ * M_hx := by gcongr
    linarith
  have h_unif_1 := tendstoUniformlyOn_bounded_mul (c := fun _ ↦ -P.μ * P.g) (M := P.μ * P.g)
    (fun _ _ ↦ by
      rw [show -P.μ * P.g = -(P.μ * P.g) by ring, abs_neg, abs_mul,
        abs_of_pos P.mu_pos, abs_of_pos P.g_pos])
    h_unif_hx2
  have h_unif_2 := tendstoUniformlyOn_bounded_mul (c := fun _ ↦ P.μ * P.σ) (M := P.μ * P.σ)
    (fun _ _ ↦ by rw [abs_mul, abs_of_pos P.mu_pos, abs_of_pos P.sigma_pos])
    h_unif_h2w
  have h_unif_3 := tendstoUniformlyOn_bounded_mul (c := f) (M := M_f) hMf h_unif_phi
  have h_unif_bdy := tendstoUniformlyOn_bdyW_zero sol (t₂ := t₂) ht₁
  have h_unif_deriv : TendstoUniformlyOn
      (fun n s ↦ -P.μ * P.g * (∫ x in truncA P n..truncB P n, deriv (h s) x ^ 2) -
        P.μ * P.σ * (∫ x in truncA P n..truncB P n,
          iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ)) +
        f s * (∫ x in truncA P n..truncB P n, (h s x * v s x + P.μ * deriv (h s) x)) +
        (bdyW P h v s (truncB P n) - bdyW P h v s (truncA P n)))
      (fun s ↦ -P.μ * P.g * (∫ x in (0 : ℝ)..P.L, deriv (h s) x ^ 2) -
        P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ)) +
        f s * (∫ x in (0 : ℝ)..P.L, (h s x * v s x + P.μ * deriv (h s) x))) atTop (Ioo t₁ t₂) :=
    (((h_unif_1.sub h_unif_2).add h_unif_3).add h_unif_bdy).mono Ioo_subset_Icc_self
      |>.congr_right fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply, add_zero]
  have h_unif_W1 : TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n,
        (h s x)⁻¹ * (h s x * v s x + P.μ * deriv (h s) x) ^ 2)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, (h s x)⁻¹ * (h s x * v s x + P.μ * deriv (h s) x) ^ 2)
      atTop (Icc t₁ t₂) := by
    refine tendstoUniformlyOn_trunc_integral P
      (M := M_inv * (M_h * M_v + P.μ * M_hx) ^ 2)
      (fun s hs ↦ (sol.memS (ht₁.trans_le hs.1).le).intervalIntegrable_inv_h_mul_phi_sq)
      fun s hs x hx ↦ ?_
    have hxI := Ioo_subset_Icc_self hx
    have hinv_bd : |(h s x)⁻¹| ≤ M_inv := hMinv s hs x hxI
    have hh_bd : |h s x| ≤ M_h := hMh s hs x hxI
    have hv_bd : |v s x| ≤ M_v := hMv s hs x hxI
    have hhx_bd : |deriv (h s) x| ≤ M_hx := by
      rw [deriv_h_eq_hxCont sol (ht₁.trans_le hs.1).le hx]
      exact hMhx s hs x hxI
    have hphi_bd : |h s x * v s x + P.μ * deriv (h s) x| ≤ M_h * M_v + P.μ * M_hx := by
      have htri := abs_add_le (h s x * v s x) (P.μ * deriv (h s) x)
      rw [abs_mul, abs_mul, abs_of_pos P.mu_pos] at htri
      have : |h s x| * |v s x| + P.μ * |deriv (h s) x| ≤ M_h * M_v + P.μ * M_hx := by gcongr
      linarith
    rw [abs_mul, abs_pow]
    have hsq : |h s x * v s x + P.μ * deriv (h s) x| ^ 2 ≤ (M_h * M_v + P.μ * M_hx) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hphi_bd 2
    gcongr
  have h_unif_W2 := tendstoUniformlyOn_trunc_h_sub_hStar_sq sol ht₁ hMh
  have h_unif_W3 := tendstoUniformlyOn_trunc_surf sol ht₁ hMhx
  have h_pt_W : ∀ s ∈ Ioo t₁ t₂,
      Tendsto (fun n ↦ truncW P h v n s) atTop (𝓝 (P.energyW (h s) (v s))) := by
    intro s hs
    have hs_icc := Ioo_subset_Icc_self hs
    have h1 := ((tendstoUniformlyOn_bounded_mul (c := fun _ ↦ (1 / 2 : ℝ)) (M := 1 / 2)
      (fun _ _ ↦ by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
      h_unif_W1).tendsto_at hs_icc)
    have h2 := ((tendstoUniformlyOn_bounded_mul (c := fun _ ↦ P.g / 2) (M := P.g / 2)
      (fun _ _ ↦ by rw [abs_of_nonneg (div_nonneg P.g_pos.le zero_le_two)])
      h_unif_W2).tendsto_at hs_icc)
    have h3 := ((tendstoUniformlyOn_bounded_mul (c := fun _ ↦ P.σ) (M := P.σ)
      (fun _ _ ↦ by rw [abs_of_pos P.sigma_pos]) h_unif_W3).tendsto_at hs_icc)
    rw [energyW_def]
    exact (h1.add h2).add h3
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif_deriv
    (Eventually.of_forall fun n s hs ↦ hasDerivAt_truncW sol n (ht₁.trans hs.1))
    h_pt_W ht_mem

/-- Time derivative of the Control Lyapunov Functional `t ↦ V(ξ(t), w(t), h[t], v[t])` for
`t > 0` along any classical solution, expressed directly in terms of `δ`, `E'(t)`, `W'(t)`, and
the tank-position/velocity ODE derivatives. -/
theorem IsTankClassicalSolution.hasDerivAt_lyapV
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (q k δ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ P.lyapV q k δ (ξ s) (w s) (h s) (v s))
      (δ * (-P.μ * (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) +
          f t * (∫ x in (0 : ℝ)..P.L, h t x * v t x)) +
        (-P.μ * P.g * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) -
          P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
            iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
          f t * (∫ x in (0 : ℝ)..P.L, (h t x * v t x + P.μ * deriv (h t) x))) +
        q * k ^ 2 * ξ t * w t + q * (w t + k * ξ t) * (-f t + k * w t)) t := by
  have hE := (sol.lemma2_energyE_deriv ht).const_mul δ
  have hW := sol.lemma2_energyW_deriv ht
  have hxi : HasDerivAt ξ (w t) t := (sol.ode_xi t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hw : HasDerivAt w (-f t) t := (sol.ode_w t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hxi2 : HasDerivAt (fun s ↦ (q * k ^ 2 / 2) * ξ s ^ 2) (q * k ^ 2 * ξ t * w t) t := by
    have hsq := ((hxi.fun_pow 2).const_mul (q * k ^ 2 / 2))
    refine hsq.congr_deriv ?_
    ring
  have hwk2 : HasDerivAt (fun s ↦ (q / 2) * (w s + k * ξ s) ^ 2)
      (q * (w t + k * ξ t) * (-f t + k * w t)) t := by
    have hlin := hw.fun_add (hxi.const_mul k)
    have hsq := (hlin.fun_pow 2).const_mul (q / 2)
    refine hsq.congr_deriv ?_
    ring
  have htot := ((hE.fun_add hW).fun_add hxi2).fun_add hwk2
  simpa only [lyapV_def, add_assoc] using htot

end TankParameters

end Papers.arxiv_2301_01688
