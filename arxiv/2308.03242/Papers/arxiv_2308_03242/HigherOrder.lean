module

/- Source paper attribution (adapted work):
Title: Analysis Accelerated Mirror Descent via High-resolution ODEs
Authors: Ya-xiang Yuan and Yi Zhang
Source: arXiv:2308.03242 (v1), https://arxiv.org/abs/2308.03242
Copyright: Copyright (c) 2023 Ya-xiang Yuan and Yi Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2308_03242.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Higher-Order Accelerated Mirror Descent

Smoothness and Fréchet differentiability of the Banach-space Legendre–Fenchel conjugate $\varphi^*$
of a $p$-th order $\sigma$-strongly convex potential $\varphi$, Bregman-divergence symmetry between
$\varphi^*$ and $\varphi$, one-step Lyapunov descent for higher-order mirror descent,
$O(1 / (C s k^{(p)}))$ objective-value convergence rate, and $o(1 / k^{p+1})$ convergence rate of
the minimum dual gradient norm $\min_{0 \le i \le k} \|Df(y_i)\|_*^{p/(p-1)}$.

## Main declarations

- Conjugate smoothness, differentiability, and Bregman symmetry:
  `banachConjugate_upper_bound_of_isMaxOn`, `exists_isMaxOn_of_isPthStronglyConvex`,
  `fderiv_banachConjugateGrad_eq`, `banachConjugateGrad_fderiv_eq`,
  `hasFDerivAt_banachConjugate_of_isPthStronglyConvex`,
  `differentiable_banachConjugate_of_isPthStronglyConvex`,
  `banachConjugate_smoothness_of_isPthStronglyConvex`,
  `bregmanDivergence_banachConjugate_eq`.
- Higher-order mirror-descent Lyapunov descent and convergence rates:
  `higherOrderLyapunov_sub_le`, `higherOrderLyapunov_nonneg`, `higherOrderLyapunov_zero`,
  `higherOrderMirror_sub_le`, `higherOrderMirror_min_grad_norm_succ_isLittleO`,
  `higherOrderMirror_min_grad_norm_isLittleO`.

## Source correspondence

Anchored to `mirror.tex` (`arXiv:2308.03242v1`):

- Section 3.4: `banachConjugate_upper_bound_of_isMaxOn`,
  `exists_isMaxOn_of_isPthStronglyConvex`, `fderiv_banachConjugateGrad_eq`,
  `banachConjugateGrad_fderiv_eq`, `hasFDerivAt_banachConjugate_of_isPthStronglyConvex`,
  `differentiable_banachConjugate_of_isPthStronglyConvex`,
  `banachConjugate_smoothness_of_isPthStronglyConvex`,
  `bregmanDivergence_banachConjugate_eq`.
- Section 3.4 & Appendix B.3:
  `higherOrderLyapunov_sub_le`, `higherOrderLyapunov_nonneg`, `higherOrderLyapunov_zero`,
  `higherOrderMirror_sub_le`, `higherOrderMirror_min_grad_norm_succ_isLittleO`,
  `higherOrderMirror_min_grad_norm_isLittleO`.

## Formalization Notes

- In `\label{eq:wibisonomirrormap}`, the primal update is written
  $x_{k+1} = \frac{p}{k+p} z_k + \frac{k}{k+p} y_k$ omitting the dual-to-primal mirror map
  $\nabla \varphi^*(z_k)$ used throughout the proof of `\label{thm:7}` in Appendix B.3; the
  theorems in this file use `IsHigherOrderMirrorSeq` with `banachConjugateGrad φ (z k)`.
- In Appendix B.3, the linear pairing term in the expansion of
  $D_{\varphi^*}(z_{k+1}, z^*) - D_{\varphi^*}(z_k, z^*)$ is printed with a plus sign
  $+\langle \nabla \varphi^*(z^*), z_{k+1} - z_k \rangle$ and immediately applied with the
  correct minus sign $-\langle \nabla \varphi^*(z^*), z_{k+1} - z_k \rangle$.
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2308_03242

section HigherOrderConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Smoothness and Fréchet differentiability of the Banach conjugate -/

private lemma fderiv_eq_of_isMaxOn {φ : E → ℝ} (hdiff : Differentiable ℝ φ)
    {z : StrongDual ℝ E} {x : E} (hx : IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x) :
    fderiv ℝ φ x = z := by
  ext v
  let g : ℝ → ℝ := fun t ↦ z (x + t • v) - φ (x + t • v)
  have hmax : IsLocalMax g 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [g] using hx (Set.mem_univ (x + t • v))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg : HasDerivAt g (z v - fderiv ℝ φ x v) 0 := by
    have hz_line : (fun t : ℝ ↦ z (x + t • v)) = fun t : ℝ ↦ z x + t * z v := by
      ext t; simp [map_add, map_smul, smul_eq_mul]
    have h1 : HasDerivAt (fun t : ℝ ↦ z (x + t • v)) (z v) 0 := by
      rw [hz_line]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z v)).const_add (z x)
    have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
      simpa using (hdiff x).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (fderiv ℝ φ x v) 0 :=
      hφ0.comp_hasDerivAt 0 hline
    exact h1.sub h2
  have h0 : z v - fderiv ℝ φ x v = 0 := hmax.hasDerivAt_eq_zero hg
  linarith

private lemma holderConjugate_div_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) / ((p : ℝ) - 1)).HolderConjugate (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  refine
    { inv_add_inv_eq_inv := ?_
      left_pos := div_pos hp_pos hp1_pos
      right_pos := hp_pos }
  rw [inv_one, inv_div]
  field_simp [hp_pos.ne']
  ring

private lemma young_power_bound {p : ℕ} {σ : ℝ} (hp : 2 ≤ p) (hσ : 0 < σ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v - (σ / (p : ℝ)) * v ^ p ≤
      (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        u ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  set q₁ : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq₁_pos : 0 < q₁ := div_pos hp_pos hp1_pos
  set a : ℝ := σ ^ (-((1 : ℝ) / (p : ℝ))) * u
  set b : ℝ := σ ^ ((1 : ℝ) / (p : ℝ)) * v
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hσ.le _) hu
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hσ.le _) hv
  have hab : a * b = u * v := by
    calc a * b = (σ ^ (-((1 : ℝ) / (p : ℝ))) * σ ^ ((1 : ℝ) / (p : ℝ))) * (u * v) := by ring
      _ = σ ^ (-((1 : ℝ) / (p : ℝ)) + (1 : ℝ) / (p : ℝ)) * (u * v) := by
          rw [← Real.rpow_add hσ]
      _ = u * v := by simp
  have ha_pow : a ^ q₁ / q₁ =
      (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) * u ^ q₁ := by
    have hexp : -((1 : ℝ) / (p : ℝ)) * q₁ = -((1 : ℝ) / ((p : ℝ) - 1)) := by
      dsimp only [q₁]
      field_simp [hp_pos.ne', hp1_pos.ne']
    rw [Real.mul_rpow (Real.rpow_nonneg hσ.le _) hu, ← Real.rpow_mul hσ.le, hexp,
      Real.rpow_neg hσ.le, ← Real.inv_rpow hσ.le, one_div σ, div_eq_inv_mul, inv_div]
    ring
  have hb_pow : b ^ (p : ℝ) / (p : ℝ) = (σ / (p : ℝ)) * v ^ p := by
    have hexp : ((1 : ℝ) / (p : ℝ)) * (p : ℝ) = 1 := one_div_mul_cancel hp_pos.ne'
    rw [Real.mul_rpow (Real.rpow_nonneg hσ.le _) hv, ← Real.rpow_mul hσ.le, hexp,
      Real.rpow_one, Real.rpow_natCast]
    ring
  have hy : a * b ≤ a ^ q₁ / q₁ + b ^ (p : ℝ) / (p : ℝ) :=
    Real.young_inequality_of_nonneg ha hb (holderConjugate_div_sub_one hp)
  dsimp only [q₁] at ha_pow hy
  linarith

/-- **Lemma 2 (upper quadratic-power smoothness bound at a maximizer)**: if
$\varphi : E \to \mathbb{R}$ is $p$-th order $\sigma$-strongly convex and $x \in E$ globally
maximizes $u \mapsto z(u) - \varphi(u)$, then for every $z' \in E^*$,
$\varphi^*(z') \le \varphi^*(z) + (z' - z)(x) +
\frac{p - 1}{p} \sigma^{-1/(p-1)} \|z' - z\|_*^{p/(p-1)}$. -/
theorem banachConjugate_upper_bound_of_isMaxOn {p : ℕ} {σ : ℝ} {φ : E → ℝ}
    (hφ : IsPthStronglyConvex p σ φ) {z : StrongDual ℝ E} {x : E}
    (hx : IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x) (z' : StrongDual ℝ E) :
    banachConjugate φ z' ≤
      banachConjugate φ z + (z' - z) x +
        (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          ‖z' - z‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
  have ⟨hp, hσ, _, hdiff, hstr⟩ := hφ
  have hfderiv : fderiv ℝ φ x = z := fderiv_eq_of_isMaxOn hdiff hx
  have hconj_z : banachConjugate φ z = z x - φ x := banachConjugate_eq_of_isMaxOn hx
  rw [banachConjugate_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have hbreg : (σ / (p : ℝ)) * ‖y - x‖ ^ p ≤ φ y - φ x - z (y - x) := by
    simpa [bregmanDivergence_def, hfderiv] using hstr y x
  have hpair : (z' - z) (y - x) ≤ ‖z' - z‖ * ‖y - x‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (ContinuousLinearMap.le_opNorm (z' - z) (y - x)))
  have hid : z' y - φ y =
      (z x - φ x) + (z' - z) x + (z' - z) (y - x) - (φ y - φ x - z (y - x)) := by
    simp only [sub_apply, map_sub]
    ring
  have hy := young_power_bound hp hσ (norm_nonneg (z' - z)) (norm_nonneg (y - x))
  linarith

/-- On a finite-dimensional real normed space $E$, the conjugate maximization problem
$\sup_{u \in E} (z(u) - \varphi(u))$ attains its global maximum for every $z \in E^*$ whenever
$\varphi$ is $p$-th order $\sigma$-strongly convex. -/
theorem exists_isMaxOn_of_isPthStronglyConvex [FiniteDimensional ℝ E] {p : ℕ} {σ : ℝ}
    {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ) (z : StrongDual ℝ E) :
    ∃ x : E, IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x := by
  have ⟨hp, hσ, _, hdiff, hstr⟩ := hφ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsp_pos : 0 < σ / (p : ℝ) := div_pos hσ hp_pos
  let g : E → ℝ := fun u ↦ φ u - z u
  have hg_cont : Continuous g := hdiff.continuous.sub z.continuous
  set c : ℝ := ‖fderiv ℝ φ 0‖ + ‖z‖ + |φ 0 - g 0| + 1
  have hc_nn : 0 ≤ c := by positivity
  set R : ℝ := max 1 (c / (σ / (p : ℝ)))
  have hR_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  have hcoer : ∀ u : E, R < ‖u‖ → g 0 ≤ g u := by
    intro u hu
    have hu1 : 1 ≤ ‖u‖ := le_trans hR_one hu.le
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
    have hp_ge : ‖u‖ * ‖u‖ ≤ ‖u‖ ^ p := by
      rw [← sq]
      exact pow_le_pow_right₀ hu1 hp
    have hc_le : c ≤ (σ / (p : ℝ)) * ‖u‖ := by
      have hdiv : c / (σ / (p : ℝ)) ≤ ‖u‖ := le_trans (le_max_right _ _) hu.le
      have hmul := (div_le_iff₀ hsp_pos).mp hdiv
      linarith [show ‖u‖ * (σ / (p : ℝ)) = (σ / (p : ℝ)) * ‖u‖ by ring]
    have hquad : c * ‖u‖ ≤ (σ / (p : ℝ)) * ‖u‖ ^ p :=
      calc c * ‖u‖ ≤ ((σ / (p : ℝ)) * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right hc_le hu_pos.le
        _ = (σ / (p : ℝ)) * (‖u‖ * ‖u‖) := by ring
        _ ≤ (σ / (p : ℝ)) * ‖u‖ ^ p := mul_le_mul_of_nonneg_left hp_ge hsp_pos.le
    have hlow : (σ / (p : ℝ)) * ‖u‖ ^ p ≤ φ u - φ 0 - fderiv ℝ φ 0 u := by
      simpa [bregmanDivergence_def] using hstr u 0
    have hf0_u : -(‖fderiv ℝ φ 0‖ * ‖u‖) ≤ fderiv ℝ φ 0 u := by
      have habs : |fderiv ℝ φ 0 u| ≤ ‖fderiv ℝ φ 0‖ * ‖u‖ :=
        (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm (fderiv ℝ φ 0) u)
      linarith [(abs_le.mp habs).1]
    have hzu : z u ≤ ‖z‖ * ‖u‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm z u))
    have hconst : |φ 0 - g 0| ≤ |φ 0 - g 0| * ‖u‖ := by
      simpa using mul_le_mul_of_nonneg_left hu1 (abs_nonneg (φ 0 - g 0))
    have hg0_le : g 0 ≤ φ 0 + |φ 0 - g 0| := by linarith [(abs_le.mp (le_refl |φ 0 - g 0|)).1]
    have h1_u : (1 : ℝ) ≤ 1 * ‖u‖ := by simpa using hu1
    dsimp only [g] at hg0_le ⊢
    dsimp only [c] at hquad
    nlinarith [norm_nonneg (fderiv ℝ φ 0), norm_nonneg z, abs_nonneg (φ 0 - (φ 0 - z 0))]
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨x, hx_mem, hx_min⟩ := hcomp.exists_isMinOn hne hg_cont.continuousOn
  refine ⟨x, fun u _ ↦ ?_⟩
  have hgx_le_gu : g x ≤ g u := by
    by_cases hu : u ∈ Metric.closedBall (0 : E) R
    · exact hx_min hu
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
      exact (hx_min (Metric.mem_closedBall_self hR_pos.le)).trans (hcoer u hu)
  change φ x - z x ≤ φ u - z u at hgx_le_gu
  change z u - φ u ≤ z x - φ x
  linarith

/-- First-order stationarity identity $D\varphi(\nabla \varphi^*(z)) = z$ for $p$-th order
$\sigma$-strongly convex $\varphi$ on a finite-dimensional real normed space $E$. -/
theorem fderiv_banachConjugateGrad_eq [FiniteDimensional ℝ E] {p : ℕ} {σ : ℝ}
    {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ) (z : StrongDual ℝ E) :
    fderiv ℝ φ (banachConjugateGrad φ z) = z :=
  fderiv_eq_of_isMaxOn hφ.2.2.2.1
    (banachConjugateGrad_spec_of_exists (exists_isMaxOn_of_isPthStronglyConvex hφ z))

/-- Inverse mirror-map identity $\nabla \varphi^*(D\varphi(x)) = x$ for $p$-th order
$\sigma$-strongly convex $\varphi$ on a real normed space $E$. -/
theorem banachConjugateGrad_fderiv_eq {p : ℕ} {σ : ℝ}
    {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ) (x : E) :
    banachConjugateGrad φ (fderiv ℝ φ x) = x := by
  have ⟨hp, hσ, _, _, hstr⟩ := hφ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsp_pos : 0 < σ / (p : ℝ) := div_pos hσ hp_pos
  have hmax : IsMaxOn (fun u : E ↦ fderiv ℝ φ x u - φ u) Set.univ x := fun u _ ↦ by
    have hbreg : (σ / (p : ℝ)) * ‖u - x‖ ^ p ≤ φ u - φ x - fderiv ℝ φ x (u - x) := by
      simpa [bregmanDivergence_def] using hstr u x
    have hnn : 0 ≤ (σ / (p : ℝ)) * ‖u - x‖ ^ p :=
      mul_nonneg hsp_pos.le (pow_nonneg (norm_nonneg _) p)
    rw [map_sub] at hbreg
    change (fderiv ℝ φ x) u - φ u ≤ (fderiv ℝ φ x) x - φ x
    linarith
  refine banachConjugateGrad_eq_of_isMaxOn_unique hmax fun y hy ↦ ?_
  have hbreg : (σ / (p : ℝ)) * ‖y - x‖ ^ p ≤ φ y - φ x - fderiv ℝ φ x (y - x) := by
    simpa [bregmanDivergence_def] using hstr y x
  have hy_ge : (fderiv ℝ φ x) x - φ x ≤ (fderiv ℝ φ x) y - φ y := hy (Set.mem_univ x)
  rw [map_sub] at hbreg
  have hpow_le : (σ / (p : ℝ)) * ‖y - x‖ ^ p ≤ 0 := by linarith
  have hnorm_pow_le : ‖y - x‖ ^ p ≤ 0 := nonpos_of_mul_nonpos_right hpow_le hsp_pos
  have hnorm_zero : ‖y - x‖ = 0 :=
    le_antisymm (by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hnorm_pow_le (pow_pos hlt p)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

private lemma rpow_isLittleO_self_of_one_lt {E' : Type*} [NormedAddCommGroup E']
    {q : ℝ} (hq : 1 < q) {C : ℝ} (hC : 0 ≤ C) (z₀ : E') :
    (fun z : E' ↦ C * ‖z - z₀‖ ^ q) =o[𝓝 z₀] (fun z : E' ↦ z - z₀) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hC1 : 0 < C + 1 := by linarith
  set δ : ℝ := (ε / (C + 1)) ^ ((1 : ℝ) / (q - 1))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hC1) _
  filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) q))]
  by_cases hzz : z - z₀ = 0
  · rw [hzz, norm_zero, Real.zero_rpow (by linarith : q ≠ 0), mul_zero, mul_zero]
  · have hn_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr hzz
    have hsplit : ‖z - z₀‖ ^ q = ‖z - z₀‖ ^ (q - 1) * ‖z - z₀‖ := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hn_pos, Real.rpow_one]
    have hrpow_le : ‖z - z₀‖ ^ (q - 1) ≤ ε / (C + 1) := by
      calc ‖z - z₀‖ ^ (q - 1) ≤ δ ^ (q - 1) :=
            Real.rpow_le_rpow hn_pos.le hz.le hq1.le
        _ = ε / (C + 1) := by
            dsimp only [δ]
            rw [← Real.rpow_mul (div_nonneg hε.le hC1.le), one_div_mul_cancel hq1.ne',
              Real.rpow_one]
    have hC_le : C * (ε / (C + 1)) ≤ ε := by
      have h1 : C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hC1.le)
      rwa [mul_div_cancel₀ _ hC1.ne'] at h1
    calc C * ‖z - z₀‖ ^ q = (C * ‖z - z₀‖ ^ (q - 1)) * ‖z - z₀‖ := by rw [hsplit]; ring
      _ ≤ (C * (ε / (C + 1))) * ‖z - z₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hC) hn_pos.le
      _ ≤ ε * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hC_le hn_pos.le

/-- **Lemma 2 (Fréchet differentiability of $\varphi^*$)**: if $\varphi : E \to \mathbb{R}$ is
$p$-th order $\sigma$-strongly convex on a finite-dimensional real normed space $E$, then
`banachConjugate φ` is Fréchet differentiable at every $z \in E^*$ with derivative
$w \mapsto w(\nabla \varphi^*(z))$. -/
theorem hasFDerivAt_banachConjugate_of_isPthStronglyConvex [FiniteDimensional ℝ E]
    {p : ℕ} {σ : ℝ} {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ) (z : StrongDual ℝ E) :
    HasFDerivAt (banachConjugate φ)
      (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (banachConjugateGrad φ z)) z := by
  have ⟨hp, hσ, _, _, _⟩ := hφ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  have hq_gt : 1 < (p : ℝ) / ((p : ℝ) - 1) := (one_lt_div hp1_pos).mpr (by linarith)
  set x : E := banachConjugateGrad φ z
  have hx : IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x :=
    banachConjugateGrad_spec_of_exists (exists_isMaxOn_of_isPthStronglyConvex hφ z)
  have hconj_z : banachConjugate φ z = z x - φ x := banachConjugate_eq_of_isMaxOn hx
  set C_p : ℝ := (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
  have hCp_nn : 0 ≤ C_p := by positivity
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(Asymptotics.isLittleO_iff.mp
    (rpow_isLittleO_self_of_one_lt hq_gt hCp_nn z)) hε] with z' hz'
  obtain ⟨x', hx'⟩ := exists_isMaxOn_of_isPthStronglyConvex hφ z'
  have hbdd : BddAbove (Set.range fun u : E ↦ z' u - φ u) :=
    ⟨z' x' - φ x', by rintro _ ⟨u, rfl⟩; exact hx' (Set.mem_univ u)⟩
  have hlow : banachConjugate φ z + (z' - z) x ≤ banachConjugate φ z' := by
    rw [hconj_z, sub_apply, banachConjugate_def]
    have hle : z' x - φ x ≤ sSup (Set.range fun u : E ↦ z' u - φ u) := le_csSup hbdd ⟨x, rfl⟩
    linarith
  have hupp := banachConjugate_upper_bound_of_isMaxOn hφ hx z'
  have hnorm_le :
      ‖banachConjugate φ z' - banachConjugate φ z -
        (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (banachConjugateGrad φ z)) (z' - z)‖ ≤
      ‖C_p * ‖z' - z‖ ^ ((p : ℝ) / ((p : ℝ) - 1))‖ := by
    rw [ContinuousLinearMap.applyₗ_apply_apply, Real.norm_eq_abs, abs_le,
      Real.norm_of_nonneg (mul_nonneg hCp_nn (Real.rpow_nonneg (norm_nonneg _) _))]
    refine ⟨by linarith, ?_⟩
    dsimp only [C_p, x]
    linarith
  exact hnorm_le.trans hz'

/-- Global Fréchet differentiability of `banachConjugate φ` on $E^*$ under $p$-th order
$\sigma$-strong convexity on a finite-dimensional real normed space $E$. -/
theorem differentiable_banachConjugate_of_isPthStronglyConvex [FiniteDimensional ℝ E]
    {p : ℕ} {σ : ℝ} {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ) :
    Differentiable ℝ (banachConjugate φ) := fun z ↦
  (hasFDerivAt_banachConjugate_of_isPthStronglyConvex hφ z).differentiableAt

/-- **Lemma 2 (global $p/(p-1)$-smoothness inequality for $\varphi^*$)**: if
$\varphi : E \to \mathbb{R}$ is $p$-th order $\sigma$-strongly convex on a finite-dimensional real
normed space $E$, then for all $z, z' \in E^*$,
$\varphi^*(z') \le \varphi^*(z) + (z' - z)(\nabla \varphi^*(z)) +
\frac{p - 1}{p} \sigma^{-1/(p-1)} \|z' - z\|_*^{p/(p-1)}$. -/
theorem banachConjugate_smoothness_of_isPthStronglyConvex [FiniteDimensional ℝ E]
    {p : ℕ} {σ : ℝ} {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ)
    (z z' : StrongDual ℝ E) :
    banachConjugate φ z' ≤
      banachConjugate φ z + (z' - z) (banachConjugateGrad φ z) +
        (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          ‖z' - z‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) :=
  banachConjugate_upper_bound_of_isMaxOn hφ
    (banachConjugateGrad_spec_of_exists (exists_isMaxOn_of_isPthStronglyConvex hφ z)) z'

/-- **Bregman-divergence symmetry for Banach conjugates**: if $\varphi : E \to \mathbb{R}$ is
$p$-th order $\sigma$-strongly convex on a finite-dimensional real normed space $E$,
$\nabla \varphi^*(z_0) = x_0$, and $\nabla \varphi^*(z^*) = x^*$, then
$D_{\varphi^*}(z_0, z^*) = D_\varphi(x^*, x_0)$. -/
theorem bregmanDivergence_banachConjugate_eq [FiniteDimensional ℝ E]
    {p : ℕ} {σ : ℝ} {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ)
    {z₀ zStar : StrongDual ℝ E} {x₀ xStar : E}
    (hz₀ : banachConjugateGrad φ z₀ = x₀) (hzStar : banachConjugateGrad φ zStar = xStar) :
    bregmanDivergence (banachConjugate φ) z₀ zStar = bregmanDivergence φ xStar x₀ := by
  have hx₀_max : IsMaxOn (fun u : E ↦ z₀ u - φ u) Set.univ x₀ :=
    hz₀ ▸ banachConjugateGrad_spec_of_exists (exists_isMaxOn_of_isPthStronglyConvex hφ z₀)
  have hxStar_max : IsMaxOn (fun u : E ↦ zStar u - φ u) Set.univ xStar :=
    hzStar ▸ banachConjugateGrad_spec_of_exists (exists_isMaxOn_of_isPthStronglyConvex hφ zStar)
  have hconj₀ : banachConjugate φ z₀ = z₀ x₀ - φ x₀ := banachConjugate_eq_of_isMaxOn hx₀_max
  have hconjStar : banachConjugate φ zStar = zStar xStar - φ xStar :=
    banachConjugate_eq_of_isMaxOn hxStar_max
  have hfderiv₀ : fderiv ℝ φ x₀ = z₀ := hz₀ ▸ fderiv_banachConjugateGrad_eq hφ z₀
  have hfd_conj : HasFDerivAt (banachConjugate φ)
      (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) xStar) zStar :=
    hzStar ▸ hasFDerivAt_banachConjugate_of_isPthStronglyConvex hφ zStar
  rw [hfd_conj.bregmanDivergence_eq, bregmanDivergence_def, hconj₀, hconjStar, hfderiv₀]
  simp only [ContinuousLinearMap.applyₗ_apply_apply, map_sub]
  ring

end HigherOrderConjugate

/-! ### Theorem 7: Higher-order accelerated mirror descent -/

section HigherOrderTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma higherOrder_step_coeff_simpl {p : ℕ} {σ C s : ℝ} (hp : 2 ≤ p) (hσ : 0 < σ)
    (hC : 0 < C) (hs : 0 < s) (r g : ℝ) (hr : 0 ≤ r) (hg : 0 ≤ g) :
    (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        (C * s * (p : ℝ) * r * g) ^ ((p : ℝ) / ((p : ℝ) - 1)) =
      ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        C ^ ((1 : ℝ) / ((p : ℝ) - 1)) * C *
        r ^ ((p : ℝ) / ((p : ℝ) - 1)) * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
        g ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  set q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq_split : q = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
    dsimp only [q]; field_simp [hp1_pos.ne']; ring
  have hC_pow : C ^ q = C * C ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [hq_split, Real.rpow_add hC, Real.rpow_one]
  have hp_pow : (p : ℝ) ^ q = (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [hq_split, Real.rpow_add hp_pos, Real.rpow_one]
  have hσp_pow : (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) =
      ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Real.mul_rpow (by positivity) hp_pos.le, one_div_mul_eq_div]
  have hprod_nn₁ : 0 ≤ C * s * (p : ℝ) * r := by positivity
  have hprod_nn₂ : 0 ≤ C * s * (p : ℝ) := by positivity
  have hprod_nn₃ : 0 ≤ C * s := by positivity
  rw [Real.mul_rpow hprod_nn₁ hg, Real.mul_rpow hprod_nn₂ hr, Real.mul_rpow hprod_nn₃ hp_pos.le,
    Real.mul_rpow hC.le hs.le, hC_pow, hp_pow]
  calc (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        (C * C ^ ((1 : ℝ) / ((p : ℝ) - 1)) * s ^ q *
          ((p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) * r ^ q * g ^ q)
      = ((p : ℝ) - 1) *
          ((1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) *
          C ^ ((1 : ℝ) / ((p : ℝ) - 1)) * C * r ^ q * s ^ q * g ^ q := by
        field_simp [hp_pos.ne']
    _ = ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          C ^ ((1 : ℝ) / ((p : ℝ) - 1)) * C * r ^ q * s ^ q * g ^ q := by rw [hσp_pow]

/-- **Theorem 7 (one-step Lyapunov descent inequality)**: on a finite-dimensional real normed space
$E$, along any sequence satisfying `IsHigherOrderMirrorSeq` and `IsHigherOrderAccelStep` for a
convex differentiable objective $f$ and $p$-th order $\sigma$-strongly convex potential $\varphi$,
$\mathcal{E}(k + 1) - \mathcal{E}(k) \le \bigl(-M + (p - 1)(p / \sigma)^{1/(p-1)} C^{1/(p-1)}\bigr)
C (k + 1)^{(p)} s^{p/(p-1)} \|Df(y_{k+1})\|_*^{p/(p-1)}$. -/
theorem higherOrderLyapunov_sub_le [FiniteDimensional ℝ E]
    {p : ℕ} {σ C s M : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E}
    {xStar : E} {zStar : StrongDual ℝ E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ : IsPthStronglyConvex p σ φ) (hC : 0 < C) (hs : 0 < s)
    (hseq : IsHigherOrderMirrorSeq p C s f φ x y z)
    (hacc : IsHigherOrderAccelStep p M s f x y)
    (hzStar : zStar = fderiv ℝ φ xStar) (k : ℕ) :
    higherOrderLyapunov p C s f φ xStar zStar y z (k + 1) -
      higherOrderLyapunov p C s f φ xStar zStar y z k ≤
        (-M + ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          C ^ ((1 : ℝ) / ((p : ℝ) - 1))) *
          C * risingFactorial (k + 1) p * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
          ‖fderiv ℝ f (y (k + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
  have ⟨hp, hσ, _, _, _⟩ := hφ
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  have hzStar_grad : banachConjugateGrad φ zStar = xStar :=
    hzStar ▸ banachConjugateGrad_fderiv_eq hφ xStar
  have hfd_conj : HasFDerivAt (banachConjugate φ)
      (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) xStar) zStar :=
    hzStar_grad ▸ hasFDerivAt_banachConjugate_of_isPthStronglyConvex hφ zStar
  have hbreg_diff :
      bregmanDivergence (banachConjugate φ) (z (k + 1)) zStar -
        bregmanDivergence (banachConjugate φ) (z k) zStar =
      banachConjugate φ (z (k + 1)) - banachConjugate φ (z k) - (z (k + 1) - z k) xStar := by
    rw [hfd_conj.bregmanDivergence_eq, hfd_conj.bregmanDivergence_eq]
    simp only [ContinuousLinearMap.applyₗ_apply_apply, sub_apply]
    ring
  have hrf_sub : risingFactorial (k + 1) p - risingFactorial k p =
      (p : ℝ) * risingFactorial (k + 1) (p - 1) := risingFactorial_succ_sub k hp1
  have hlyap_split :
      higherOrderLyapunov p C s f φ xStar zStar y z (k + 1) -
        higherOrderLyapunov p C s f φ xStar zStar y z k =
      C * s * risingFactorial k p * (f (y (k + 1)) - f (y k)) +
        C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1) * (f (y (k + 1)) - f xStar) +
        (banachConjugate φ (z (k + 1)) - banachConjugate φ (z k) - (z (k + 1) - z k) xStar) := by
    rw [higherOrderLyapunov_def, higherOrderLyapunov_def, ← hbreg_diff]
    have hrf_eq : risingFactorial (k + 1) p =
        risingFactorial k p + (p : ℝ) * risingFactorial (k + 1) (p - 1) := by linarith
    rw [hrf_eq]
    ring
  have htan : ∀ a b : E, f a - f b ≤ fderiv ℝ f a (a - b) := by
    intro a b
    have hle := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun u _ ↦ (hf_diff u).hasFDerivAt.hasFDerivWithinAt)).mp hf_conv
      b (Set.mem_univ b) a (Set.mem_univ a)
    have hba : b - a = -(a - b) := by abel
    rw [hba, map_neg] at hle
    linarith
  have hI : C * s * risingFactorial k p * (f (y (k + 1)) - f (y k)) ≤
      C * s * risingFactorial k p * fderiv ℝ f (y (k + 1)) (y (k + 1) - y k) :=
    mul_le_mul_of_nonneg_left (htan (y (k + 1)) (y k))
      (mul_nonneg (mul_nonneg hC.le hs.le) (risingFactorial_nonneg k p))
  have hII : C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1) * (f (y (k + 1)) - f xStar) ≤
      C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1) *
        fderiv ℝ f (y (k + 1)) (y (k + 1) - xStar) :=
    mul_le_mul_of_nonneg_left (htan (y (k + 1)) xStar)
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hs.le) hp_pos.le)
        (risingFactorial_nonneg (k + 1) (p - 1)))
  have hsmooth := banachConjugate_smoothness_of_isPthStronglyConvex hφ (z k) (z (k + 1))
  have hz_step : z (k + 1) - z k =
      -(C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • fderiv ℝ f (y (k + 1)) := by
    rw [(hseq.2 k).2]; module
  set α : ℝ := C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)
  have hα_nn : 0 ≤ α :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hs.le) hp_pos.le)
      (risingFactorial_nonneg (k + 1) (p - 1))
  have hz_lin : (z (k + 1) - z k) (banachConjugateGrad φ (z k)) - (z (k + 1) - z k) xStar =
      -(α * fderiv ℝ f (y (k + 1)) (banachConjugateGrad φ (z k) - xStar)) := by
    rw [hz_step]
    simp only [smul_apply, smul_eq_mul, map_sub]
    ring
  have hz_norm : ‖z (k + 1) - z k‖ = α * ‖fderiv ℝ f (y (k + 1))‖ := by
    rw [hz_step, norm_smul, norm_neg, Real.norm_of_nonneg hα_nn]
  have hIII :
      banachConjugate φ (z (k + 1)) - banachConjugate φ (z k) - (z (k + 1) - z k) xStar ≤
        -(α * fderiv ℝ f (y (k + 1)) (banachConjugateGrad φ (z k) - xStar)) +
          (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
            (α * ‖fderiv ℝ f (y (k + 1))‖) ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← hz_lin, ← hz_norm]
    linarith
  set g : StrongDual ℝ E := fderiv ℝ f (y (k + 1))
  have hrf_succ : risingFactorial (k + 1) (p - 1) * ((k : ℝ) + (p : ℝ)) =
      risingFactorial (k + 1) p := by
    have h1 := risingFactorial_succ_right (k + 1) (p - 1)
    rw [Nat.sub_add_cancel hp1] at h1
    have hcast : ((k + 1 + (p - 1) : ℕ) : ℝ) = (k : ℝ) + (p : ℝ) := by
      have : k + 1 + (p - 1) = k + p := by omega
      rw [this]; push_cast; ring
    rw [hcast] at h1
    exact h1.symm
  have hcomb_vec :
      risingFactorial k p • (y (k + 1) - y k) +
        ((p : ℝ) * risingFactorial (k + 1) (p - 1)) • (y (k + 1) - xStar) -
        ((p : ℝ) * risingFactorial (k + 1) (p - 1)) • (banachConjugateGrad φ (z k) - xStar) =
      -(risingFactorial (k + 1) p • (x (k + 1) - y (k + 1))) := by
    have hrf_k : risingFactorial k p =
        risingFactorial (k + 1) p - (p : ℝ) * risingFactorial (k + 1) (p - 1) := by linarith
    have hx_sub := hseq.smul_x_succ_sub hp1 k
    have hgrad_p : (p : ℝ) • banachConjugateGrad φ (z k) =
        ((k : ℝ) + (p : ℝ)) • x (k + 1) - (k : ℝ) • y k := hx_sub.symm
    have hterm_p : ((p : ℝ) * risingFactorial (k + 1) (p - 1)) •
          ((y (k + 1) - xStar) - (y (k + 1) - y k) - (banachConjugateGrad φ (z k) - xStar)) =
        risingFactorial (k + 1) p • (y k - x (k + 1)) := by
      have hvec1 : (y (k + 1) - xStar) - (y (k + 1) - y k) - (banachConjugateGrad φ (z k) - xStar) =
          y k - banachConjugateGrad φ (z k) := by abel
      rw [hvec1, mul_comm (p : ℝ), mul_smul, smul_sub, hgrad_p]
      have hvec2 : (p : ℝ) • y k - (((k : ℝ) + (p : ℝ)) • x (k + 1) - (k : ℝ) • y k) =
          ((k : ℝ) + (p : ℝ)) • (y k - x (k + 1)) := by module
      rw [hvec2, ← mul_smul, hrf_succ]
    rw [hrf_k]
    calc (risingFactorial (k + 1) p - (p : ℝ) * risingFactorial (k + 1) (p - 1)) •
            (y (k + 1) - y k) +
          ((p : ℝ) * risingFactorial (k + 1) (p - 1)) • (y (k + 1) - xStar) -
          ((p : ℝ) * risingFactorial (k + 1) (p - 1)) • (banachConjugateGrad φ (z k) - xStar)
        = risingFactorial (k + 1) p • (y (k + 1) - y k) +
            ((p : ℝ) * risingFactorial (k + 1) (p - 1)) •
              ((y (k + 1) - xStar) - (y (k + 1) - y k) -
                (banachConjugateGrad φ (z k) - xStar)) := by
          module
      _ = risingFactorial (k + 1) p • (y (k + 1) - y k) +
            risingFactorial (k + 1) p • (y k - x (k + 1)) := by rw [hterm_p]
      _ = -(risingFactorial (k + 1) p • (x (k + 1) - y (k + 1))) := by module
  have hlin_sum :
      C * s * risingFactorial k p * g (y (k + 1) - y k) +
        C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1) * g (y (k + 1) - xStar) -
        α * g (banachConjugateGrad φ (z k) - xStar) =
      -(C * s * risingFactorial (k + 1) p * g (x (k + 1) - y (k + 1))) := by
    have hmap := congrArg (fun v : E ↦ (C * s) * g v) hcomb_vec
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul] at hmap ⊢
    dsimp only [α]
    linarith
  have hacc_k :
      -(C * s * risingFactorial (k + 1) p * g (x (k + 1) - y (k + 1))) ≤
        -M * C * risingFactorial (k + 1) p * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
          ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hpre_nn : 0 ≤ C * s * risingFactorial (k + 1) p :=
      mul_nonneg (mul_nonneg hC.le hs.le) (risingFactorial_nonneg (k + 1) p)
    have hmul := mul_le_mul_of_nonneg_left (hacc (k + 1)) hpre_nn
    have hs_pow : s * s ^ ((1 : ℝ) / ((p : ℝ) - 1)) = s ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
      have hexp : 1 + (1 : ℝ) / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
        field_simp [hp1_pos.ne']; ring
      rw [← hexp, Real.rpow_add hs, Real.rpow_one]
    have heq : C * s * risingFactorial (k + 1) p *
          (M * s ^ ((1 : ℝ) / ((p : ℝ) - 1)) * ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1))) =
        M * C * risingFactorial (k + 1) p * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
          ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
      calc C * s * risingFactorial (k + 1) p *
              (M * s ^ ((1 : ℝ) / ((p : ℝ) - 1)) * ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1)))
          = M * C * risingFactorial (k + 1) p * (s * s ^ ((1 : ℝ) / ((p : ℝ) - 1))) *
              ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by ring
        _ = M * C * risingFactorial (k + 1) p * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
              ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by rw [hs_pow]
    linarith
  have hIII_simpl := higherOrder_step_coeff_simpl hp hσ hC hs
    (risingFactorial (k + 1) (p - 1)) ‖g‖
    (risingFactorial_nonneg (k + 1) (p - 1)) (norm_nonneg g)
  have hrf_rpow : (risingFactorial (k + 1) (p - 1)) ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤
      risingFactorial (k + 1) p :=
    rpow_risingFactorial_le hp (by omega : 1 ≤ k + 1)
  have hIII_bound :
      (((p : ℝ) - 1) / (p : ℝ)) * (1 / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          (α * ‖g‖) ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤
        ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          C ^ ((1 : ℝ) / ((p : ℝ) - 1)) * C * risingFactorial (k + 1) p *
          s ^ ((p : ℝ) / ((p : ℝ) - 1)) * ‖g‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) := by
    dsimp only [α]
    rw [hIII_simpl]
    have hcoeff_nn : 0 ≤ ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        C ^ ((1 : ℝ) / ((p : ℝ) - 1)) * C := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrf_rpow hcoeff_nn)
        (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  dsimp only [g] at hlin_sum hacc_k hIII_bound
  linarith

private lemma higherOrder_coeff_nonpos {p : ℕ} {σ C M : ℝ} (hp : 2 ≤ p) (hσ : 0 < σ)
    (hC : 0 < C) (hM : 0 < M)
    (hC_upper : C ≤ σ * M ^ (p - 1) / (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ))) :
    -M + ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
      C ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤ 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  set q : ℕ := p - 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_cast : (q : ℝ) = (p : ℝ) - 1 := by
    dsimp only [q]; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  set lhs : ℝ := ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
    C ^ ((1 : ℝ) / ((p : ℝ) - 1))
  have hlhs_nn : 0 ≤ lhs := by positivity
  have hlhs_pow : lhs ^ (q : ℝ) = ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) / σ) * C := by
    dsimp only [lhs]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hC.le _),
      Real.mul_rpow hp1_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hC.le,
      ← hq_cast, one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one,
      Real.rpow_natCast, hq_cast]
  have hden_pos : 0 < ((p : ℝ) - 1) ^ (p - 1) * (p : ℝ) := by positivity
  have hC_mul : ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) / σ) * C ≤ M ^ (p - 1) := by
    have h1 := (le_div_iff₀ hden_pos).mp hC_upper
    have h2 : (C * (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ))) / σ ≤ M ^ (p - 1) := by
      rw [div_le_iff₀ hσ]
      linarith [show M ^ (p - 1) * σ = σ * M ^ (p - 1) by ring]
    calc ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) / σ) * C
        = (C * (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ))) / σ := by ring
      _ ≤ M ^ (p - 1) := h2
  have hpow_le : lhs ^ (q : ℝ) ≤ M ^ (q : ℝ) := by
    rw [hlhs_pow, Real.rpow_natCast]
    exact hC_mul
  have hlhs_le_M : lhs ≤ M := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow hM.le hlt hq_pos)
  linarith

private lemma higherOrder_coeff_neg {p : ℕ} {σ C M : ℝ} (hp : 2 ≤ p) (hσ : 0 < σ)
    (hC : 0 < C) (hM : 0 < M)
    (hC_lt : C < σ * M ^ (p - 1) / (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ))) :
    -M + ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
      C ^ ((1 : ℝ) / ((p : ℝ) - 1)) < 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  set q : ℕ := p - 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_cast : (q : ℝ) = (p : ℝ) - 1 := by
    dsimp only [q]; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  set lhs : ℝ := ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
    C ^ ((1 : ℝ) / ((p : ℝ) - 1))
  have hlhs_nn : 0 ≤ lhs := by positivity
  have hlhs_pow : lhs ^ (q : ℝ) = ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) / σ) * C := by
    dsimp only [lhs]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hC.le _),
      Real.mul_rpow hp1_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hC.le,
      ← hq_cast, one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one,
      Real.rpow_natCast, hq_cast]
  have hden_pos : 0 < ((p : ℝ) - 1) ^ (p - 1) * (p : ℝ) := by positivity
  have hC_mul : ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) / σ) * C < M ^ (p - 1) := by
    have h1 := (lt_div_iff₀ hden_pos).mp hC_lt
    have h2 : (C * (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ))) / σ < M ^ (p - 1) := by
      rw [div_lt_iff₀ hσ]
      linarith [show M ^ (p - 1) * σ = σ * M ^ (p - 1) by ring]
    calc ((p : ℝ) - 1) ^ (p - 1) * ((p : ℝ) / σ) * C
        = (C * (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ))) / σ := by ring
      _ < M ^ (p - 1) := h2
  have hpow_lt : lhs ^ (q : ℝ) < M ^ (q : ℝ) := by
    rw [hlhs_pow, Real.rpow_natCast]
    exact hC_mul
  have hlhs_lt_M : lhs < M := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (Real.rpow_le_rpow hM.le hle hq_pos.le) hpow_lt
  linarith

private lemma bregmanDivergence_banachConjugate_nonneg [FiniteDimensional ℝ E]
    {p : ℕ} {σ : ℝ} {φ : E → ℝ} (hφ : IsPthStronglyConvex p σ φ)
    (z₁ z₂ : StrongDual ℝ E) :
    0 ≤ bregmanDivergence (banachConjugate φ) z₁ z₂ := by
  set x₂ : E := banachConjugateGrad φ z₂
  have hx₂ : IsMaxOn (fun u : E ↦ z₂ u - φ u) Set.univ x₂ :=
    banachConjugateGrad_spec_of_exists (exists_isMaxOn_of_isPthStronglyConvex hφ z₂)
  have hconj_z₂ : banachConjugate φ z₂ = z₂ x₂ - φ x₂ := banachConjugate_eq_of_isMaxOn hx₂
  have hfd : HasFDerivAt (banachConjugate φ)
      (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) x₂) z₂ :=
    hasFDerivAt_banachConjugate_of_isPthStronglyConvex hφ z₂
  obtain ⟨x₁, hx₁⟩ := exists_isMaxOn_of_isPthStronglyConvex hφ z₁
  have hbdd : BddAbove (Set.range fun u : E ↦ z₁ u - φ u) :=
    ⟨z₁ x₁ - φ x₁, by rintro _ ⟨u, rfl⟩; exact hx₁ (Set.mem_univ u)⟩
  have hle : z₁ x₂ - φ x₂ ≤ banachConjugate φ z₁ := by
    rw [banachConjugate_def]
    exact le_csSup hbdd ⟨x₂, rfl⟩
  rw [hfd.bregmanDivergence_eq, hconj_z₂]
  simp only [ContinuousLinearMap.applyₗ_apply_apply, sub_apply]
  linarith

/-- Nonnegativity of `higherOrderLyapunov` when $x^*$ globally minimizes $f$ and $\varphi$ is
$p$-th order $\sigma$-strongly convex on a finite-dimensional real normed space $E$. -/
theorem higherOrderLyapunov_nonneg [FiniteDimensional ℝ E]
    {p : ℕ} {σ C s : ℝ} {f φ : E → ℝ} {xStar : E} {zStar : StrongDual ℝ E}
    (hφ : IsPthStronglyConvex p σ φ) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hxStar : IsMinOn f Set.univ xStar) (y : ℕ → E) (z : ℕ → StrongDual ℝ E) (k : ℕ) :
    0 ≤ higherOrderLyapunov p C s f φ xStar zStar y z k := by
  rw [higherOrderLyapunov_def]
  have hf_nn : 0 ≤ f (y k) - f xStar := sub_nonneg.mpr (hxStar (Set.mem_univ (y k)))
  have hterm1 : 0 ≤ C * s * risingFactorial k p * (f (y k) - f xStar) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hs) (risingFactorial_nonneg k p)) hf_nn
  linarith [bregmanDivergence_banachConjugate_nonneg hφ (z k) zStar]

/-- Initial value $\mathcal{E}(0) = D_\varphi(x^*, x_0)$ of `higherOrderLyapunov` along any
`IsHigherOrderMirrorSeq` when $z^* = D\varphi(x^*)$ and $p \ge 2$. -/
theorem higherOrderLyapunov_zero [FiniteDimensional ℝ E]
    {p : ℕ} {σ C s : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E} {xStar : E} {zStar : StrongDual ℝ E}
    (hφ : IsPthStronglyConvex p σ φ) (hseq : IsHigherOrderMirrorSeq p C s f φ x y z)
    (hzStar : zStar = fderiv ℝ φ xStar) :
    higherOrderLyapunov p C s f φ xStar zStar y z 0 = bregmanDivergence φ xStar (x 0) := by
  have hp1 : 1 ≤ p := by have := hφ.1; omega
  have hzStar_grad : banachConjugateGrad φ zStar = xStar :=
    hzStar ▸ banachConjugateGrad_fderiv_eq hφ xStar
  rw [higherOrderLyapunov_def, risingFactorial_zero_left_of_pos hp1,
    bregmanDivergence_banachConjugate_eq hφ hseq.1 hzStar_grad]
  ring

/-- **Theorem 7 (objective-value convergence rate $O(1 / (C s k^{(p)}))$)**: under
$0 < C \le \frac{\sigma M^{p-1}}{(p-1)^{p-1} p}$, for every $k \ge 1$,
$f(y_k) - f(x^*) \le \frac{D_\varphi(x^*, x_0)}{C s k^{(p)}}$. -/
theorem higherOrderMirror_sub_le [FiniteDimensional ℝ E]
    {p : ℕ} {σ C s M : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E}
    {xStar : E} {zStar : StrongDual ℝ E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ : IsPthStronglyConvex p σ φ) (hC : 0 < C) (hs : 0 < s) (hM : 0 < M)
    (hC_upper : C ≤ σ * M ^ (p - 1) / (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ)))
    (hseq : IsHigherOrderMirrorSeq p C s f φ x y z)
    (hacc : IsHigherOrderAccelStep p M s f x y)
    (hzStar : zStar = fderiv ℝ φ xStar) {k : ℕ} (hk : 1 ≤ k) :
    f (y k) - f xStar ≤ bregmanDivergence φ xStar (x 0) / (C * s * risingFactorial k p) := by
  have ⟨hp, hσ, _, _, _⟩ := hφ
  have hcoeff := higherOrder_coeff_nonpos hp hσ hC hM hC_upper
  have hanti : Antitone (higherOrderLyapunov p C s f φ xStar zStar y z) :=
    antitone_nat_of_succ_le fun n ↦ by
      have hstep := higherOrderLyapunov_sub_le hf_conv hf_diff hφ hC hs hseq hacc hzStar n
      have hrhs_nonpos :
          (-M + ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
            C ^ ((1 : ℝ) / ((p : ℝ) - 1))) *
            C * risingFactorial (n + 1) p * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
            ‖fderiv ℝ f (y (n + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hcoeff hC.le)
              (risingFactorial_nonneg (n + 1) p))
            (Real.rpow_nonneg hs.le _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      linarith
  have hEk_le_E0 : higherOrderLyapunov p C s f φ xStar zStar y z k ≤
      bregmanDivergence φ xStar (x 0) :=
    (hanti (Nat.zero_le k)).trans_eq (higherOrderLyapunov_zero hφ hseq hzStar)
  have hbreg_nn := bregmanDivergence_banachConjugate_nonneg hφ (z k) zStar
  have hprod_le : C * s * risingFactorial k p * (f (y k) - f xStar) ≤
      bregmanDivergence φ xStar (x 0) := by
    rw [higherOrderLyapunov_def] at hEk_le_E0
    linarith
  have hden_pos : 0 < C * s * risingFactorial k p :=
    mul_pos (mul_pos hC hs) (risingFactorial_pos hk p)
  exact (le_div_iff₀' hden_pos).mpr hprod_le

/-- **Theorem 7 (shifted minimum dual-gradient norm rate $o(1 / k^{p+1})$)**: under the strict
condition $0 < C < \frac{\sigma M^{p-1}}{(p-1)^{p-1} p}$,
$\min_{0 \le i \le k} \|Df(y_{i+1})\|_*^{p/(p-1)} = o(1 / k^{p+1})$ as $k \to \infty$. -/
theorem higherOrderMirror_min_grad_norm_succ_isLittleO [FiniteDimensional ℝ E]
    {p : ℕ} {σ C s M : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E}
    {xStar : E} {zStar : StrongDual ℝ E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ : IsPthStronglyConvex p σ φ) (hC : 0 < C) (hs : 0 < s) (hM : 0 < M)
    (hC_lt : C < σ * M ^ (p - 1) / (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ)))
    (hxStar : IsMinOn f Set.univ xStar)
    (hseq : IsHigherOrderMirrorSeq p C s f φ x y z)
    (hacc : IsHigherOrderAccelStep p M s f x y)
    (hzStar : zStar = fderiv ℝ φ xStar) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic
      (fun i ↦ ‖fderiv ℝ f (y (i + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)))) =o[Filter.atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ (p + 1)) := by
  have ⟨hp, hσ, _, _, _⟩ := hφ
  set α : ℝ := M - ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
    C ^ ((1 : ℝ) / ((p : ℝ) - 1))
  have hα_pos : 0 < α := by
    have hneg := higherOrder_coeff_neg hp hσ hC hM hC_lt
    dsimp only [α]; linarith
  set c : ℝ := α * C * s ^ ((p : ℝ) / ((p : ℝ) - 1))
  have hc_pos : 0 < c := by positivity
  refine inf'_Iic_isLittleO_inv_pow hc_pos
    (higherOrderLyapunov_nonneg (zStar := zStar) hφ hC.le hs.le hxStar y z)
    (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) ⟨0, fun i _ ↦ ?_⟩
  have hstep := higherOrderLyapunov_sub_le hf_conv hf_diff hφ hC hs hseq hacc hzStar i
  have hip_le : (i : ℝ) ^ p ≤ risingFactorial (i + 1) p :=
    (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.le_succ i)) p).trans
      (pow_le_risingFactorial (i + 1) p)
  have hg_nn : 0 ≤ ‖fderiv ℝ f (y (i + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hneg_eq :
      (-M + ((p : ℝ) - 1) * ((p : ℝ) / σ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        C ^ ((1 : ℝ) / ((p : ℝ) - 1))) *
        C * risingFactorial (i + 1) p * s ^ ((p : ℝ) / ((p : ℝ) - 1)) *
        ‖fderiv ℝ f (y (i + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) =
      -(c * risingFactorial (i + 1) p *
        ‖fderiv ℝ f (y (i + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1))) := by
    dsimp only [c, α]; ring
  have hmono : c * (i : ℝ) ^ p * ‖fderiv ℝ f (y (i + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤
      c * risingFactorial (i + 1) p * ‖fderiv ℝ f (y (i + 1))‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hip_le hc_pos.le) hg_nn
  linarith

/-- **Theorem 7 (minimum dual-gradient norm rate $o(1 / k^{p+1})$)**: under the strict condition
$0 < C < \frac{\sigma M^{p-1}}{(p-1)^{p-1} p}$,
$\min_{0 \le i \le k} \|Df(y_i)\|_*^{p/(p-1)} = o(1 / k^{p+1})$ as $k \to \infty$. -/
theorem higherOrderMirror_min_grad_norm_isLittleO [FiniteDimensional ℝ E]
    {p : ℕ} {σ C s M : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E}
    {xStar : E} {zStar : StrongDual ℝ E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ : IsPthStronglyConvex p σ φ) (hC : 0 < C) (hs : 0 < s) (hM : 0 < M)
    (hC_lt : C < σ * M ^ (p - 1) / (((p : ℝ) - 1) ^ (p - 1) * (p : ℝ)))
    (hxStar : IsMinOn f Set.univ xStar)
    (hseq : IsHigherOrderMirrorSeq p C s f φ x y z)
    (hacc : IsHigherOrderAccelStep p M s f x y)
    (hzStar : zStar = fderiv ℝ φ xStar) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic
      (fun i ↦ ‖fderiv ℝ f (y i)‖ ^ ((p : ℝ) / ((p : ℝ) - 1)))) =o[Filter.atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ (p + 1)) :=
  inf'_Iic_of_succ_isLittleO_inv_pow (by omega : 1 ≤ p + 1)
    (higherOrderMirror_min_grad_norm_succ_isLittleO hf_conv hf_diff hφ hC hs hM hC_lt
      hxStar hseq hacc hzStar)
    (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _)

end HigherOrderTheorem

end Papers.arxiv_2308_03242
