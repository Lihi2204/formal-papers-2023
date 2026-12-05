module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.TubularCellBVP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Repaired Sturm–Liouville & Fourier–Floquet Series for Tubular Media (`arxiv-2308.07563`, §3.2)

This module formalizes the sharp repaired versions of Theorem 3.5 and
the countable orthonormal Sturm–Liouville expansion from Section 3.2
(`two_d_tube_error.tex`, lines 83--192):

1. `separable_mode_bvp_floquet` (Repaired Theorem 3.5a): for any separable $1$-periodic $C^1$
   coercive conductivity $a(x_1, x_2) = a_1(x_1) a_2(x_2)$ and any $1$-periodic $C^2$ weighted
   Sturm–Liouville eigenfunction $-(a_2 \varphi')' = \mu \, a_2 \varphi$ ($\mu \ge 0$), the
   weighted modal projection
   $\alpha(x_1) = \int_{-1/2}^{1/2} u(x_1, x_2) \varphi(x_2) a_2(x_2)\,dx_2$
   of any solution $u$ of `\eqref{eq:u_j_eqn_full}` solves `\eqref{eq:psi_bvp}`, admits a real
   period-`1` Floquet representation $(P, K)$ independent of $\delta$ and the boundary traces
   $g, h$ (Remark `two_d_tube_error.tex:186-192`), and $\psi = \alpha \varphi$ genuinely satisfies
   $-\nabla \cdot (a \nabla \psi) = 0$ on $I_\delta$.
2. `slFourierBasis`, `slFourierFreqSq`, `uniform_abs_slFourier_series_of_contDiff_two`, and
   `layered_tubular_floquet_series` (Repaired Theorem 3.5b): for $x_2$-layered $1$-periodic $C^1$
   coercive media $a(x_1, x_2) = a_1(x_1)$, every $C^2$ solution $u_\delta$ of
   `\eqref{eq:u_j_eqn_full}` expands into an absolutely and uniformly convergent countable
   orthonormal Sturm–Liouville series $u_\delta(x_1, x_2) = \sum_{i=0}^\infty \psi_i(x_1, x_2)$
   whose modes satisfy $-\nabla \cdot (a \nabla \psi_i) = 0$ and admit global period-`1` Floquet
   representations $(P_i, K_i)$.

## Formalization Notes

In `two_d_tube_error.tex` lines 130--138 (`\eqref{eq:psi_bvp}`), substituting $\psi_i(x_1, x_2) =
\alpha_i(x_1) \varphi_i(x_2)$ into $-\nabla \cdot (a \nabla u) = 0$ does not decouple into an ODE
for general non-separable $a(x_1, x_2)$, nor does the solution $\psi_i$ of `\eqref{eq:psi_bvp}`
satisfy $-\nabla \cdot (a \nabla \psi_i) = 0$ in general; see
`counterexample_unseparated_mode_bvp_not_harmonic` in `TwoDimCounterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

open Set Function Filter MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2308_07563

/-! ### Repaired Theorem 3.5a: Separable Sturm–Liouville Mode Decoupling & Floquet Theory -/

/-- **Repaired Theorem 3.5a (Separable Sturm–Liouville Mode Decoupling & Floquet Representation)**
(`two_d_tube_error.tex`, lines 83--192):
for any separable $1$-periodic $C^1$ coercive conductivity $a(x_1, x_2) = a_1(x_1) a_2(x_2)$,
any $1$-periodic $C^2$ weighted Sturm–Liouville eigenfunction $\varphi$ satisfying
$-(a_2 \varphi')' = \mu \, a_2 \varphi$ with $\mu \ge 0$, and any $C^2$ solution $u$ of
`\eqref{eq:u_j_eqn_full}` on $I_\delta$:
1. the weighted modal projection
   $\alpha(x_1) := \int_{-1/2}^{1/2} u(x_1, x_2) \varphi(x_2) a_2(x_2)\,dx_2$
   solves `IsModeBVPSolution a₁ (fun x₁ ↦ μ * a₁ x₁) δ (α(-δ/2)) (α(δ/2)) α`;
2. there exist a continuous period-`1` Floquet representation `(P, K)` depending **only** on
   `(a₁, μ)` (independent of $\delta$ and boundary data $g, h$) and a unique $c \in \mathbb{R}^2$
   representing $(a_1 \alpha', \alpha)$ on $[-\delta/2, \delta/2]$;
3. the mode $\psi(x_1, x_2) := \alpha(x_1) \varphi(x_2)$ genuinely satisfies the 2D elliptic PDE
   $-\nabla \cdot (a \nabla \psi) = 0$ on $[-\delta/2, \delta/2] \times \mathbb{R}$. -/
theorem separable_mode_bvp_floquet {a₁ a₂ : ℝ → ℝ} {lam₁ Lam₁ lam₂ Lam₂ μ : ℝ}
    (ha₁ : IsOneDimConductivity a₁ lam₁ Lam₁) (ha₁_cd : ContDiff ℝ 1 a₁)
    (ha₂ : IsOneDimConductivity a₂ lam₂ Lam₂) (ha₂_cd : ContDiff ℝ 1 a₂)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 2 φ) (hφ_per : Periodic φ 1) (hμ : 0 ≤ μ)
    (hφ_eig : ∀ x₂, -deriv (fun s ↦ a₂ s * deriv φ s) x₂ = μ * a₂ x₂ * φ x₂) :
    let a : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ a₁ x₁ * a₂ x₂
    let lam_x : ℝ → ℝ := fun x₁ ↦ μ * a₁ x₁
    let P := floquetPerSturmLiouville a₁ lam_x
    let K := floquetGenSturmLiouville a₁ lam_x
    Continuous P ∧
      IsFloquetRepresentation (sturmLiouvilleMatrix a₁ lam_x) 1 P K ∧
      ∀ {δ : ℝ} {g h : ℝ → ℝ} {u : ℝ → ℝ → ℝ},
        IsTubularDiffSolution a δ g h u →
        let α : ℝ → ℝ := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * φ x₂ * a₂ x₂
        let ψ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ α x₁ * φ x₂
        IsModeBVPSolution a₁ lam_x δ (α (-δ / 2)) (α (δ / 2)) α ∧
          (∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂, -divFlux2D a ψ x₁ x₂ = 0) ∧
          ∃! c : Fin 2 → ℝ,
            IsModeBVPSolution a₁ lam_x δ (α (-δ / 2)) (α (δ / 2))
              (fun x₁ ↦ floquetTrajectory P K c x₁ 1) ∧
            (∀ x₁ : ℝ, a₁ x₁ * deriv (fun s ↦ floquetTrajectory P K c s 1) x₁ =
              floquetTrajectory P K c x₁ 0) ∧
            EqOn α (fun x₁ ↦ floquetTrajectory P K c x₁ 1) (Icc (-δ / 2) (δ / 2)) ∧
            EqOn (fun x₁ ↦ a₁ x₁ * deriv α x₁)
              (fun x₁ ↦ floquetTrajectory P K c x₁ 0) (Icc (-δ / 2) (δ / 2)) := by
  intro a lam_x P K
  have hlam_cont : Continuous lam_x := continuous_const.mul ha₁_cd.continuous
  have hlam_per : Periodic lam_x 1 := fun x₁ ↦ by simp [lam_x, ha₁.periodic x₁]
  have hlam_nonneg : ∀ x₁, 0 ≤ lam_x x₁ := fun x₁ ↦ mul_nonneg hμ (ha₁.pos x₁).le
  obtain ⟨hP_cont, hfloq, hmode_ex⟩ :=
    exists_unique_modeBVP_floquet ha₁ hlam_cont hlam_per hlam_nonneg
  refine ⟨hP_cont, hfloq, fun {δ g h u} hu ↦ ?_⟩
  rcases (isTubularDiffSolution_def _ _ _ _ _).mp hu with ⟨hδ, hu_cd, hu_per2, _, _, hu_pde⟩
  intro α ψ
  have ha_cd : ContDiff ℝ 1 (Function.uncurry a) :=
    (ha₁_cd.comp contDiff_fst).mul (ha₂_cd.comp contDiff_snd)
  have hφa₂_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ φ p.2 * a₂ p.2) :=
    ((hφ_cd.of_le one_le_two).comp contDiff_snd).mul (ha₂_cd.comp contDiff_snd)
  let Φ₀ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ u x₁ x₂ * (φ x₂ * a₂ x₂)
  have hΦ₀_cd : ContDiff ℝ 1 (Function.uncurry Φ₀) := (hu_cd.of_le one_le_two).mul hφa₂_cd
  have hα_eq : α = fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), Φ₀ x₁ x₂ := by
    ext x₁; refine intervalIntegral.integral_congr (fun x₂ _ ↦ by dsimp [Φ₀]; ring)
  have hα_deriv : ∀ x₁, HasDerivAt α
      (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), partialX1 u x₁ x₂ * φ x₂ * a₂ x₂) x₁ := by
    intro x₁
    have hd := hasDerivAt_tubular_x2_integral hΦ₀_cd x₁
    rw [← hα_eq] at hd
    refine hd.congr_deriv (intervalIntegral.integral_congr fun x₂ _ ↦ ?_)
    have hp := (hasDerivAt_partialX1 hΦ₀_cd one_ne_zero x₁ x₂).unique
      ((hasDerivAt_partialX1 hu_cd (by norm_num) x₁ x₂).mul_const (φ x₂ * a₂ x₂))
    rw [hp]; ring
  let Φ₁ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ (a x₁ x₂ * partialX1 u x₁ x₂) * φ x₂
  have hΦ₁_cd : ContDiff ℝ 1 (Function.uncurry Φ₁) :=
    (ha_cd.mul (contDiff_one_uncurry_partialX1 hu_cd)).mul
      ((hφ_cd.of_le one_le_two).comp contDiff_snd)
  have hflux_α_eq : (fun x₁ ↦ a₁ x₁ * deriv α x₁) =
      fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), Φ₁ x₁ x₂ := by
    ext x₁
    rw [(hα_deriv x₁).deriv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x₂ _ ↦ ?_)
    dsimp only [Φ₁, a]; ring
  have hflux_α_deriv_raw : ∀ x₁, HasDerivAt (fun s ↦ a₁ s * deriv α s)
      (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2),
        partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 u s₁ s₂) x₁ x₂ * φ x₂) x₁ := by
    intro x₁
    have hd := hasDerivAt_tubular_x2_integral hΦ₁_cd x₁
    rw [← hflux_α_eq] at hd
    refine hd.congr_deriv (intervalIntegral.integral_congr fun x₂ _ ↦ ?_)
    exact (hasDerivAt_partialX1 hΦ₁_cd one_ne_zero x₁ x₂).unique
      ((hasDerivAt_partialX1 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX1 u s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX1 hu_cd))
        one_ne_zero x₁ x₂).mul_const (φ x₂))
  have hflux_α_on : ∀ x₁ ∈ Icc (-δ / 2) (δ / 2),
      HasDerivAt (fun s ↦ a₁ s * deriv α s) (lam_x x₁ * α x₁) x₁ := by
    intro x₁ hx₁
    refine (hflux_α_deriv_raw x₁).congr_deriv ?_
    have hpde_congr : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 u s₁ s₂) x₁ x₂ * φ x₂ =
          -a₁ x₁ * (deriv (fun s ↦ a₂ s * partialX2 u x₁ s) x₂ * φ x₂) := by
      intro x₂ _
      have hp := hu_pde x₁ hx₁ x₂
      rw [divFlux2D_def] at hp
      have hp2 : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 u s₁ s₂) x₁ x₂ =
          a₁ x₁ * deriv (fun s ↦ a₂ s * partialX2 u x₁ s) x₂ := by
        have hd_a2u : DifferentiableAt ℝ (fun s ↦ a₂ s * partialX2 u x₁ s) x₂ :=
          (ha₂_cd.differentiable one_ne_zero x₂).mul
            ((contDiff_one_uncurry_partialX2 hu_cd).comp
              (contDiff_const.prodMk contDiff_id) |>.differentiable one_ne_zero x₂)
        rw [partialX2_def]
        have hfn : (fun s ↦ a x₁ s * partialX2 u x₁ s) =
            fun s ↦ a₁ x₁ * (a₂ s * partialX2 u x₁ s) := by ext s; dsimp [a]; ring
        rw [hfn, (hd_a2u.hasDerivAt.const_mul (a₁ x₁)).deriv]
      linarith [congrArg (· * φ x₂) hp, congrArg (· * φ x₂) hp2]
    rw [intervalIntegral.integral_congr hpde_congr, intervalIntegral.integral_const_mul]
    let v_u : ℝ → ℝ := fun s ↦ a₂ s * partialX2 u x₁ s
    have hv_u_cd : ContDiff ℝ 1 v_u := ha₂_cd.mul
      ((contDiff_one_uncurry_partialX2 hu_cd).comp (contDiff_const.prodMk contDiff_id))
    have hv_u_per : Periodic v_u 1 := by
      intro s
      have hp_du : partialX2 u x₁ (s + 1) = partialX2 u x₁ s := by
        have hd := (hasDerivAt_partialX2 hu_cd (by norm_num) x₁ (s + 1)).comp_add_const s 1
        have hfn : (fun t ↦ u x₁ (t + 1)) = fun t ↦ u x₁ t := funext (hu_per2 x₁)
        rw [hfn] at hd
        exact hd.unique (hasDerivAt_partialX2 hu_cd (by norm_num) x₁ s)
      dsimp only [v_u]
      rw [ha₂.periodic s, hp_du]
    have hibp1 : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), deriv v_u x₂ * φ x₂) =
        -∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), v_u x₂ * deriv φ x₂ := by
      have hprod_d : ∀ s ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t ↦ v_u t * φ t) (deriv v_u s * φ s + v_u s * deriv φ s) s :=
        fun s _ ↦ ((hv_u_cd.differentiable one_ne_zero s).hasDerivAt).mul
          (((hφ_cd.of_le one_le_two).differentiable one_ne_zero s).hasDerivAt)
      have hint1 : IntervalIntegrable (fun s ↦ deriv v_u s * φ s) volume (-1 / 2) (1 / 2) :=
        ((hv_u_cd.continuous_deriv le_rfl).mul hφ_cd.continuous).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hint2 : IntervalIntegrable (fun s ↦ v_u s * deriv φ s) volume (-1 / 2) (1 / 2) :=
        (hv_u_cd.continuous.mul
          ((hφ_cd.of_le one_le_two).continuous_deriv le_rfl)).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hint1.add hint2)
      have h12 : (1 / 2 : ℝ) = -1 / 2 + 1 := by ring
      have hper_end : v_u (1 / 2) * φ (1 / 2) - v_u (-1 / 2) * φ (-1 / 2) = 0 := by
        rw [h12, hv_u_per (-1 / 2), hφ_per (-1 / 2), sub_self]
      rw [hper_end, intervalIntegral.integral_add hint1 hint2] at hftc
      linarith
    let v_φ : ℝ → ℝ := fun s ↦ a₂ s * deriv φ s
    have hv_φ_cd : ContDiff ℝ 1 v_φ := ha₂_cd.mul
      (by
        have h2 : ContDiff ℝ ((1 : ℕ) + 1) φ := hφ_cd
        exact (contDiff_succ_iff_deriv.mp h2).2.2)
    have hv_φ_per : Periodic v_φ 1 := by
      intro s
      have hd_per : deriv φ (s + 1) = deriv φ s := by
        have hd := (((hφ_cd.of_le one_le_two).differentiable one_ne_zero
          (s + 1)).hasDerivAt).comp_add_const s 1
        have hfn : (fun t ↦ φ (t + 1)) = φ := funext hφ_per
        rw [hfn] at hd
        exact hd.unique (((hφ_cd.of_le one_le_two).differentiable one_ne_zero s).hasDerivAt)
      dsimp only [v_φ]; rw [ha₂.periodic s, hd_per]
    have hibp2 : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), v_u x₂ * deriv φ x₂) =
        ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * (-deriv v_φ x₂) := by
      have hrew : ∀ x₂, v_u x₂ * deriv φ x₂ = partialX2 u x₁ x₂ * v_φ x₂ := by
        intro x₂; dsimp [v_u, v_φ]; ring
      simp_rw [hrew]
      have hprod_d : ∀ s ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t ↦ u x₁ t * v_φ t)
            (partialX2 u x₁ s * v_φ s + u x₁ s * deriv v_φ s) s :=
        fun s _ ↦ (hasDerivAt_partialX2 hu_cd (by norm_num) x₁ s).mul
          ((hv_φ_cd.differentiable one_ne_zero s).hasDerivAt)
      have hint1 : IntervalIntegrable (fun s ↦ partialX2 u x₁ s * v_φ s) volume (-1 / 2) (1 / 2) :=
        (((continuous_uncurry_partialX2 (hu_cd.of_le one_le_two)).comp
          (continuous_const.prodMk continuous_id)).mul hv_φ_cd.continuous).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hint2 : IntervalIntegrable (fun s ↦ u x₁ s * deriv v_φ s) volume (-1 / 2) (1 / 2) :=
        ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hv_φ_cd.continuous_deriv le_rfl)).intervalIntegrable (-1 / 2) (1 / 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hint1.add hint2)
      have h12 : (1 / 2 : ℝ) = -1 / 2 + 1 := by ring
      have hper_end : u x₁ (1 / 2) * v_φ (1 / 2) - u x₁ (-1 / 2) * v_φ (-1 / 2) = 0 := by
        rw [h12, hu_per2 x₁ (-1 / 2), hv_φ_per (-1 / 2), sub_self]
      rw [hper_end, intervalIntegral.integral_add hint1 hint2] at hftc
      have hneg : (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * (-deriv v_φ x₂)) =
          -∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * deriv v_φ x₂ := by
        have hfn : (fun x₂ ↦ u x₁ x₂ * (-deriv v_φ x₂)) =
            fun x₂ ↦ -(u x₁ x₂ * deriv v_φ x₂) := by ext x₂; ring
        rw [hfn, intervalIntegral.integral_neg]
      rw [hneg]
      linarith
    have heig_int :
        (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * (-deriv v_φ x₂)) = μ * α x₁ := by
      have hcongr : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          u x₁ x₂ * (-deriv v_φ x₂) = μ * (u x₁ x₂ * φ x₂ * a₂ x₂) := by
        intro x₂ _
        dsimp only [v_φ]
        rw [hφ_eig x₂]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rw [hibp1, hibp2, heig_int]
    dsimp only [lam_x]; ring
  let S := Icc (-δ / 2) (δ / 2)
  have hab : -δ / 2 < δ / 2 := by linarith
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  have hα_dw_eq : EqOn (fun s ↦ a₁ s * derivWithin α S s) (fun s ↦ a₁ s * deriv α s) S := by
    intro s hs
    have hd : derivWithin α S s = deriv α s :=
      ((hα_deriv s).hasDerivWithinAt.derivWithin (hS_ud s hs)).trans (hα_deriv s).deriv.symm
    dsimp only; rw [hd]
  have hα_bvp : IsModeBVPSolution a₁ lam_x δ (α (-δ / 2)) (α (δ / 2)) α :=
    (isModeBVPSolution_def _ _ _ _ _ _).mpr
      ⟨hδ, fun s _ ↦ (hα_deriv s).differentiableAt.differentiableWithinAt,
        fun s hs ↦ ((hflux_α_on s hs).hasDerivWithinAt).congr hα_dw_eq (hα_dw_eq hs), rfl, rfl⟩
  have hψ_pde : ∀ x₁ ∈ S, ∀ x₂, -divFlux2D a ψ x₁ x₂ = 0 := by
    intro x₁ hx₁ x₂
    rw [divFlux2D_def]
    have hp1_ψ : ∀ s, partialX1 ψ s x₂ = deriv α s * φ x₂ := fun s ↦ by
      rw [partialX1_def]
      exact ((hα_deriv s).differentiableAt.hasDerivAt.mul_const (φ x₂)).deriv
    have hp2_ψ : ∀ t, partialX2 ψ x₁ t = α x₁ * deriv φ t := fun t ↦ by
      rw [partialX2_def]
      exact (((hφ_cd.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt.const_mul
        (α x₁)).deriv
    have hd1 : partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 ψ s₁ s₂) x₁ x₂ =
        (lam_x x₁ * α x₁) * (a₂ x₂ * φ x₂) := by
      rw [partialX1_def]
      have hfn : (fun s ↦ a s x₂ * partialX1 ψ s x₂) =
          fun s ↦ (a₁ s * deriv α s) * (a₂ x₂ * φ x₂) := by
        ext s; rw [hp1_ψ s]; dsimp [a]; ring
      rw [hfn]
      exact ((hflux_α_on x₁ hx₁).mul_const (a₂ x₂ * φ x₂)).deriv
    have hd2 : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 ψ s₁ s₂) x₁ x₂ =
        -(lam_x x₁ * α x₁) * (a₂ x₂ * φ x₂) := by
      rw [partialX2_def]
      have hfn : (fun t ↦ a x₁ t * partialX2 ψ x₁ t) =
          fun t ↦ (a₁ x₁ * α x₁) * (a₂ t * deriv φ t) := by
        ext t; rw [hp2_ψ t]; dsimp [a]; ring
      rw [hfn]
      have hvφ_d : HasDerivAt (fun t ↦ a₂ t * deriv φ t) (-μ * a₂ x₂ * φ x₂) x₂ := by
        have hcd_vφ : ContDiff ℝ 1 (fun t ↦ a₂ t * deriv φ t) :=
          ha₂_cd.mul (by
            have h2 : ContDiff ℝ ((1 : ℕ) + 1) φ := hφ_cd
            exact (contDiff_succ_iff_deriv.mp h2).2.2)
        refine ((hcd_vφ.differentiable one_ne_zero x₂).hasDerivAt).congr_deriv ?_
        linarith [hφ_eig x₂]
      exact (hvφ_d.const_mul (a₁ x₁ * α x₁)).congr_deriv (by dsimp [lam_x]; ring) |>.deriv
    rw [hd1, hd2]; ring
  obtain ⟨c, ⟨hc_bvp, hc_fl, hc_uniq⟩, hc_only⟩ := hmode_ex hδ (α (-δ / 2)) (α (δ / 2))
  obtain ⟨heq_α, heq_fl⟩ := hc_uniq α hα_bvp
  have heq_fl' : EqOn (fun x₁ ↦ a₁ x₁ * deriv α x₁)
      (fun x₁ ↦ floquetTrajectory P K c x₁ 0) S := fun x₁ hx₁ ↦
    (hα_dw_eq hx₁).symm.trans (heq_fl hx₁)
  refine ⟨hα_bvp, hψ_pde, c, ⟨hc_bvp, hc_fl, heq_α, heq_fl'⟩, ?_⟩
  rintro c' ⟨hc'_bvp, hc'_fl, _, _⟩
  refine hc_only c' ⟨hc'_bvp, hc'_fl, fun w hw ↦ ?_⟩
  obtain ⟨hw1, hw2⟩ := modeBVPSolution_unique ha₁.pos hlam_nonneg hw hc'_bvp
  refine ⟨hw1, fun s hs ↦ ?_⟩
  dsimp only
  rw [hw2 hs]
  have hd : derivWithin (fun τ ↦ floquetTrajectory P K c' τ 1) S s =
      deriv (fun τ ↦ floquetTrajectory P K c' τ 1) s := by
    have hdiff_c' : DifferentiableAt ℝ (fun τ ↦ floquetTrajectory P K c' τ 1) s := by
      have hfn : (fun τ ↦ floquetTrajectory P K c' τ 1) =
          fun τ ↦ (TauCeti.dysonSeriesLeft (sturmLiouvilleMatrix a₁ lam_x) τ *ᵥ c') 1 := by
        ext τ
        rw [floquetTrajectory_apply]
        exact congrFun (congrArg (· *ᵥ c')
          (((isFloquetRepresentation_def _ _ _ _).mp hfloq).2.2 τ).symm) 1
      rw [hfn]
      exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_dysonSeriesLeft_mulVec
          (continuous_sturmLiouvilleMatrix ha₁.continuous_inv hlam_cont) c' s)).differentiableAt
    exact (hdiff_c'.hasDerivAt.hasDerivWithinAt.derivWithin (hS_ud s hs)).trans
      hdiff_c'.hasDerivAt.deriv.symm
  rw [hd, hc'_fl s]

/-! ### Orthonormal Fourier–Sturm–Liouville basis and layered Theorem 3.5b -/

/-- Real orthonormal Sturm–Liouville eigenbasis of $-\partial_{x_2}^2$ on $[-1/2, 1/2]$ with
periodic boundary conditions: $\varphi_0 \equiv 1$,
$\varphi_{2m+1}(x_2) = \sqrt{2}\cos(2\pi(m+1)x_2)$,
$\varphi_{2m+2}(x_2) = \sqrt{2}\sin(2\pi(m+1)x_2)$ (`two_d_tube_error.tex`, lines 105--112). -/
noncomputable def slFourierBasis : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 =>
    let k : ℝ := ((n / 2 + 1 : ℕ) : ℝ)
    if n % 2 = 0 then fun x₂ ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * k * x₂)
    else fun x₂ ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * k * x₂)

/-- Associated Sturm–Liouville frequency eigenvalues $\mu_0 = 0$,
$\mu_{2m+1} = \mu_{2m+2} = 4\pi^2 (m + 1)^2 \ge 0$. -/
noncomputable def slFourierFreqSq : ℕ → ℝ
  | 0 => 0
  | n + 1 => 4 * Real.pi ^ 2 * (((n / 2 + 1 : ℕ) : ℝ) ^ 2)

theorem slFourierFreqSq_nonneg (i : ℕ) : 0 ≤ slFourierFreqSq i := by
  cases i <;> simp only [slFourierFreqSq] <;> positivity

theorem slFourierBasis_eigen_properties (i : ℕ) :
    ContDiff ℝ 2 (slFourierBasis i) ∧
      Periodic (slFourierBasis i) 1 ∧
      ∀ x₂, -deriv (deriv (slFourierBasis i)) x₂ = slFourierFreqSq i * slFourierBasis i x₂ := by
  cases i with
  | zero =>
    refine ⟨contDiff_const, fun _ ↦ rfl, fun x₂ ↦ ?_⟩
    simp [slFourierBasis, slFourierFreqSq]
  | succ n =>
    let k : ℝ := ((n / 2 + 1 : ℕ) : ℝ)
    let ω : ℝ := 2 * Real.pi * k
    have hω_sq : ω ^ 2 = slFourierFreqSq (n + 1) := by
      dsimp only [ω, k, slFourierFreqSq]; ring
    by_cases hpar : n % 2 = 0
    · have hfn : slFourierBasis (n + 1) = fun x₂ ↦ Real.sqrt 2 * Real.cos (ω * x₂) := by
        ext x₂; simp [slFourierBasis, hpar, ω, k]
      rw [hfn]
      have hd1 : ∀ x₂, HasDerivAt (fun t ↦ Real.sqrt 2 * Real.cos (ω * t))
          (-(Real.sqrt 2 * ω) * Real.sin (ω * x₂)) x₂ := fun x₂ ↦
        (((Real.hasDerivAt_cos (ω * x₂)).comp x₂
          ((hasDerivAt_id x₂).const_mul ω)).const_mul (Real.sqrt 2)).congr_deriv (by ring)
      have hd2 : ∀ x₂, HasDerivAt (fun t ↦ -(Real.sqrt 2 * ω) * Real.sin (ω * t))
          (-(ω ^ 2) * (Real.sqrt 2 * Real.cos (ω * x₂))) x₂ := fun x₂ ↦
        (((Real.hasDerivAt_sin (ω * x₂)).comp x₂
          ((hasDerivAt_id x₂).const_mul ω)).const_mul (-(Real.sqrt 2 * ω))).congr_deriv (by ring)
      refine ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)),
        fun x₂ ↦ ?_, fun x₂ ↦ ?_⟩
      · dsimp only [ω, k]
        have hper_arg : 2 * Real.pi * ((n / 2 + 1 : ℕ) : ℝ) * (x₂ + 1) =
            2 * Real.pi * ((n / 2 + 1 : ℕ) : ℝ) * x₂ +
              ((n / 2 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
        rw [hper_arg, Real.cos_add_nat_mul_two_pi]
      · have hderiv1 : deriv (fun t ↦ Real.sqrt 2 * Real.cos (ω * t)) =
            fun t ↦ -(Real.sqrt 2 * ω) * Real.sin (ω * t) := funext fun t ↦ (hd1 t).deriv
        rw [hderiv1, (hd2 x₂).deriv, ← hω_sq]
        ring
    · have hfn : slFourierBasis (n + 1) = fun x₂ ↦ Real.sqrt 2 * Real.sin (ω * x₂) := by
        ext x₂; simp [slFourierBasis, hpar, ω, k]
      rw [hfn]
      have hd1 : ∀ x₂, HasDerivAt (fun t ↦ Real.sqrt 2 * Real.sin (ω * t))
          ((Real.sqrt 2 * ω) * Real.cos (ω * x₂)) x₂ := fun x₂ ↦
        (((Real.hasDerivAt_sin (ω * x₂)).comp x₂
          ((hasDerivAt_id x₂).const_mul ω)).const_mul (Real.sqrt 2)).congr_deriv (by ring)
      have hd2 : ∀ x₂, HasDerivAt (fun t ↦ (Real.sqrt 2 * ω) * Real.cos (ω * t))
          (-(ω ^ 2) * (Real.sqrt 2 * Real.sin (ω * x₂))) x₂ := fun x₂ ↦
        (((Real.hasDerivAt_cos (ω * x₂)).comp x₂
          ((hasDerivAt_id x₂).const_mul ω)).const_mul (Real.sqrt 2 * ω)).congr_deriv (by ring)
      refine ⟨contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
        fun x₂ ↦ ?_, fun x₂ ↦ ?_⟩
      · dsimp only [ω, k]
        have hper_arg : 2 * Real.pi * ((n / 2 + 1 : ℕ) : ℝ) * (x₂ + 1) =
            2 * Real.pi * ((n / 2 + 1 : ℕ) : ℝ) * x₂ +
              ((n / 2 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
        rw [hper_arg, Real.sin_add_nat_mul_two_pi]
      · have hderiv1 : deriv (fun t ↦ Real.sqrt 2 * Real.sin (ω * t)) =
            fun t ↦ (Real.sqrt 2 * ω) * Real.cos (ω * t) := funext fun t ↦ (hd1 t).deriv
        rw [hderiv1, (hd2 x₂).deriv, ← hω_sq]
        ring

private theorem hibp_slFourier_trig {u : ℝ → ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 (Function.uncurry u))
    (hu_per2 : ∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂)
    (x₁ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let u₂₂ : ℝ → ℝ → ℝ := partialX2 (partialX2 u)
    let ω := 2 * Real.pi * (k : ℝ)
    (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (ω * y)) =
      -(1 / ω ^ 2) * (∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.cos (ω * y)) ∧
    (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (ω * y)) =
      -(1 / ω ^ 2) * (∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.sin (ω * y)) := by
  intro u₂₂ ω
  let u₂ : ℝ → ℝ → ℝ := partialX2 u
  have hu₂_cd : ContDiff ℝ 1 (Function.uncurry u₂) := contDiff_one_uncurry_partialX2 hu_cd
  have hu₂₂_cont : Continuous (Function.uncurry u₂₂) := continuous_uncurry_partialX2 hu₂_cd
  have hu₂_per : ∀ x₁ x₂, u₂ x₁ (x₂ + 1) = u₂ x₁ x₂ := by
    intro x₁' x₂
    have hd := (hasDerivAt_partialX2 hu_cd (by norm_num) x₁' (x₂ + 1)).comp_add_const x₂ 1
    have hfn : (fun s ↦ u x₁' (s + 1)) = fun s ↦ u x₁' s := funext (hu_per2 x₁')
    rw [hfn] at hd
    exact hd.unique (hasDerivAt_partialX2 hu_cd (by norm_num) x₁' x₂)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_ne : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk_ne
  have hu_slice_cont : Continuous (fun y ↦ u x₁ y) :=
    hu_cd.continuous.comp (continuous_const.prodMk continuous_id)
  have hu₂_slice_cont : Continuous (fun y ↦ u₂ x₁ y) :=
    hu₂_cd.continuous.comp (continuous_const.prodMk continuous_id)
  have hu₂₂_slice_cont : Continuous (fun y ↦ u₂₂ x₁ y) :=
    hu₂₂_cont.comp (continuous_const.prodMk continuous_id)
  have hsin_per : ∀ y : ℝ, Real.sin (ω * (y + 1)) = Real.sin (ω * y) := by
    intro y; dsimp only [ω]
    have harg : 2 * Real.pi * (k : ℝ) * (y + 1) =
        2 * Real.pi * (k : ℝ) * y + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hcos_per : ∀ y : ℝ, Real.cos (ω * (y + 1)) = Real.cos (ω * y) := by
    intro y; dsimp only [ω]
    have harg : 2 * Real.pi * (k : ℝ) * (y + 1) =
        2 * Real.pi * (k : ℝ) * y + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have h12 : (1 / 2 : ℝ) = -1 / 2 + 1 := by ring
  constructor
  · have hstep1 : (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (ω * y)) =
        -(1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂ x₁ y * Real.sin (ω * y) := by
      have hd : ∀ y ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t ↦ (1 / ω) * u x₁ t * Real.sin (ω * t))
            ((1 / ω) * u₂ x₁ y * Real.sin (ω * y) + u x₁ y * Real.cos (ω * y)) y := by
        intro y _
        have hdu := (hasDerivAt_partialX2 hu_cd (by norm_num) x₁ y).const_mul (1 / ω)
        have hds := (Real.hasDerivAt_sin (ω * y)).comp y ((hasDerivAt_id y).const_mul ω)
        refine (hdu.mul hds).congr_deriv ?_
        dsimp only [Function.comp_def, u₂]
        field_simp [hω_ne]
      have hi1 : IntervalIntegrable (fun t ↦ (1 / ω) * u₂ x₁ t * Real.sin (ω * t))
          volume (-1 / 2) (1 / 2) :=
        ((continuous_const.mul hu₂_slice_cont).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hi2 : IntervalIntegrable (fun t ↦ u x₁ t * Real.cos (ω * t))
          volume (-1 / 2) (1 / 2) :=
        (hu_slice_cont.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
      have hend : (1 / ω) * u x₁ (1 / 2) * Real.sin (ω * (1 / 2)) -
          (1 / ω) * u x₁ (-1 / 2) * Real.sin (ω * (-1 / 2)) = 0 := by
        rw [h12, hu_per2 x₁ (-1 / 2), hsin_per (-1 / 2), sub_self]
      have hpull : (∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 / ω) * u₂ x₁ y * Real.sin (ω * y)) =
          (1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂ x₁ y * Real.sin (ω * y) := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
      rw [hend, intervalIntegral.integral_add hi1 hi2, hpull] at hftc
      linarith
    have hstep2 : (∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂ x₁ y * Real.sin (ω * y)) =
        (1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.cos (ω * y) := by
      have hd : ∀ y ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t ↦ -(1 / ω) * u₂ x₁ t * Real.cos (ω * t))
            (-(1 / ω) * u₂₂ x₁ y * Real.cos (ω * y) + u₂ x₁ y * Real.sin (ω * y)) y := by
        intro y _
        have hdu := (hasDerivAt_partialX2 hu₂_cd one_ne_zero x₁ y).const_mul (-(1 / ω))
        have hdc := (Real.hasDerivAt_cos (ω * y)).comp y ((hasDerivAt_id y).const_mul ω)
        refine (hdu.mul hdc).congr_deriv ?_
        dsimp only [Function.comp_def, u₂₂, u₂]
        field_simp [hω_ne]
      have hi1 : IntervalIntegrable (fun t ↦ -(1 / ω) * u₂₂ x₁ t * Real.cos (ω * t))
          volume (-1 / 2) (1 / 2) :=
        ((continuous_const.mul hu₂₂_slice_cont).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hi2 : IntervalIntegrable (fun t ↦ u₂ x₁ t * Real.sin (ω * t))
          volume (-1 / 2) (1 / 2) :=
        (hu₂_slice_cont.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
      have hend : -(1 / ω) * u₂ x₁ (1 / 2) * Real.cos (ω * (1 / 2)) -
          -(1 / ω) * u₂ x₁ (-1 / 2) * Real.cos (ω * (-1 / 2)) = 0 := by
        rw [h12, hu₂_per x₁ (-1 / 2), hcos_per (-1 / 2), sub_self]
      have hpull : (∫ y in (-1 / 2 : ℝ)..(1 / 2), -(1 / ω) * u₂₂ x₁ y * Real.cos (ω * y)) =
          -(1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.cos (ω * y) := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
      rw [hend, intervalIntegral.integral_add hi1 hi2, hpull] at hftc
      linarith
    rw [hstep1, hstep2]; ring
  · have hstep1 : (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (ω * y)) =
        (1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂ x₁ y * Real.cos (ω * y) := by
      have hd : ∀ y ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t ↦ -(1 / ω) * u x₁ t * Real.cos (ω * t))
            (-(1 / ω) * u₂ x₁ y * Real.cos (ω * y) + u x₁ y * Real.sin (ω * y)) y := by
        intro y _
        have hdu := (hasDerivAt_partialX2 hu_cd (by norm_num) x₁ y).const_mul (-(1 / ω))
        have hdc := (Real.hasDerivAt_cos (ω * y)).comp y ((hasDerivAt_id y).const_mul ω)
        refine (hdu.mul hdc).congr_deriv ?_
        dsimp only [Function.comp_def, u₂]
        field_simp [hω_ne]
      have hi1 : IntervalIntegrable (fun t ↦ -(1 / ω) * u₂ x₁ t * Real.cos (ω * t))
          volume (-1 / 2) (1 / 2) :=
        ((continuous_const.mul hu₂_slice_cont).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hi2 : IntervalIntegrable (fun t ↦ u x₁ t * Real.sin (ω * t))
          volume (-1 / 2) (1 / 2) :=
        (hu_slice_cont.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
      have hend : -(1 / ω) * u x₁ (1 / 2) * Real.cos (ω * (1 / 2)) -
          -(1 / ω) * u x₁ (-1 / 2) * Real.cos (ω * (-1 / 2)) = 0 := by
        rw [h12, hu_per2 x₁ (-1 / 2), hcos_per (-1 / 2), sub_self]
      have hpull : (∫ y in (-1 / 2 : ℝ)..(1 / 2), -(1 / ω) * u₂ x₁ y * Real.cos (ω * y)) =
          -(1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂ x₁ y * Real.cos (ω * y) := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
      rw [hend, intervalIntegral.integral_add hi1 hi2, hpull] at hftc
      linarith
    have hstep2 : (∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂ x₁ y * Real.cos (ω * y)) =
        -(1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.sin (ω * y) := by
      have hd : ∀ y ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t ↦ (1 / ω) * u₂ x₁ t * Real.sin (ω * t))
            ((1 / ω) * u₂₂ x₁ y * Real.sin (ω * y) + u₂ x₁ y * Real.cos (ω * y)) y := by
        intro y _
        have hdu := (hasDerivAt_partialX2 hu₂_cd one_ne_zero x₁ y).const_mul (1 / ω)
        have hds := (Real.hasDerivAt_sin (ω * y)).comp y ((hasDerivAt_id y).const_mul ω)
        refine (hdu.mul hds).congr_deriv ?_
        dsimp only [Function.comp_def, u₂₂, u₂]
        field_simp [hω_ne]
      have hi1 : IntervalIntegrable (fun t ↦ (1 / ω) * u₂₂ x₁ t * Real.sin (ω * t))
          volume (-1 / 2) (1 / 2) :=
        ((continuous_const.mul hu₂₂_slice_cont).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hi2 : IntervalIntegrable (fun t ↦ u₂ x₁ t * Real.cos (ω * t))
          volume (-1 / 2) (1 / 2) :=
        (hu₂_slice_cont.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
      have hend : (1 / ω) * u₂ x₁ (1 / 2) * Real.sin (ω * (1 / 2)) -
          (1 / ω) * u₂ x₁ (-1 / 2) * Real.sin (ω * (-1 / 2)) = 0 := by
        rw [h12, hu₂_per x₁ (-1 / 2), hsin_per (-1 / 2), sub_self]
      have hpull : (∫ y in (-1 / 2 : ℝ)..(1 / 2), (1 / ω) * u₂₂ x₁ y * Real.sin (ω * y)) =
          (1 / ω) * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.sin (ω * y) := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
      rw [hend, intervalIntegral.integral_add hi1 hi2, hpull] at hftc
      linarith
    rw [hstep1, hstep2]; ring

private theorem uniform_bound_slFourier_modes {δ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 (Function.uncurry u))
    (hu_per2 : ∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂) :
    let α : ℕ → ℝ → ℝ :=
      fun i x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * slFourierBasis i x₂
    let ψ : ℕ → ℝ → ℝ → ℝ := fun i x₁ x₂ ↦ α i x₁ * slFourierBasis i x₂
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ i : ℕ, ∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂ : ℝ, |ψ i x₁ x₂| ≤ M i := by
  intro α ψ
  let u₂₂ : ℝ → ℝ → ℝ := partialX2 (partialX2 u)
  have hu₂₂_cont : Continuous (Function.uncurry u₂₂) :=
    continuous_uncurry_partialX2 (contDiff_one_uncurry_partialX2 hu_cd)
  have hK_cpt : IsCompact (tubularDomain δ) := by
    rw [tubularDomain_def]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀_raw, hB₀_raw⟩ := hK_cpt.exists_bound_of_continuousOn hu_cd.continuous.continuousOn
  obtain ⟨B₂_raw, hB₂_raw⟩ := hK_cpt.exists_bound_of_continuousOn hu₂₂_cont.continuousOn
  let B₀ := max B₀_raw 0
  let B₂ := max B₂_raw 0
  let M : ℕ → ℝ
    | 0 => B₀
    | n + 1 => (B₂ / (2 * Real.pi ^ 2)) * (1 / ((n / 2 + 1 : ℕ) : ℝ) ^ 2)
  have hM_sum : Summable M := by
    have hp2 : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have hsucc : Summable (fun n : ℕ ↦ M (n + 1)) := by
      refine Summable.even_add_odd (f := fun n : ℕ ↦ M (n + 1)) ?_ ?_
      · have heq : (fun m : ℕ ↦ M (2 * m + 1)) =
            fun m ↦ (B₂ / (2 * Real.pi ^ 2)) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
          ext m
          have hd : (2 * m) / 2 + 1 = m + 1 := by omega
          dsimp only [M]
          rw [hd]
        rw [heq]; exact hp2.mul_left _
      · have heq : (fun m : ℕ ↦ M ((2 * m + 1) + 1)) =
            fun m ↦ (B₂ / (2 * Real.pi ^ 2)) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
          ext m
          have hd : (2 * m + 1) / 2 + 1 = m + 1 := by omega
          dsimp only [M]
          rw [hd]
        rw [heq]; exact hp2.mul_left _
    exact (summable_nat_add_iff 1).mp hsucc
  refine ⟨M, hM_sum, fun i x₁ hx₁ x₂ ↦ ?_⟩
  cases i with
  | zero =>
    dsimp only [ψ, α, slFourierBasis, M]
    simp only [mul_one]
    have hb : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2), ‖u x₁ y‖ ≤ B₀ := by
      rw [uIoc_of_le (by norm_num)]
      intro y hy
      have hmem : (x₁, y) ∈ tubularDomain δ := by
        rw [tubularDomain_def]; exact ⟨hx₁, Ioc_subset_Icc_self hy⟩
      exact (hB₀_raw (x₁, y) hmem).trans (le_max_left _ _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at hle
    exact hle.trans_eq (by norm_num)
  | succ n =>
    dsimp only [ψ, α, M]
    let k : ℕ := n / 2 + 1
    let ω : ℝ := 2 * Real.pi * (k : ℝ)
    have hω_pos : 0 < 1 / ω ^ 2 := by dsimp only [ω]; positivity
    have hibp := hibp_slFourier_trig hu_cd hu_per2 x₁ (k := k) (by omega)
    have hb_u22_cos :
        |∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.cos (ω * y)| ≤ B₂ := by
      have hb : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2), ‖u₂₂ x₁ y * Real.cos (ω * y)‖ ≤ B₂ := by
        rw [uIoc_of_le (by norm_num)]
        intro y hy
        rw [Real.norm_eq_abs, abs_mul]
        have hmem : (x₁, y) ∈ tubularDomain δ := by
          rw [tubularDomain_def]; exact ⟨hx₁, Ioc_subset_Icc_self hy⟩
        have h1 : |u₂₂ x₁ y| ≤ B₂ := (hB₂_raw (x₁, y) hmem).trans (le_max_left _ _)
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs] at hle
      exact hle.trans_eq (by norm_num)
    have hb_u22_sin :
        |∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.sin (ω * y)| ≤ B₂ := by
      have hb : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2), ‖u₂₂ x₁ y * Real.sin (ω * y)‖ ≤ B₂ := by
        rw [uIoc_of_le (by norm_num)]
        intro y hy
        rw [Real.norm_eq_abs, abs_mul]
        have hmem : (x₁, y) ∈ tubularDomain δ := by
          rw [tubularDomain_def]; exact ⟨hx₁, Ioc_subset_Icc_self hy⟩
        have h1 : |u₂₂ x₁ y| ≤ B₂ := (hB₂_raw (x₁, y) hmem).trans (le_max_left _ _)
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h1
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs] at hle
      exact hle.trans_eq (by norm_num)
    have hsq2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    by_cases hpar : n % 2 = 0
    · have hbas : slFourierBasis (n + 1) = fun t ↦ Real.sqrt 2 * Real.cos (ω * t) := by
        ext t; simp [slFourierBasis, hpar, ω, k]
      rw [hbas]
      have hp_pull :
          (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * (Real.sqrt 2 * Real.cos (ω * y))) =
            Real.sqrt 2 * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (ω * y) := by
        have hfn : (fun y ↦ u x₁ y * (Real.sqrt 2 * Real.cos (ω * y))) =
            fun y ↦ Real.sqrt 2 * (u x₁ y * Real.cos (ω * y)) := by ext y; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      rw [hp_pull, hibp.1, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg hsq2_pos, abs_of_pos hω_pos]
      have h1 : |Real.cos (ω * x₂)| ≤ 1 := Real.abs_cos_le_one _
      calc Real.sqrt 2 *
            ((1 / ω ^ 2) * |∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.cos (ω * y)|) *
            (Real.sqrt 2 * |Real.cos (ω * x₂)|)
          ≤ Real.sqrt 2 * ((1 / ω ^ 2) * B₂) * (Real.sqrt 2 * 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_u22_cos (by positivity)) hsq2_pos)
              (mul_le_mul_of_nonneg_left h1 hsq2_pos) (by positivity) (by positivity)
        _ = (Real.sqrt 2 ^ 2) * B₂ * (1 / ω ^ 2) := by ring
        _ = (B₂ / (2 * Real.pi ^ 2)) * (1 / (k : ℝ) ^ 2) := by
            rw [Real.sq_sqrt (by norm_num)]; dsimp only [ω]; field_simp [Real.pi_ne_zero]
    · have hbas : slFourierBasis (n + 1) = fun t ↦ Real.sqrt 2 * Real.sin (ω * t) := by
        ext t; simp [slFourierBasis, hpar, ω, k]
      rw [hbas]
      have hp_pull :
          (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * (Real.sqrt 2 * Real.sin (ω * y))) =
            Real.sqrt 2 * ∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (ω * y) := by
        have hfn : (fun y ↦ u x₁ y * (Real.sqrt 2 * Real.sin (ω * y))) =
            fun y ↦ Real.sqrt 2 * (u x₁ y * Real.sin (ω * y)) := by ext y; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      rw [hp_pull, hibp.2, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg hsq2_pos, abs_of_pos hω_pos]
      have h1 : |Real.sin (ω * x₂)| ≤ 1 := Real.abs_sin_le_one _
      calc Real.sqrt 2 *
            ((1 / ω ^ 2) * |∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.sin (ω * y)|) *
            (Real.sqrt 2 * |Real.sin (ω * x₂)|)
          ≤ Real.sqrt 2 * ((1 / ω ^ 2) * B₂) * (Real.sqrt 2 * 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_u22_sin (by positivity)) hsq2_pos)
              (mul_le_mul_of_nonneg_left h1 hsq2_pos) (by positivity) (by positivity)
        _ = (Real.sqrt 2 ^ 2) * B₂ * (1 / ω ^ 2) := by ring
        _ = (B₂ / (2 * Real.pi ^ 2)) * (1 / (k : ℝ) ^ 2) := by
            rw [Real.sq_sqrt (by norm_num)]; dsimp only [ω]; field_simp [Real.pi_ne_zero]

private theorem summable_fourierCoeff_of_ibp {u : ℝ → ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 (Function.uncurry u))
    (hu_per2 : ∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂)
    (x₁ : ℝ) (F : C(AddCircle (1 : ℝ), ℂ))
    (hcoeff_re_im : ∀ m : ℤ,
      (fourierCoeff F m).re =
        (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y)) ∧
      (fourierCoeff F m).im =
        -(∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y))) :
    Summable (fourierCoeff F) := by
  let u₂₂ : ℝ → ℝ → ℝ := partialX2 (partialX2 u)
  have hu₂₂_cont : Continuous (Function.uncurry u₂₂) :=
    continuous_uncurry_partialX2 (contDiff_one_uncurry_partialX2 hu_cd)
  have hK_uIcc : IsCompact (uIcc (-1 / 2 : ℝ) (1 / 2)) := isCompact_uIcc
  obtain ⟨C₂_raw, hC₂_raw⟩ := hK_uIcc.exists_bound_of_continuousOn
    (hu₂₂_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  let C₂ := max C₂_raw 0
  have hdom_Z : Summable (fun n : ℤ ↦
      (if n = 0 then ‖fourierCoeff F 0‖ else 0) +
        (2 * C₂ / (4 * Real.pi ^ 2)) * (1 / (n : ℝ) ^ 2)) :=
    (hasSum_ite_eq (0 : ℤ) (‖fourierCoeff F 0‖ : ℝ)).summable.add
      ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left
        (2 * C₂ / (4 * Real.pi ^ 2)))
  refine Summable.of_norm_bounded hdom_Z (fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, zero_add]
    have hk1 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    have hibp := hibp_slFourier_trig hu_cd hu_per2 x₁ hk1
    let ω := 2 * Real.pi * (n.natAbs : ℝ)
    have hω_pos : 0 < 1 / ω ^ 2 := by dsimp only [ω]; positivity
    have hb_c : |∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.cos (ω * y)| ≤ C₂ := by
      have hb : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2),
          ‖u₂₂ x₁ y * Real.cos (ω * y)‖ ≤ C₂ := fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          ((hC₂_raw y (uIoc_subset_uIcc hy)).trans (le_max_left _ _))
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (by norm_num)
    have hb_s : |∫ y in (-1 / 2 : ℝ)..(1 / 2), u₂₂ x₁ y * Real.sin (ω * y)| ≤ C₂ := by
      have hb : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2),
          ‖u₂₂ x₁ y * Real.sin (ω * y)‖ ≤ C₂ := fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          ((hC₂_raw y (uIoc_subset_uIcc hy)).trans (le_max_left _ _))
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (by norm_num)
    have hre_le : |(fourierCoeff F n).re| ≤ (1 / ω ^ 2) * C₂ := by
      rw [(hcoeff_re_im n).1]
      have hcos_eq :
          (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (2 * Real.pi * (n : ℝ) * y)) =
            ∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (ω * y) := by
        refine intervalIntegral.integral_congr (fun y _ ↦ ?_)
        congr 1
        rcases Int.natAbs_eq n with hpos | hneg
        · rw [hpos, Int.cast_natCast]
        · rw [hneg, Int.cast_neg, Int.cast_natCast]
          have ha : 2 * Real.pi * -(n.natAbs : ℝ) * y = -(ω * y) := by
            dsimp only [ω]; ring
          rw [ha, Real.cos_neg]
      rw [hcos_eq, hibp.1, abs_mul, abs_neg, abs_of_pos hω_pos]
      exact mul_le_mul_of_nonneg_left hb_c (by positivity)
    have him_le : |(fourierCoeff F n).im| ≤ (1 / ω ^ 2) * C₂ := by
      rw [(hcoeff_re_im n).2, abs_neg]
      have hsin_abs :
          |∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (2 * Real.pi * (n : ℝ) * y)| =
            |∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (ω * y)| := by
        rcases Int.natAbs_eq n with hpos | hneg
        · rw [hpos, Int.cast_natCast]
        · rw [hneg, Int.cast_neg, Int.cast_natCast]
          have hfn : (fun y ↦ u x₁ y * Real.sin (2 * Real.pi * -(n.natAbs : ℝ) * y)) =
              fun y ↦ -(u x₁ y * Real.sin (ω * y)) := by
            ext y
            have ha : 2 * Real.pi * -(n.natAbs : ℝ) * y = -(ω * y) := by
              dsimp only [ω]; ring
            rw [ha, Real.sin_neg, mul_neg]
          rw [intervalIntegral.integral_congr (fun y _ ↦ congrFun hfn y),
            intervalIntegral.integral_neg, abs_neg]
      rw [hsin_abs, hibp.2, abs_mul, abs_neg, abs_of_pos hω_pos]
      exact mul_le_mul_of_nonneg_left hb_s (by positivity)
    have hk_sq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      rcases Int.natAbs_eq n with h | h
      · conv_rhs => rw [h]
        rw [Int.cast_natCast]
      · conv_rhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, neg_sq]
    calc ‖fourierCoeff F n‖
        ≤ |(fourierCoeff F n).re| + |(fourierCoeff F n).im| :=
            Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (1 / ω ^ 2) * C₂ + (1 / ω ^ 2) * C₂ := add_le_add hre_le him_le
      _ = (2 * C₂ / (4 * Real.pi ^ 2)) * (1 / (n.natAbs : ℝ) ^ 2) := by
          dsimp only [ω]; field_simp [Real.pi_ne_zero]; ring
      _ = (2 * C₂ / (4 * Real.pi ^ 2)) * (1 / (n : ℝ) ^ 2) := by rw [hk_sq]

private theorem sqrt2_pair_mul (a b c d : ℝ) :
    (Real.sqrt 2 * a) * (Real.sqrt 2 * b) + (Real.sqrt 2 * c) * (Real.sqrt 2 * d) =
      2 * (a * b + c * d) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (a * b + c * d) * hsq2

private theorem hasSum_int_trig_fourier_slice {u : ℝ → ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 (Function.uncurry u))
    (hu_per2 : ∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂) (x₁ x₂ : ℝ) :
    HasSum (fun m : ℤ ↦
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y)) *
        Real.cos (2 * Real.pi * (m : ℝ) * x₂) +
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) *
        Real.sin (2 * Real.pi * (m : ℝ) * x₂)) (u x₁ x₂) := by
  let gC : ℝ → ℂ := fun y ↦ (u x₁ y : ℂ)
  have hgC_cont : Continuous gC :=
    Complex.continuous_ofReal.comp (hu_cd.continuous.comp (continuous_const.prodMk continuous_id))
  have hgC_per : Periodic gC 1 := fun y ↦ by dsimp only [gC]; rw [hu_per2 x₁ y]
  have hgC_end : gC (-1 / 2) = gC (-1 / 2 + 1) := (hgC_per (-1 / 2)).symm
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (1 : ℝ) (-1 / 2) gC,
      AddCircle.liftIoc_continuous hgC_end hgC_cont.continuousOn⟩
  have hF_eval : ∀ y : ℝ, F (y : AddCircle (1 : ℝ)) = gC y := by
    intro y
    let z := AddCircle.equivIoc (1 : ℝ) (-1 / 2) (y : AddCircle (1 : ℝ))
    have hz_coe : ((z : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) :=
      AddCircle.coe_equivIoc
    have hdiff : (((y - (z : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hz_coe, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hdiff
    have hy_eq : y = (z : ℝ) + m * 1 := by
      have hm1 : (m : ℝ) * 1 = y - (z : ℝ) := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [← hz_coe]
    change AddCircle.liftIoc (1 : ℝ) (-1 / 2) gC ((z : ℝ) : AddCircle (1 : ℝ)) = gC y
    rw [AddCircle.liftIoc_coe_apply z.2, hy_eq, hgC_per.int_mul m (z : ℝ)]
  have hcoeff_int : ∀ n : ℤ,
      fourierCoeff F n = ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        @fourier (1 : ℝ) (-n) (y : AddCircle (1 : ℝ)) * gC y := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n (-1 / 2)]
    have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rw [h12, one_div_one, one_smul]
    refine intervalIntegral.integral_congr (fun y _ ↦ ?_)
    rw [smul_eq_mul, hF_eval y]
  have hfourier_trig : ∀ (m : ℤ) (y : ℝ),
      (@fourier (1 : ℝ) m (y : AddCircle (1 : ℝ)) : ℂ) =
        (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) +
          Complex.I * (Real.sin (2 * Real.pi * (m : ℝ) * y) : ℂ) := by
    intro m y
    rw [fourier_coe_apply]
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑m * ↑y / ↑(1 : ℝ) =
        ↑(2 * Real.pi * (m : ℝ) * y) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hcoeff_re_im : ∀ m : ℤ,
      (fourierCoeff F m).re =
        (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y)) ∧
      (fourierCoeff F m).im =
        -(∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) := by
    intro m
    have hrew : ∀ y : ℝ, @fourier (1 : ℝ) (-m) (y : AddCircle (1 : ℝ)) * gC y =
        ((u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) +
          Complex.I * ((-(u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ) := by
      intro y
      rw [hfourier_trig (-m) y]
      have hc_neg : Real.cos (2 * Real.pi * ((-m : ℤ) : ℝ) * y) =
          Real.cos (2 * Real.pi * (m : ℝ) * y) := by
        have ha : 2 * Real.pi * ((-m : ℤ) : ℝ) * y = -(2 * Real.pi * (m : ℝ) * y) := by
          push_cast; ring
        rw [ha, Real.cos_neg]
      have hs_neg : Real.sin (2 * Real.pi * ((-m : ℤ) : ℝ) * y) =
          -Real.sin (2 * Real.pi * (m : ℝ) * y) := by
        have ha : 2 * Real.pi * ((-m : ℤ) : ℝ) * y = -(2 * Real.pi * (m : ℝ) * y) := by
          push_cast; ring
        rw [ha, Real.sin_neg]
      rw [hc_neg, hs_neg]; dsimp only [gC]; push_cast; ring
    have hcont_c : Continuous (fun y ↦ u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y)) :=
      (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcont_s : Continuous (fun y ↦ -(u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y))) :=
      ((hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
    have hint_eq : fourierCoeff F m =
        ((∫ y in (-1 / 2 : ℝ)..(1 / 2),
          u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) +
          Complex.I *
            ((∫ y in (-1 / 2 : ℝ)..(1 / 2),
              -(u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ) := by
      have hi_c : IntervalIntegrable
          (fun y ↦ ((u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ))
          volume (-1 / 2) (1 / 2) :=
        (Complex.continuous_ofReal.comp hcont_c).intervalIntegrable _ _
      have hi_s : IntervalIntegrable
          (fun y ↦ Complex.I * ((-(u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ))
          volume (-1 / 2) (1 / 2) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp hcont_s)).intervalIntegrable _ _
      rw [hcoeff_int m, intervalIntegral.integral_congr (fun y _ ↦ hrew y),
        intervalIntegral.integral_add hi_c hi_s,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal]
    rw [hint_eq, intervalIntegral.integral_neg]
    simp
  have hF_summable : Summable (fourierCoeff F) :=
    summable_fourierCoeff_of_ibp hu_cd hu_per2 x₁ F hcoeff_re_im
  have hpt_C := has_pointwise_sum_fourier_series_of_summable hF_summable (x₂ : AddCircle (1 : ℝ))
  rw [hF_eval x₂] at hpt_C
  have hre : HasSum (fun n : ℤ ↦
      (fourierCoeff F n * @fourier (1 : ℝ) n (x₂ : AddCircle (1 : ℝ))).re) (u x₁ x₂) := by
    simpa only [Complex.reCLM_apply, smul_eq_mul, Function.comp_def, gC, Complex.ofReal_re]
      using Complex.reCLM.hasSum hpt_C
  have hmul_re : ∀ (z : ℂ) (c s : ℝ),
      (z * ((c : ℂ) + Complex.I * (s : ℂ))).re = z.re * c - z.im * s := fun z c s ↦ by
    simp [Complex.mul_re]
  refine hre.congr_fun fun m ↦ ?_
  rw [hfourier_trig m x₂, hmul_re, (hcoeff_re_im m).1, (hcoeff_re_im m).2, neg_mul, sub_neg_eq_add]

/-- Uniform and absolute Fourier series convergence on $I_\delta$ for any $C^2$ function $u$ that
is $1$-periodic in $x_2$ (`two_d_tube_error.tex`, lines 115--123). -/
theorem uniform_abs_slFourier_series_of_contDiff_two {δ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 (Function.uncurry u))
    (hu_per2 : ∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂) :
    let α : ℕ → ℝ → ℝ :=
      fun i x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * slFourierBasis i x₂
    let ψ : ℕ → ℝ → ℝ → ℝ := fun i x₁ x₂ ↦ α i x₁ * slFourierBasis i x₂
    (∃ M : ℕ → ℝ, Summable M ∧
      ∀ i : ℕ, ∀ p ∈ tubularDomain δ, |ψ i p.1 p.2| ≤ M i) ∧
    ∀ x₁ : ℝ, ∀ x₂ : ℝ, HasSum (fun i : ℕ ↦ ψ i x₁ x₂) (u x₁ x₂) := by
  intro α ψ
  obtain ⟨M, hM_sum, hM_bd⟩ := uniform_bound_slFourier_modes (δ := δ) hu_cd hu_per2
  refine ⟨⟨M, hM_sum, fun i p hp ↦ hM_bd i p.1 (by rw [tubularDomain_def] at hp; exact hp.1) p.2⟩,
    fun x₁ x₂ ↦ ?_⟩
  let termZ : ℤ → ℝ := fun m ↦
    (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y)) *
      Real.cos (2 * Real.pi * (m : ℝ) * x₂) +
    (∫ y in (-1 / 2 : ℝ)..(1 / 2), u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) *
      Real.sin (2 * Real.pi * (m : ℝ) * x₂)
  have htermZ_hasSum : HasSum termZ (u x₁ x₂) :=
    hasSum_int_trig_fourier_slice hu_cd hu_per2 x₁ x₂
  have htermZ_even : Function.Even termZ := by
    intro m
    dsimp only [termZ]
    have hc_y : (fun y ↦ u x₁ y * Real.cos (2 * Real.pi * ((-m : ℤ) : ℝ) * y)) =
        fun y ↦ u x₁ y * Real.cos (2 * Real.pi * (m : ℝ) * y) := by
      ext y
      have ha : 2 * Real.pi * ((-m : ℤ) : ℝ) * y = -(2 * Real.pi * (m : ℝ) * y) := by
        push_cast; ring
      rw [ha, Real.cos_neg]
    have hs_y : (fun y ↦ u x₁ y * Real.sin (2 * Real.pi * ((-m : ℤ) : ℝ) * y)) =
        fun y ↦ -(u x₁ y * Real.sin (2 * Real.pi * (m : ℝ) * y)) := by
      ext y
      have ha : 2 * Real.pi * ((-m : ℤ) : ℝ) * y = -(2 * Real.pi * (m : ℝ) * y) := by
        push_cast; ring
      rw [ha, Real.sin_neg, mul_neg]
    have ha_x : 2 * Real.pi * ((-m : ℤ) : ℝ) * x₂ = -(2 * Real.pi * (m : ℝ) * x₂) := by
      push_cast; ring
    rw [hc_y, hs_y, intervalIntegral.integral_neg, ha_x, Real.cos_neg, Real.sin_neg,
      neg_mul_neg]
  have hψ_summable : Summable (fun i : ℕ ↦ ψ i x₁ x₂) := by
    obtain ⟨M_loc, hM_loc_sum, hM_loc_bd⟩ :=
      uniform_bound_slFourier_modes (δ := 2 * |x₁| + 1) hu_cd hu_per2
    have hx₁_mem : x₁ ∈ Icc (-(2 * |x₁| + 1) / 2) ((2 * |x₁| + 1) / 2) :=
      ⟨by linarith [neg_abs_le x₁], by linarith [le_abs_self x₁]⟩
    exact Summable.of_norm_bounded hM_loc_sum fun i ↦ by
      rw [Real.norm_eq_abs]
      exact hM_loc_bd i x₁ hx₁_mem x₂
  have htsum_Z : ∑' n : ℤ, termZ n = u x₁ x₂ := htermZ_hasSum.tsum_eq
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat htermZ_even htermZ_hasSum.summable,
    tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ termZ (m : ℤ)), nsmul_eq_mul, Nat.cast_ofNat]
    at htsum_Z
  have hpair : ∀ m : ℕ,
      ψ (2 * m + 1) x₁ x₂ + ψ (2 * m + 2) x₁ x₂ = 2 * termZ ((m + 1 : ℕ) : ℤ) := by
    intro m
    have hev : (2 * m) % 2 = 0 := by omega
    have hd2 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    have hb1 : slFourierBasis (2 * m + 1) =
        fun t ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
      ext t; simp [slFourierBasis, hev]
    have hb2 : slFourierBasis (2 * m + 2) =
        fun t ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
      ext t
      change slFourierBasis ((2 * m + 1) + 1) t = _
      simp [slFourierBasis, hd2]
    dsimp only [ψ, α, termZ]
    rw [hb1, hb2]
    push_cast
    have hc_pull : (∫ y in (-1 / 2 : ℝ)..(1 / 2),
          u x₁ y * (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * y))) =
        Real.sqrt 2 * ∫ y in (-1 / 2 : ℝ)..(1 / 2),
          u x₁ y * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * y) := by
      have hfn : (fun y ↦ u x₁ y * (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * y))) =
          fun y ↦ Real.sqrt 2 * (u x₁ y * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * y)) := by
        ext y; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    have hs_pull : (∫ y in (-1 / 2 : ℝ)..(1 / 2),
          u x₁ y * (Real.sqrt 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * y))) =
        Real.sqrt 2 * ∫ y in (-1 / 2 : ℝ)..(1 / 2),
          u x₁ y * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * y) := by
      have hfn : (fun y ↦ u x₁ y * (Real.sqrt 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * y))) =
          fun y ↦ Real.sqrt 2 * (u x₁ y * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * y)) := by
        ext y; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hc_pull, hs_pull]
    exact sqrt2_pair_mul _ _ _ _
  have hzero_eq : ψ 0 x₁ x₂ = termZ 0 := by
    dsimp only [ψ, α, slFourierBasis, termZ]
    simp
  have hev_sum : Summable (fun m : ℕ ↦ ψ (2 * m + 1) x₁ x₂) :=
    hψ_summable.comp_injective (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega)
  have hod_sum : Summable (fun m : ℕ ↦ ψ (2 * m + 2) x₁ x₂) :=
    hψ_summable.comp_injective (fun _ _ (h : 2 * _ + 2 = 2 * _ + 2) ↦ by omega)
  have hsucc_hasSum : HasSum (fun n : ℕ ↦ ψ (n + 1) x₁ x₂)
      ((∑' m : ℕ, ψ (2 * m + 1) x₁ x₂) + (∑' m : ℕ, ψ (2 * m + 2) x₁ x₂)) :=
    HasSum.even_add_odd (f := fun n : ℕ ↦ ψ (n + 1) x₁ x₂) hev_sum.hasSum hod_sum.hasSum
  have hpair_tsum : (∑' m : ℕ, ψ (2 * m + 1) x₁ x₂) + (∑' m : ℕ, ψ (2 * m + 2) x₁ x₂) =
      2 * ∑' m : ℕ, termZ ((m + 1 : ℕ) : ℤ) := by
    rw [← hev_sum.tsum_add hod_sum]
    simp_rw [hpair]
    exact tsum_mul_left
  have htot := HasSum.zero_add (f := fun i : ℕ ↦ ψ i x₁ x₂) hsucc_hasSum
  rw [hzero_eq, hpair_tsum, htsum_Z] at htot
  exact htot

/-- **Repaired Theorem 3.5b (Complete Fourier–Floquet Local Periodicity for $x_2$-Layered Media)**
(`two_d_tube_error.tex`, lines 83--185):
for any $x_2$-layered $1$-periodic $C^1$ coercive conductivity $a(x_1, x_2) = a_1(x_1)$ and any
$C^2$ solution $u$ of `\eqref{eq:u_j_eqn_full}` on $I_\delta$, the Sturm–Liouville expansion
$u(x_1, x_2) = \sum_{i=0}^\infty \alpha_i(x_1) \varphi_i(x_2)$ converges uniformly and absolutely
on $I_\delta$, each mode $\psi_i = \alpha_i \varphi_i$ satisfies
$-\nabla \cdot (a \nabla \psi_i) = 0$ on $I_\delta$, and each $(a_1 \alpha_i', \alpha_i)$ admits a
global period-`1` Floquet representation $(P_i, K_i)$ independent of $\delta$ and the boundary
traces $g, h$. -/
theorem layered_tubular_floquet_series {a₁ : ℝ → ℝ} {lam Lam : ℝ}
    (ha₁ : IsOneDimConductivity a₁ lam Lam) (ha₁_cd : ContDiff ℝ 1 a₁) :
    let a : ℝ → ℝ → ℝ := fun x₁ _ ↦ a₁ x₁
    let P_mode : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i ↦ floquetPerSturmLiouville a₁ (fun x₁ ↦ slFourierFreqSq i * a₁ x₁)
    let K_mode : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i ↦ floquetGenSturmLiouville a₁ (fun x₁ ↦ slFourierFreqSq i * a₁ x₁)
    (∀ i : ℕ, Continuous (P_mode i) ∧
      IsFloquetRepresentation
        (sturmLiouvilleMatrix a₁ (fun x₁ ↦ slFourierFreqSq i * a₁ x₁)) 1 (P_mode i) (K_mode i)) ∧
    ∀ {δ : ℝ} {g h : ℝ → ℝ} {u : ℝ → ℝ → ℝ},
      IsTubularDiffSolution a δ g h u →
      let α : ℕ → ℝ → ℝ :=
        fun i x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), u x₁ x₂ * slFourierBasis i x₂
      let ψ : ℕ → ℝ → ℝ → ℝ := fun i x₁ x₂ ↦ α i x₁ * slFourierBasis i x₂
      (∃ M : ℕ → ℝ, Summable M ∧ ∀ i : ℕ, ∀ p ∈ tubularDomain δ, |ψ i p.1 p.2| ≤ M i) ∧
        (∀ x₁ x₂ : ℝ, HasSum (fun i : ℕ ↦ ψ i x₁ x₂) (u x₁ x₂)) ∧
        ∀ i : ℕ,
          (∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂, -divFlux2D a (ψ i) x₁ x₂ = 0) ∧
          ∃! c : Fin 2 → ℝ,
            EqOn (α i) (fun x₁ ↦ floquetTrajectory (P_mode i) (K_mode i) c x₁ 1)
              (Icc (-δ / 2) (δ / 2)) ∧
            EqOn (fun x₁ ↦ a₁ x₁ * deriv (α i) x₁)
              (fun x₁ ↦ floquetTrajectory (P_mode i) (K_mode i) c x₁ 0)
              (Icc (-δ / 2) (δ / 2)) ∧
            IsModeBVPSolution a₁ (fun x₁ ↦ slFourierFreqSq i * a₁ x₁) δ
              (α i (-δ / 2)) (α i (δ / 2))
              (fun x₁ ↦ floquetTrajectory (P_mode i) (K_mode i) c x₁ 1) ∧
            (∀ x₁ : ℝ, a₁ x₁ * deriv (fun s ↦ floquetTrajectory (P_mode i) (K_mode i) c s 1) x₁ =
              floquetTrajectory (P_mode i) (K_mode i) c x₁ 0) := by
  intro a P_mode K_mode
  have ha₂ : IsOneDimConductivity (fun _ ↦ (1 : ℝ)) (1 / 2) 2 :=
    (isOneDimConductivity_def _ _ _).mpr
      ⟨by norm_num, by norm_num, continuous_const, fun _ ↦ rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have ha_eq : a = fun x₁ x₂ ↦ a₁ x₁ * (fun _ ↦ (1 : ℝ)) x₂ := by ext x₁ x₂; simp [a]
  have hsep_all : ∀ i : ℕ, _ := fun i ↦ by
    rcases slFourierBasis_eigen_properties i with ⟨hφ_cd, hφ_per, hφ_eig⟩
    exact separable_mode_bvp_floquet ha₁ ha₁_cd ha₂ contDiff_const hφ_cd hφ_per
      (slFourierFreqSq_nonneg i) (fun x₂ ↦ by simpa [one_mul] using hφ_eig x₂)
  refine ⟨fun i ↦ ⟨(hsep_all i).1, (hsep_all i).2.1⟩, fun {δ g h u} hu ↦ ?_⟩
  intro α ψ
  rcases (isTubularDiffSolution_def _ _ _ _ _).mp hu with ⟨_, hu_cd, hu_per2, _, _, _⟩
  rcases uniform_abs_slFourier_series_of_contDiff_two (δ := δ) hu_cd hu_per2 with ⟨hM, hsum⟩
  refine ⟨hM, hsum, fun i ↦ ?_⟩
  have hu' : IsTubularDiffSolution (fun x₁ x₂ ↦ a₁ x₁ * (fun _ ↦ (1 : ℝ)) x₂) δ g h u := by
    rwa [← ha_eq]
  have hmi := (hsep_all i).2.2 hu'
  dsimp only at hmi
  simp only [mul_one] at hmi
  rcases hmi with ⟨_, hψ_pde, c, ⟨hc_bvp, hc_fl, heq1, heq0⟩, hc_uniq⟩
  refine ⟨hψ_pde, c, ⟨heq1, heq0, hc_bvp, hc_fl⟩, ?_⟩
  rintro c' ⟨heq1', heq0', hc'_bvp, hc'_fl⟩
  exact hc_uniq c' ⟨hc'_bvp, hc'_fl, heq1', heq0'⟩

end Papers.arxiv_2308_07563

end
