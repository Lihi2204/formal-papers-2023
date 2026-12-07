module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2312_08516.Defs
public import Papers.arxiv_2312_08516.LinearVolterraFlow

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2312_08516.CaputoVolterra
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Variational Perturbation and Callback-Free Caputo Regularity for Fractional IVPs

Establishes the nonlinear Volterra flow, smooth initial-value dependence, variational perturbation
identity, callback-free Caputo fractional regularity, and terminal nonsingularity persistence for
`arXiv:2312.08516v5` under standard Lean axioms:

- Canonical nonlinear Volterra flow `ivpFlow` and state-dependent variational matrix
  `variationalMatrix`, together with unconditional $C^1$ trajectory uniqueness and global
  Lipschitz existence and uniqueness on `[0, T]`.
- Callback-free weakly singular $C^1(0, T) \cap W^{1, 1}(0, T)$ regularity and Caputo fractional
  differential equation satisfaction for nonlinear Volterra trajectories (under $C^1$ vector
  fields) and matrix variational solutions (under $C^2$ vector fields) via Euler time-dilation.
- Local existence, uniqueness, $C^n$ initial-value smoothness, and Fréchet differentiability
  $\frac{\partial}{\partial \rho_0} y(t, \rho_0) = \Phi(t, \rho_0)$ on an open neighborhood of a
  reference initial value $\rho^*$ via the Banach-space implicit function theorem.
- Persistence of terminal variational nonsingularity $\det(\Phi(T, \rho)) \neq 0$ on a closed ball
  around $\rho^*$.

## Main declarations

- `Papers.«arxiv-2312.08516».ivpFlow`, `Papers.«arxiv-2312.08516».variationalMatrix`.
- `Papers.«arxiv-2312.08516».volterraIVPSolution_unique_of_contDiffOn`,
  `Papers.«arxiv-2312.08516».existsUnique_volterraIVPSolution_of_lipschitz`.
- `Papers.«arxiv-2312.08516».isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn`,
  `Papers.«arxiv-2312.08516».isCaputoVariationalSolution_variationalMatrix`,
  `Papers.«arxiv-2312.08516».isCaputoVariationalSolution_variationalMatrix_of_contDiffOn`.
- `Papers.«arxiv-2312.08516».exists_nhds_volterraFlow_and_hasFDerivAt`.
- `Papers.«arxiv-2312.08516».exists_closedBall_variationalMatrix_det_ne_zero`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`):
  - `\label{ivp}`, `\label{sol0}` (Section 1, lines 220–227):
    `ivpFlow`, `volterraIVPSolution_unique_of_contDiffOn`,
    `existsUnique_volterraIVPSolution_of_lipschitz`,
    `isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn`.
  - `\label{fundmat}`, `\label{dy0}`, `\label{varpro}`, `\label{Phi}` (Section 2, Theorem 1,
    lines 243–264): `variationalMatrix`, `exists_nhds_volterraFlow_and_hasFDerivAt`,
    `isCaputoVariationalSolution_variationalMatrix`,
    `isCaputoVariationalSolution_variationalMatrix_of_contDiffOn`.
  - `\label{wellposed}`, `\label{PhiT0}`, `\label{delta}` (Section 2, Remark 1, lines 266–277):
    `exists_closedBall_variationalMatrix_det_ne_zero`.

-/

public section

namespace Papers.arxiv_2312_08516

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### Nonlinear Volterra Flow and Uniqueness -/

/-- Canonical flow $y(\cdot, \rho_0) : \mathbb{R} \to \mathbb{R}^m$ of the autonomous
Abel–Volterra fractional initial value problem $y(t) = \rho_0 + I_{0^+}^\alpha(f \circ y)(t)$ on
$[0, T]$, selecting a Volterra trajectory when one exists and defaulting to $\rho_0$
otherwise. -/
noncomputable def ivpFlow {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin m) :=
  @dite _ (∃ y, IsVolterraIVPSolution α T f ρ₀ y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ _ ↦ ρ₀)

/-- Definitional unfolding of `ivpFlow`. -/
lemma ivpFlow_def {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    ivpFlow α T f ρ₀ =
      @dite _ (∃ y, IsVolterraIVPSolution α T f ρ₀ y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ _ ↦ ρ₀) := by rfl

/-- Initial value `ivpFlow α T f ρ₀ 0 = ρ₀` when `0 ≤ T`. -/
@[simp, grind =] theorem ivpFlow_zero {m : ℕ} {α T : ℝ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (hT : 0 ≤ T) :
    ivpFlow α T f ρ₀ 0 = ρ₀ := by
  rw [ivpFlow_def]
  split_ifs with h
  · simpa using (isVolterraIVPSolution_iff.mp h.choose_spec).2 0 ⟨le_rfl, hT⟩
  · rfl

private lemma isVolterraIVPSolution_ivpFlow_of_exists {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} (hex : ∃ y, IsVolterraIVPSolution α T f ρ₀ y) :
    IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) := by
  rw [ivpFlow_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- Canonical variational matrix $\Phi(t, \rho_0) \in \mathbb{R}^{m \times m}$ along
`ivpFlow α T f ρ₀`, defined as `linearVariationalMatrix` for the Jacobian matrix curve
$x \mapsto f'(y(x, \rho_0))$. -/
noncomputable def variationalMatrix {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) : ℝ → Matrix (Fin m) (Fin m) ℝ :=
  linearVariationalMatrix α T (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ₀ x))

/-- Definitional unfolding of `variationalMatrix`. -/
lemma variationalMatrix_def {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    variationalMatrix α T f ρ₀ =
      linearVariationalMatrix α T (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ₀ x)) := by rfl

/-- Pointwise evaluation of `variationalMatrix` via `linearVariationalMatrix`. -/
@[simp, grind =] theorem variationalMatrix_apply {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    variationalMatrix α T f ρ₀ t =
      linearVariationalMatrix α T (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ₀ x)) t := by rfl

/-- Initial value `variationalMatrix α T f ρ₀ 0 = 1` when `0 ≤ T`. -/
@[grind =] theorem variationalMatrix_zero {m : ℕ} {α T : ℝ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (hT : 0 ≤ T) :
    variationalMatrix α T f ρ₀ 0 = 1 := by
  rw [variationalMatrix_apply, linearVariationalMatrix_zero _ hT]

private lemma autonomous_volterra_unique_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α T : ℝ} {f : E → E} {y₀ : E} {y₁ y₂ : ℝ → E}
    {U : Set E} (hα : 0 < α) (hT : 0 ≤ T) (hy₁_cont : ContinuousOn y₁ (Icc 0 T))
    (hy₁_eq : ∀ t ∈ Icc 0 T, y₁ t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (y₁ x)) t)
    (hy₂_cont : ContinuousOn y₂ (Icc 0 T))
    (hy₂_eq : ∀ t ∈ Icc 0 T, y₂ t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (y₂ x)) t)
    (hU : IsOpen U) (hy₁U : y₁ '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    EqOn y₁ y₂ (Icc 0 T) := by
  have h0_eq : y₁ 0 = y₂ 0 := by
    have h1 := hy₁_eq 0 ⟨le_rfl, hT⟩; have h2 := hy₂_eq 0 ⟨le_rfl, hT⟩
    simp only [riemannLiouvilleIntegral_same, add_zero] at h1 h2; exact h1.trans h2.symm
  rcases eq_or_lt_of_le hT with rfl | _
  · intro t ht; rw [le_antisymm ht.2 ht.1]; exact h0_eq
  let R : Set ℝ := {t ∈ Icc 0 T | EqOn y₁ y₂ (Icc 0 t)}
  have h0R : (0 : ℝ) ∈ R := ⟨⟨le_rfl, hT⟩, fun s hs ↦ le_antisymm hs.2 hs.1 ▸ h0_eq⟩
  have hR_bdd : BddAbove R := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup R
  have htStar_nonneg : 0 ≤ tStar := le_csSup hR_bdd h0R
  have htStar_le : tStar ≤ T := csSup_le ⟨0, h0R⟩ fun _ ht ↦ ht.1.2
  have htStar_mem : tStar ∈ R := by
    refine ⟨⟨htStar_nonneg, htStar_le⟩, ?_⟩
    rcases eq_or_lt_of_le htStar_nonneg with h0 | htStar_pos
    · intro s hs; rw [le_antisymm (hs.2.trans h0.symm.le) hs.1]; exact h0_eq
    · have hIoo : EqOn y₁ y₂ (Ioo 0 tStar) := fun s hs ↦ by
        obtain ⟨t, htR, hst⟩ := (lt_csSup_iff hR_bdd ⟨0, h0R⟩).mp hs.2
        exact htR.2 ⟨hs.1.le, hst.le⟩
      have hcl_eq : closure (Ioo 0 tStar) = Icc 0 tStar := closure_Ioo htStar_pos.ne
      have hclos := hIoo.of_subset_closure
        (hy₁_cont.mono (hcl_eq.trans_subset (Icc_subset_Icc_right htStar_le)))
        (hy₂_cont.mono (hcl_eq.trans_subset (Icc_subset_Icc_right htStar_le)))
        subset_closure Subset.rfl
      rwa [hcl_eq] at hclos
  by_cases hlt : tStar < T
  · exfalso
    have hy₁_memU : y₁ tStar ∈ U := hy₁U ⟨tStar, ⟨htStar_nonneg, htStar_le⟩, rfl⟩
    obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.isOpen_iff.mp hU (y₁ tStar) hy₁_memU
    have hf'_cont : ContinuousAt (fderiv ℝ f) (y₁ tStar) :=
      (hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.continuousAt (hU.mem_nhds hy₁_memU)
    obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ := Metric.continuousAt_iff.mp hf'_cont 1 zero_lt_one
    let r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    have hrU : ball (y₁ tStar) r ⊆ U := (ball_subset_ball (min_le_left r₁ r₂)).trans hr₁U
    let L' : ℝ≥0 := ⟨‖fderiv ℝ f (y₁ tStar)‖ + 1, by positivity⟩
    have hlip : LipschitzOnWith L' f (ball (y₁ tStar) r) :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z hz ↦ (hf.contDiffAt (hU.mem_nhds (hrU hz))).differentiableAt one_ne_zero)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          have hd := hr₂_bd (lt_of_lt_of_le (mem_ball.mp hz) (min_le_right r₁ r₂))
          rw [dist_eq_norm] at hd
          change ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f (y₁ tStar)‖ + 1
          linarith [norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f (y₁ tStar))])
        (convex_ball _ _)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hy₁_cont tStar ⟨htStar_nonneg, htStar_le⟩) r hr_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.continuousWithinAt_iff.mp (hy₂_cont tStar ⟨htStar_nonneg, htStar_le⟩) r hr_pos
    have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    let δ₃ : ℝ := (Real.Gamma (α + 1) / (2 * ((L' : ℝ) + 1))) ^ (1 / α)
    let δ : ℝ := min (T - tStar) (min (min (δ₁ / 2) (δ₂ / 2)) δ₃)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt)
      (lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
        (Real.rpow_pos_of_pos (by positivity) _))
    let t₁ : ℝ := tStar + δ
    have htStar_lt_t₁ : tStar < t₁ := by dsimp [t₁]; linarith
    have ht₁_le_T : t₁ ≤ T := by
      dsimp [t₁, δ]; linarith [min_le_left (T - tStar) (min (min (δ₁ / 2) (δ₂ / 2)) δ₃)]
    have hy₂_tStar : y₂ tStar = y₁ tStar := (htStar_mem.2 ⟨htStar_nonneg, le_rfl⟩).symm
    have hball_both : ∀ x ∈ Icc tStar t₁,
        y₁ x ∈ ball (y₁ tStar) r ∧ y₂ x ∈ ball (y₁ tStar) r := fun x hx ↦ by
      have hx_Icc : x ∈ Icc 0 T := ⟨htStar_nonneg.trans hx.1, hx.2.trans ht₁_le_T⟩
      have hdist_x : dist x tStar ≤ δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; dsimp [t₁] at hx; linarith [hx.2]
      have hδ1 : δ ≤ δ₁ / 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hδ2 : δ ≤ δ₂ / 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨mem_ball.mpr (hδ₁ hx_Icc (by linarith)),
        hy₂_tStar ▸ mem_ball.mpr (hδ₂ hx_Icc (by linarith))⟩
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr htStar_lt_t₁.le)
      (((hy₁_cont.sub hy₂_cont).norm).mono (Icc_subset_Icc htStar_nonneg ht₁_le_T))
    let M : ℝ := ‖y₁ s₀ - y₂ s₀‖
    have hM_bound : M ≤ (1 / 2) * M := by
      rcases eq_or_lt_of_le hs₀_mem.1 with hs₀_eq | _
      · have hzero : M = 0 := by
          dsimp [M]; rw [← hs₀_eq, htStar_mem.2 ⟨htStar_nonneg, le_rfl⟩, sub_self, norm_zero]
        linarith
      · have hs₀_Icc : s₀ ∈ Icc 0 T := ⟨htStar_nonneg.trans hs₀_mem.1, hs₀_mem.2.trans ht₁_le_T⟩
        have hf1 : RiemannLiouvilleIntegrable α 0 (fun x ↦ f (y₁ x)) s₀ :=
          ContinuousOn.riemannLiouvilleIntegrable hα
            (hf.continuousOn.comp (hy₁_cont.mono (Icc_subset_Icc_right hs₀_Icc.2))
              fun x hx ↦ hy₁U ⟨x, ⟨hx.1, hx.2.trans hs₀_Icc.2⟩, rfl⟩)
        have hf2 : RiemannLiouvilleIntegrable α 0 (fun x ↦ f (y₂ x)) s₀ :=
          ContinuousOn.riemannLiouvilleIntegrable hα
            (hf.continuousOn.comp (hy₂_cont.mono (Icc_subset_Icc_right hs₀_Icc.2)) fun x hx ↦ by
              rcases le_or_gt x tStar with hxt | hxt
              · rw [← htStar_mem.2 ⟨hx.1, hxt⟩]; exact hy₁U ⟨x, ⟨hx.1, hxt.trans htStar_le⟩, rfl⟩
              · exact hrU (hball_both x ⟨hxt.le, hx.2.trans hs₀_mem.2⟩).2)
        have hsub_y : y₁ s₀ - y₂ s₀ =
            riemannLiouvilleIntegral α tStar (fun x ↦ f (y₁ x) - f (y₂ x)) s₀ := by
          rw [hy₁_eq s₀ hs₀_Icc, hy₂_eq s₀ hs₀_Icc, add_sub_add_left_eq_sub,
            ← riemannLiouvilleIntegral_sub hf1 hf2, riemannLiouvilleIntegral_def,
            riemannLiouvilleIntegral_def]
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
            (Ioo_subset_Ioo_left htStar_nonneg) ?_
          have hsingleton : ({tStar} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
            rw [compl_mem_ae_iff]; simp
          filter_upwards [hsingleton] with x hx_ne hx_diff
          rcases lt_trichotomy x tStar with hlt_x | rfl | hgt_x
          · change ((s₀ - x) ^ (α - 1) / Real.Gamma α) • (f (y₁ x) - f (y₂ x)) = 0
            rw [htStar_mem.2 ⟨hx_diff.1.1.le, hlt_x.le⟩, sub_self, smul_zero]
          · exact absurd rfl hx_ne
          · exact absurd ⟨hgt_x, hx_diff.1.2⟩ hx_diff.2
        have hM_nn : 0 ≤ M := norm_nonneg _
        have hnorm_le := norm_riemannLiouvilleIntegral_le (a := tStar) (x := s₀)
          (M := ((L' : ℝ) + 1) * M) (f := fun x ↦ f (y₁ x) - f (y₂ x)) hα hs₀_mem.1 fun x hx ↦ by
            have hx_sub : x ∈ Icc tStar t₁ := ⟨hx.1.le, hx.2.le.trans hs₀_mem.2⟩
            calc ‖f (y₁ x) - f (y₂ x)‖
                ≤ (L' : ℝ) * ‖y₁ x - y₂ x‖ :=
                  hlip.norm_sub_le (hball_both x hx_sub).1 (hball_both x hx_sub).2
              _ ≤ (L' : ℝ) * M := mul_le_mul_of_nonneg_left (hs₀_max hx_sub) L'.2
              _ ≤ ((L' : ℝ) + 1) * M := by nlinarith
        have hs₀_sub : s₀ - tStar ≤ δ₃ :=
          (by dsimp [t₁] at hs₀_mem; linarith [hs₀_mem.2] : s₀ - tStar ≤ δ).trans
            ((min_le_right _ _).trans (min_le_right _ _))
        have hδ₃_pow : (s₀ - tStar) ^ α ≤ Real.Gamma (α + 1) / (2 * ((L' : ℝ) + 1)) :=
          (Real.rpow_le_rpow (sub_nonneg.mpr hs₀_mem.1) hs₀_sub hα.le).trans_eq <| by
            dsimp [δ₃]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne',
              Real.rpow_one]
        have hL1 : (0 : ℝ) < (L' : ℝ) + 1 := by positivity
        calc M = ‖riemannLiouvilleIntegral α tStar (fun x ↦ f (y₁ x) - f (y₂ x)) s₀‖ :=
              congr_arg norm hsub_y
          _ ≤ ((L' : ℝ) + 1) * M * (s₀ - tStar) ^ α / Real.Gamma (α + 1) := hnorm_le
          _ ≤ ((L' : ℝ) + 1) * M * (Real.Gamma (α + 1) / (2 * ((L' : ℝ) + 1))) /
                Real.Gamma (α + 1) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₃_pow (by positivity))
                hGα1.le
          _ = (1 / 2) * M := by field_simp [hGα1.ne', hL1.ne']
    have hM_zero : M = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have ht₁_mem : t₁ ∈ R := ⟨⟨htStar_nonneg.trans htStar_lt_t₁.le, ht₁_le_T⟩, fun x hx ↦ by
      rcases le_or_gt x tStar with hxt | hxt
      · exact htStar_mem.2 ⟨hx.1, hxt⟩
      · exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hs₀_max ⟨hxt.le, hx.2⟩).trans_eq hM_zero))⟩
    exact absurd (le_csSup hR_bdd ht₁_mem) (not_le.mpr htStar_lt_t₁)
  · simpa [le_antisymm htStar_le (not_lt.mp hlt)] using htStar_mem.2

/-- Unconditional trajectory uniqueness on $[0, T]$ for the autonomous Abel–Volterra initial value
problem whenever $f$ is $C^1$ on an open neighborhood $U$ of $y_1([0, T])$. -/
theorem volterraIVPSolution_unique_of_contDiffOn {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hα : 0 < α) (hT : 0 ≤ T)
    (hy₁ : IsVolterraIVPSolution α T f ρ₀ y₁) (hy₂ : IsVolterraIVPSolution α T f ρ₀ y₂)
    (hU : IsOpen U) (hy₁U : y₁ '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    EqOn y₁ y₂ (Icc 0 T) :=
  autonomous_volterra_unique_of_contDiffOn hα hT (isVolterraIVPSolution_iff.mp hy₁).1
    (isVolterraIVPSolution_iff.mp hy₁).2 (isVolterraIVPSolution_iff.mp hy₂).1
    (isVolterraIVPSolution_iff.mp hy₂).2 hU hy₁U hf

/-- Global existence and uniqueness on $[0, T]$ for the autonomous nonlinear Abel–Volterra
initial value problem under a global Lipschitz vector field $f$. -/
theorem existsUnique_volterraIVPSolution_of_lipschitz {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (hα : 0 < α) (hT : 0 ≤ T) (hf : LipschitzWith K f) :
    IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
      ∀ y, IsVolterraIVPSolution α T f ρ₀ y → EqOn y (ivpFlow α T f ρ₀) (Icc 0 T) := by
  let E := EuclideanSpace ℝ (Fin m)
  let P : C(Icc 0 T, E) → C(Icc 0 T, E) := fun u ↦ ContinuousMap.const (Icc 0 T) ρ₀ +
    rlIntegralCLM α T hα hT ⟨fun s ↦ f (u s), hf.continuous.comp u.continuous⟩
  have hP_app : ∀ (w : C(Icc 0 T, E)) (t : Icc 0 T),
      P w t = ρ₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (w (Set.projIcc 0 T hT x))) t.1 :=
    fun w t ↦ by simp [P]
  have hiter : ∀ (n : ℕ) (u v : C(Icc 0 T, E)) (t : Icc 0 T),
      ‖(P^[n] u) t - (P^[n] v) t‖ ≤
        ((K : ℝ) * t.1 ^ α) ^ n / Real.Gamma (α * n + 1) * dist u v := by
    intro n; induction n with
    | zero =>
      intro u v t
      simpa [Real.Gamma_one, dist_eq_norm] using ContinuousMap.norm_coe_le_norm (u - v) t
    | succ n ih =>
      intro u v t; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hu_int : RiemannLiouvilleIntegrable α 0
          (fun x ↦ f ((P^[n] u) (Set.projIcc 0 T hT x))) t.1 :=
        ContinuousOn.riemannLiouvilleIntegrable hα
          (hf.continuous.comp
            ((P^[n] u).continuous.comp (continuous_projIcc (h := hT)))).continuousOn
      have hv_int : RiemannLiouvilleIntegrable α 0
          (fun x ↦ f ((P^[n] v) (Set.projIcc 0 T hT x))) t.1 :=
        ContinuousOn.riemannLiouvilleIntegrable hα
          (hf.continuous.comp
            ((P^[n] v).continuous.comp (continuous_projIcc (h := hT)))).continuousOn
      have hdiff_eq : (P (P^[n] u)) t - (P (P^[n] v)) t = riemannLiouvilleIntegral α 0
          (fun x ↦ f ((P^[n] u) (Set.projIcc 0 T hT x)) -
            f ((P^[n] v) (Set.projIcc 0 T hT x))) t.1 := by
        rw [hP_app, hP_app, add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub hu_int hv_int]
        rfl
      rw [hdiff_eq]
      refine rlIntegral_iterated_step hα K.2 dist_nonneg t.2.1 n fun x hx ↦ ?_
      let x' : Icc 0 T := Set.projIcc 0 T hT x
      have hx' : x'.1 = x :=
        congr_arg Subtype.val (Set.projIcc_of_mem hT ⟨hx.1.le, hx.2.le.trans t.2.2⟩)
      calc ‖f ((P^[n] u) x') - f ((P^[n] v) x')‖
          ≤ (K : ℝ) * ‖(P^[n] u) x' - (P^[n] v) x'‖ := hf.norm_sub_le _ _
        _ ≤ (K : ℝ) * (((K : ℝ) * x'.1 ^ α) ^ n / Real.Gamma (α * n + 1) * dist u v) :=
            mul_le_mul_of_nonneg_left (ih u v x') K.2
        _ = (K : ℝ) * (((K : ℝ) * x ^ α) ^ n / Real.Gamma (α * n + 1) * dist u v) := by rw [hx']
  obtain ⟨N, hN⟩ := ((tendsto_order.mp
    (Real.hasSum_mittagLeffler hα 1 ((K : ℝ) * T ^ α)).summable.tendsto_atTop_zero).2
    (1 / 2) (by norm_num)).exists
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (P^[N]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm]; refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have hGn : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : ((K : ℝ) * t.1 ^ α) ^ N / Real.Gamma (α * N + 1) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg K.2 (Real.rpow_nonneg t.2.1 α))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2.1 t.2.2 hα.le) K.2) N)
        hGn.le).trans hN.le
    exact (hiter N u v t).trans
      ((mul_le_mul_of_nonneg_right h2 dist_nonneg).trans_eq (by norm_num))
  let uStar : C(Icc 0 T, E) := hcontract.fixedPoint (P^[N])
  have huStar_fp : Function.IsFixedPt P uStar := hcontract.isFixedPt_fixedPoint_iterate
  let yStar : ℝ → E := fun t ↦ uStar (Set.projIcc 0 T hT t)
  have hyStar_sol : IsVolterraIVPSolution α T f ρ₀ yStar := by
    rw [isVolterraIVPSolution_iff]
    refine ⟨(uStar.continuous.comp (continuous_projIcc (h := hT))).continuousOn, fun t ht ↦ ?_⟩
    dsimp only [yStar]
    rw [Set.projIcc_of_mem hT ht, ContinuousMap.congr_fun huStar_fp.symm ⟨t, ht⟩, hP_app]
  have hivp_sol := isVolterraIVPSolution_ivpFlow_of_exists ⟨yStar, hyStar_sol⟩
  have huniq : ∀ y, IsVolterraIVPSolution α T f ρ₀ y → EqOn y yStar (Icc 0 T) := fun y hy ↦ by
    rcases isVolterraIVPSolution_iff.mp hy with ⟨hy_cont, hy_eq⟩
    let u : C(Icc 0 T, E) :=
      ⟨fun s ↦ y s.1, hy_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
    have hu_fp : Function.IsFixedPt P u := by
      apply ContinuousMap.ext; rintro ⟨t, ht⟩; rw [hP_app]
      change ρ₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (u (Set.projIcc 0 T hT x))) t = y t
      rw [hy_eq t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun x hx ↦ by
        rw [Set.projIcc_of_mem hT ⟨hx.1.le, hx.2.le.trans ht.2⟩]; rfl
    have hu_eq : u = uStar := hcontract.fixedPoint_unique (hu_fp.iterate N)
    intro t ht; dsimp only [yStar]
    rw [Set.projIcc_of_mem hT ht, ← ContinuousMap.congr_fun hu_eq ⟨t, ht⟩]; rfl
  exact ⟨hivp_sol, fun y hy t ht ↦
    (huniq y hy ht).trans (huniq (ivpFlow α T f ρ₀) hivp_sol ht).symm⟩

/-! ### Banach-Space Volterra Operator Helpers -/

private lemma rlIntegralCLM_comp_applyCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (K : C(Icc 0 T, F →L[ℝ] F)) :
    (rlIntegralCLM α T hα hT).comp (ContinuousMap.applyContinuousLinearMap K) =
      rlVolterraOpCLM α T hα hT K := by
  ext u t; simp [ContinuousMap.applyContinuousLinearMap_apply]

private lemma contDiff_mulOpCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞ω) : ContDiff ℝ n (mulOpCLM F) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F →L[ℝ] F)
    (F := (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F)) (mulOpCLM F)

private lemma hasFDerivAt_rlIntegral_mkD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {f : F → F} {U : Set F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {u : C(Icc 0 T, F)} (huU : ∀ s : Icc 0 T, u s ∈ U) :
    HasFDerivAt
      (fun w : C(Icc 0 T, F) ↦ rlIntegralCLM α T hα hT (ContinuousMap.mkD (fun s ↦ f (w s)) 0))
      (rlVolterraOpCLM α T hα hT ⟨fun s ↦ fderiv ℝ f (u s),
        (hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp_continuous
          u.continuous huU⟩)
      u := by
  have hΘ_ev : ∀ᶠ w in 𝓝 u, ∀ s : Icc 0 T,
      ContinuousMap.mkD (fun s' ↦ f (w s')) 0 s = f (w s) := by
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hU (fun s _ ↦ huU s)]
      with w hw s
    exact ContinuousMap.mkD_apply_of_continuous
      (hf.continuousOn.comp_continuous w.continuous fun s' ↦ hw (mem_univ s'))
  rw [← rlIntegralCLM_comp_applyCLM hα hT _]
  exact (rlIntegralCLM α T hα hT).hasFDerivAt.comp u
    (ContinuousMap.hasFDerivAt_of_eventually_apply_eq hU hf huU hΘ_ev)

private lemma continuousOn_jacobianMatrix_comp {m : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hy : ContinuousOn y (Icc 0 T))
    (hyU : ∀ x ∈ Icc 0 T, y x ∈ U) :
    ContinuousOn (fun x ↦ jacobianMatrix f (y x)) (Icc 0 T) :=
  (Matrix.continuous_toEuclideanCLM_symm.continuousOn.comp
    ((hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp hy hyU)
    (mapsTo_image _ _)).congr fun x _ ↦ jacobianMatrix_def f (y x)

private lemma toEuclideanCLM_variationalMatrix_eq {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ : EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hT : 0 ≤ T)
    (hJ_cont : ContinuousOn (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ x)) (Icc 0 T)) :
    ContinuousOn (variationalMatrix α T f ρ) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ t) =
          1 + riemannLiouvilleIntegral α 0 (fun x ↦
            fderiv ℝ f (ivpFlow α T f ρ x) ∘L
              Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ x)) t := by
  have hvol : IsLinearVolterraVariationalSolution α T
      (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ x)) (variationalMatrix α T f ρ) := by
    rw [variationalMatrix_def]
    exact (existsUnique_linearVolterraVariationalSolution hα0 hT hJ_cont).1
  rcases isLinearVolterraVariationalSolution_iff.mp hvol with ⟨hΦ_cont, hΦ_eq⟩
  refine ⟨hΦ_cont, fun t ht ↦ ?_⟩
  have hG_cont : ContinuousOn
      (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ x) * variationalMatrix α T f ρ x) (Icc 0 t) :=
    (hJ_cont.mono (Icc_subset_Icc_right ht.2)).mul (hΦ_cont.mono (Icc_subset_Icc_right ht.2))
  have hG_int : ∀ i j : Fin m, RiemannLiouvilleIntegrable α 0
      (fun x ↦ (jacobianMatrix f (ivpFlow α T f ρ x) * variationalMatrix α T f ρ x) i j) t :=
    fun i j ↦ by
      have hp : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact ContinuousOn.riemannLiouvilleIntegrable hα0
        (hp.continuousOn.comp hG_cont (mapsTo_image _ _))
  have hs_eq := congr_arg (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (hΦ_eq t ht)
  rw [map_add, map_one, toEuclideanCLM_matrixRLIntegral hG_int] at hs_eq
  rw [hs_eq]; congr 1
  exact riemannLiouvilleIntegral_congr fun x _ ↦ by
    rw [map_mul, toEuclideanCLM_jacobianMatrix, ContinuousLinearMap.mul_def]

/-! ### Callback-Free Caputo Regularity via Euler Dilation -/

private lemma riemannLiouvilleIntegral_comp_mul_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (g : ℝ → E) :
    c ^ α • riemannLiouvilleIntegral α 0 (fun τ ↦ g (c * τ)) s =
      riemannLiouvilleIntegral α 0 g (c * s) := by
  rcases eq_or_lt_of_le hs with rfl | _
  · simp [riemannLiouvilleIntegral_same]
  let φ : ℝ → E := fun x ↦ ((c * s - x) ^ (α - 1) / Real.Gamma α) • g x
  have hmul := intervalIntegral.smul_integral_comp_mul_left (f := φ) (a := 0) (b := s) c
  rw [mul_zero, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (mul_nonneg hc.le hs), integral_Ioc_eq_integral_Ioo,
    ← riemannLiouvilleIntegral_def] at hmul
  have hcongr : (∫ τ in Ioo 0 s, φ (c * τ)) =
      c ^ (α - 1) • riemannLiouvilleIntegral α 0 (fun τ ↦ g (c * τ)) s := by
    rw [riemannLiouvilleIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    dsimp only [φ]
    rw [show c * s - c * τ = c * (s - τ) by ring, Real.mul_rpow hc.le (sub_pos.mpr hτ.2).le,
      mul_div_assoc, smul_smul]
  have hc_pow : c * c ^ (α - 1) = c ^ α :=
    calc c * c ^ (α - 1) = c ^ (1 : ℝ) * c ^ (α - 1) := by rw [Real.rpow_one]
      _ = c ^ ((1 : ℝ) + (α - 1)) := (Real.rpow_add hc 1 (α - 1)).symm
      _ = c ^ α := by ring_nf
  rwa [hcongr, smul_smul, hc_pow] at hmul

private theorem c1Alpha_of_autonomous_volterra_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T : ℝ} {f : E → E} {y₀ : E} {y : ℝ → E} {U : Set E} (hα0 : 0 < α) (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (y x)) t)
    (hU : IsOpen U) (hyU : y '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    DifferentiableOn ℝ y (Ioo 0 T) ∧ ContinuousOn (deriv y) (Ioo 0 T) ∧
      IntegrableOn (deriv y) (Ioo 0 T) ∧ DifferentiableOn ℝ (fun x ↦ f (y x)) (Ioo 0 T) ∧
      ContinuousOn (deriv fun x ↦ f (y x)) (Ioo 0 T) ∧
      IntegrableOn (deriv fun x ↦ f (y x)) (Ioo 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [differentiableOn_empty]
  let uStar : C(Icc 0 T, E) :=
    ⟨fun s ↦ y s.1, hy_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  have huStarU : ∀ s : Icc 0 T, uStar s ∈ U := fun s ↦ hyU ⟨s.1, s.2, rfl⟩
  let K : C(Icc 0 T, E →L[ℝ] E) := ⟨fun s ↦ fderiv ℝ f (uStar s),
    (hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp_continuous
      uStar.continuous huStarU⟩
  let g₀ : C(Icc 0 T, E) := α • (uStar - constCLM (Icc 0 T) E y₀)
  let L : C(Icc 0 T, E) →L[ℝ] C(Icc 0 T, E) := rlVolterraOpCLM α T hα0 hT K
  let V : C(Icc 0 T, E) := (ContinuousLinearMap.id ℝ C(Icc 0 T, E) - L).inverse g₀
  have hV_fp : V - L V = g₀ :=
    (isInvertible_id_sub_rlVolterraOpCLM hα0 hT K).self_apply_inverse g₀
  let fC : C(Icc 0 T, E) :=
    ⟨fun s ↦ f (uStar s), hf.continuousOn.comp_continuous uStar.continuous huStarU⟩
  let C_V : ℝ := (α * ‖fC‖ + ‖K‖ * ‖V‖) / Real.Gamma (α + 1)
  have hV_bound : ∀ z (hz : z ∈ Icc 0 T), ‖V ⟨z, hz⟩‖ ≤ C_V * z ^ α := fun z hz ↦ by
    have hV_eq : V ⟨z, hz⟩ = g₀ ⟨z, hz⟩ + (L V) ⟨z, hz⟩ :=
      sub_eq_iff_eq_add.mp (ContinuousMap.congr_fun hV_fp ⟨z, hz⟩)
    have hg₀_eq : g₀ ⟨z, hz⟩ = α • riemannLiouvilleIntegral α 0 (fun x ↦ f (y x)) z := by
      simp only [g₀, ContinuousMap.smul_apply, ContinuousMap.sub_apply, constCLM_apply]
      change α • (y z - y₀) = _; rw [hy_eq z hz, add_sub_cancel_left]
    have hg₀_le : ‖g₀ ⟨z, hz⟩‖ ≤ α * ‖fC‖ * z ^ α / Real.Gamma (α + 1) := by
      rw [hg₀_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
      have h1 := norm_riemannLiouvilleIntegral_le (a := 0) (x := z) (M := ‖fC‖)
        (f := fun x ↦ f (y x)) hα0 hz.1 fun x hx ↦
        ContinuousMap.norm_coe_le_norm fC ⟨x, hx.1.le, hx.2.le.trans hz.2⟩
      rw [sub_zero] at h1; exact (mul_le_mul_of_nonneg_left h1 hα0.le).trans_eq (by ring)
    have hLV_le : ‖(L V) ⟨z, hz⟩‖ ≤ ‖K‖ * ‖V‖ * z ^ α / Real.Gamma (α + 1) := by
      rw [rlVolterraOpCLM_apply]
      have h2 := norm_riemannLiouvilleIntegral_le (a := 0) (x := z) (M := ‖K‖ * ‖V‖)
        (f := fun x ↦ K (Set.projIcc 0 T hT x) (V (Set.projIcc 0 T hT x))) hα0 hz.1 fun x _ ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (ContinuousMap.norm_coe_le_norm K _) (ContinuousMap.norm_coe_le_norm V _)
            (norm_nonneg _) (norm_nonneg K))
      rwa [sub_zero] at h2
    exact (hV_eq ▸ norm_add_le _ _).trans
      ((add_le_add hg₀_le hLV_le).trans_eq (by dsimp [C_V]; ring))
  have hderiv_y : ∀ z (hz : z ∈ Ioo 0 T), HasDerivAt y (z⁻¹ • V ⟨z, hz.1.le, hz.2.le⟩) z := by
    intro z₀ hz₀
    let t₁ : ℝ := (z₀ + T) / 2
    have hz₀_lt_t₁ : z₀ < t₁ := by dsimp [t₁]; linarith [hz₀.2]
    have ht₁_lt_T : t₁ < T := by dsimp [t₁]; linarith [hz₀.2]
    have ht₁_pos : 0 < t₁ := hz₀.1.trans hz₀_lt_t₁
    have ht₁_le : 0 ≤ t₁ := ht₁_pos.le
    have hz₀_t₁ : z₀ ∈ Icc 0 t₁ := ⟨hz₀.1.le, hz₀_lt_t₁.le⟩
    let u₁ : C(Icc 0 t₁, E) := ⟨fun s ↦ y s.1,
      hy_cont.comp_continuous continuous_subtype_val fun s ↦ ⟨s.2.1, s.2.2.trans ht₁_lt_T.le⟩⟩
    have hu₁U : ∀ s : Icc 0 t₁, u₁ s ∈ U :=
      fun s ↦ hyU ⟨s.1, ⟨s.2.1, s.2.2.trans ht₁_lt_T.le⟩, rfl⟩
    let Θ₁ : C(Icc 0 t₁, E) → C(Icc 0 t₁, E) := fun u ↦ ContinuousMap.mkD (fun s ↦ f (u s)) 0
    let H : ℝ × C(Icc 0 t₁, E) → C(Icc 0 t₁, E) := fun p ↦
      p.2 - constCLM (Icc 0 t₁) E y₀ - (1 + p.1) ^ α • rlIntegralCLM α t₁ hα0 ht₁_le (Θ₁ p.2)
    have hΘ₁_u₁ : ∀ s : Icc 0 t₁, Θ₁ u₁ s = f (u₁ s) := fun s ↦
      ContinuousMap.mkD_apply_of_continuous (hf.continuousOn.comp_continuous u₁.continuous hu₁U)
    have hrl_u₁ : rlIntegralCLM α t₁ hα0 ht₁_le (Θ₁ u₁) = u₁ - constCLM (Icc 0 t₁) E y₀ := by
      apply ContinuousMap.ext; rintro ⟨s, hs⟩
      simp only [rlIntegralCLM_apply, ContinuousMap.sub_apply, constCLM_apply]
      have hcongr : riemannLiouvilleIntegral α 0 (fun x ↦ Θ₁ u₁ (Set.projIcc 0 t₁ ht₁_le x)) s =
          riemannLiouvilleIntegral α 0 (fun x ↦ f (y x)) s :=
        riemannLiouvilleIntegral_congr fun x hx ↦ by
          rw [hΘ₁_u₁ _, Set.projIcc_of_mem ht₁_le ⟨hx.1.le, hx.2.le.trans hs.2⟩]; rfl
      change _ = y s - y₀
      rw [hcongr, hy_eq s ⟨hs.1, hs.2.trans ht₁_lt_T.le⟩, add_sub_cancel_left]
    have hH0 : H (0, u₁) = 0 := by
      dsimp [H]; rw [add_zero, Real.one_rpow, one_smul, hrl_u₁, sub_self]
    have hH_c1 : ContDiffAt ℝ 1 H (0, u₁) :=
      (contDiffAt_snd.sub contDiffAt_const).sub
        ((ContDiffAt.rpow_const_of_ne ((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_fst)
          (by simp)).smul ((rlIntegralCLM (F := E) α t₁ hα0 ht₁_le).contDiff.contDiffAt.comp _
            ((ContinuousMap.contDiffAt_mkD_comp 1 hU hf hu₁U 0).comp (0, u₁) contDiffAt_snd)))
    let K₁ : C(Icc 0 t₁, E →L[ℝ] E) := ⟨fun s ↦ fderiv ℝ f (u₁ s),
      (hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp_continuous u₁.continuous hu₁U⟩
    let L₁ : C(Icc 0 t₁, E) →L[ℝ] C(Icc 0 t₁, E) := rlVolterraOpCLM α t₁ hα0 ht₁_le K₁
    have hd_rl_u₁ : HasFDerivAt (fun w ↦ rlIntegralCLM α t₁ hα0 ht₁_le (Θ₁ w)) L₁ u₁ :=
      hasFDerivAt_rlIntegral_mkD hα0 ht₁_le hU hf hu₁U
    have hdf_u : fderiv ℝ H (0, u₁) ∘L .inr ℝ ℝ C(Icc 0 t₁, E) =
        ContinuousLinearMap.id ℝ C(Icc 0 t₁, E) - L₁ := by
      have hcomp : HasFDerivAt (fun w ↦ H (0, w))
          (fderiv ℝ H (0, u₁) ∘L .inr ℝ ℝ C(Icc 0 t₁, E)) u₁ :=
        (hH_c1.differentiableAt one_ne_zero).hasFDerivAt.comp u₁
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) u₁)
      have hd1 : HasFDerivAt (fun w : C(Icc 0 t₁, E) ↦ w - constCLM (Icc 0 t₁) E y₀)
          (ContinuousLinearMap.id ℝ C(Icc 0 t₁, E)) u₁ :=
        (hasFDerivAt_id (𝕜 := ℝ) u₁).sub_const (constCLM (Icc 0 t₁) E y₀)
      have hexp : HasFDerivAt (fun w ↦ H (0, w))
          (ContinuousLinearMap.id ℝ C(Icc 0 t₁, E) - L₁) u₁ :=
        (hd1.sub hd_rl_u₁).congr_of_eventuallyEq <| Filter.Eventually.of_forall fun w ↦ by
          dsimp only [H, Pi.sub_apply]; rw [add_zero, Real.one_rpow, one_smul]
      exact hcomp.unique hexp
    have hL₁_inv := isInvertible_id_sub_rlVolterraOpCLM hα0 ht₁_le K₁
    have hinv : (fderiv ℝ H (0, u₁) ∘L .inr ℝ ℝ C(Icc 0 t₁, E)).IsInvertible := hdf_u ▸ hL₁_inv
    let ψ : ℝ → C(Icc 0 t₁, E) := hH_c1.implicitFunction one_ne_zero hinv
    have hψ0 : ψ 0 = u₁ := hH_c1.implicitFunction_apply_self one_ne_zero hinv
    have hψ_diff : DifferentiableAt ℝ ψ 0 :=
      (hH_c1.contDiffAt_implicitFunction one_ne_zero hinv).differentiableAt one_ne_zero
    have hH_ψ_ev : ∀ᶠ η in 𝓝 (0 : ℝ), H (η, ψ η) = 0 := by
      filter_upwards [hH_c1.eventually_apply_implicitFunction one_ne_zero hinv] with η hη
      rwa [hH0] at hη
    have hψ_U_ev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s : Icc 0 t₁, ψ η s ∈ U := by
      have hmaps := ContinuousMap.eventually_mapsTo isCompact_univ hU fun s _ ↦ hu₁U s
      filter_upwards [hψ_diff.continuousAt.eventually (hψ0.symm ▸ hmaps)] with η hη s
      exact hη (mem_univ s)
    let δ_η : ℝ := min (1 / 2) ((T - t₁) / t₁)
    have hδ_η_pos : 0 < δ_η := lt_min (by norm_num) (div_pos (sub_pos.mpr ht₁_lt_T) ht₁_pos)
    have hψ_eq_dil : ∀ᶠ η in 𝓝 (0 : ℝ), ψ η ⟨z₀, hz₀_t₁⟩ = y ((1 + η) * z₀) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_η_pos) hδ_η_pos, hH_ψ_ev, hψ_U_ev]
        with η hη_Ioo hHη hUη
      have hc_pos : 0 < 1 + η := by
        linarith [lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hη_Ioo.1]
      have hmap_T : ∀ s ∈ Icc 0 t₁, (1 + η) * s ∈ Icc 0 T := fun s hs ↦ by
        refine ⟨mul_nonneg hc_pos.le hs.1, ?_⟩
        have hη_le : η ≤ (T - t₁) / t₁ := hη_Ioo.2.le.trans (min_le_right _ _)
        calc (1 + η) * s ≤ (1 + (T - t₁) / t₁) * t₁ :=
              (mul_le_mul_of_nonneg_left hs.2 hc_pos.le).trans
                (mul_le_mul_of_nonneg_right (add_le_add_right hη_le 1) ht₁_le)
          _ = T := by field_simp [ht₁_pos.ne']; ring
      let y_dil : ℝ → E := fun s ↦ y ((1 + η) * s)
      let y_imp : ℝ → E := fun s ↦ ψ η (Set.projIcc 0 t₁ ht₁_le s)
      have hy_dil_cont : ContinuousOn y_dil (Icc 0 t₁) :=
        hy_cont.comp ((continuous_const.mul continuous_id).continuousOn) hmap_T
      have hy_dil_eq : ∀ s ∈ Icc 0 t₁, y_dil s =
          y₀ + riemannLiouvilleIntegral α 0 (fun τ ↦ (1 + η) ^ α • f (y_dil τ)) s := fun s hs ↦ by
        change y_dil s = y₀ + riemannLiouvilleIntegral α 0 (((1 + η) ^ α) • fun τ ↦ f (y_dil τ)) s
        rw [riemannLiouvilleIntegral_const_smul,
          riemannLiouvilleIntegral_comp_mul_left hc_pos hs.1 (fun x ↦ f (y x))]
        exact hy_eq ((1 + η) * s) (hmap_T s hs)
      have hy_imp_cont : ContinuousOn y_imp (Icc 0 t₁) :=
        ((ψ η).continuous.comp (continuous_projIcc (h := ht₁_le))).continuousOn
      have hΘ₁_η : ∀ s : Icc 0 t₁, Θ₁ (ψ η) s = f (ψ η s) := fun s ↦
        ContinuousMap.mkD_apply_of_continuous
          (hf.continuousOn.comp_continuous (ψ η).continuous hUη)
      have hy_imp_eq : ∀ s ∈ Icc 0 t₁, y_imp s =
          y₀ + riemannLiouvilleIntegral α 0 (fun τ ↦ (1 + η) ^ α • f (y_imp τ)) s := fun s hs ↦ by
        have hpt := ContinuousMap.congr_fun hHη ⟨s, hs⟩
        simp only [H, ContinuousMap.sub_apply, ContinuousMap.zero_apply,
          ContinuousMap.smul_apply, constCLM_apply, rlIntegralCLM_apply] at hpt
        dsimp only [y_imp]
        rw [Set.projIcc_of_mem ht₁_le hs, sub_eq_iff_eq_add.mp (sub_eq_zero.mp hpt),
          add_comm, ← riemannLiouvilleIntegral_const_smul]
        congr 1; exact riemannLiouvilleIntegral_congr fun τ _ ↦
          congr_arg ((1 + η) ^ α • ·) (hΘ₁_η (Set.projIcc 0 t₁ ht₁_le τ))
      have hy_dil_U : y_dil '' Icc 0 t₁ ⊆ U := by
        rintro _ ⟨s, hs, rfl⟩; exact hyU ⟨(1 + η) * s, hmap_T s hs, rfl⟩
      have heq_on := autonomous_volterra_unique_of_contDiffOn hα0 ht₁_le
        hy_dil_cont hy_dil_eq hy_imp_cont hy_imp_eq hU hy_dil_U (hf.const_smul ((1 + η) ^ α))
      have hz₀_eq := (heq_on hz₀_t₁).symm
      dsimp only [y_imp, y_dil] at hz₀_eq; rwa [Set.projIcc_of_mem ht₁_le hz₀_t₁] at hz₀_eq
    let v₁ : C(Icc 0 t₁, E) := deriv ψ 0
    have hv₁_hd : HasDerivAt ψ v₁ 0 := hψ_diff.hasDerivAt
    have hd_rpow : HasDerivAt (fun η : ℝ ↦ (1 + η) ^ α) α 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (Or.inl (by norm_num))
    have hd_rl : HasDerivAt (fun η : ℝ ↦ rlIntegralCLM α t₁ hα0 ht₁_le (Θ₁ (ψ η))) (L₁ v₁) 0 :=
      (hψ0.symm ▸ hd_rl_u₁).comp_hasDerivAt 0 hv₁_hd
    have hd_prod : HasDerivAt
        (fun η : ℝ ↦ (1 + η) ^ α • rlIntegralCLM α t₁ hα0 ht₁_le (Θ₁ (ψ η)))
        (L₁ v₁ + α • (u₁ - constCLM (Icc 0 t₁) E y₀)) 0 :=
      (hd_rpow.smul hd_rl).congr_deriv (by rw [add_zero, Real.one_rpow, one_smul, hψ0, hrl_u₁])
    have hv₁_fp : (ContinuousLinearMap.id ℝ C(Icc 0 t₁, E) - L₁) v₁ =
        α • (u₁ - constCLM (Icc 0 t₁) E y₀) := by
      have h0 := ((hv₁_hd.sub_const _).sub hd_prod).unique
        ((hasDerivAt_const (0 : ℝ) (0 : C(Icc 0 t₁, E))).congr_of_eventuallyEq hH_ψ_ev)
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      exact sub_eq_zero.mp (by rw [← h0]; abel)
    let V₁ : C(Icc 0 t₁, E) := ContinuousMap.mk
      (fun s ↦ V ⟨s.1, s.2.1, s.2.2.trans ht₁_lt_T.le⟩)
      (V.continuous.comp
        (continuous_subtype_val.subtype_mk fun s ↦ ⟨s.2.1, s.2.2.trans ht₁_lt_T.le⟩))
    have hV₁_fp : (ContinuousLinearMap.id ℝ C(Icc 0 t₁, E) - L₁) V₁ =
        α • (u₁ - constCLM (Icc 0 t₁) E y₀) := by
      apply ContinuousMap.ext; rintro ⟨s, hs⟩
      have hpt := ContinuousMap.congr_fun hV_fp ⟨s, hs.1, hs.2.trans ht₁_lt_T.le⟩
      simp only [g₀, ContinuousMap.sub_apply, ContinuousMap.smul_apply, constCLM_apply] at hpt
      simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, constCLM_apply]
      change V ⟨s, hs.1, hs.2.trans ht₁_lt_T.le⟩ - (L₁ V₁) ⟨s, hs⟩ =
        α • (uStar ⟨s, hs.1, hs.2.trans ht₁_lt_T.le⟩ - y₀)
      rw [← hpt]; congr 1; rw [rlVolterraOpCLM_apply, rlVolterraOpCLM_apply]
      refine riemannLiouvilleIntegral_congr fun x hx ↦ ?_
      have hx₁ : x ∈ Icc 0 t₁ := ⟨hx.1.le, hx.2.le.trans hs.2⟩
      rw [Set.projIcc_of_mem ht₁_le hx₁, Set.projIcc_of_mem hT ⟨hx.1.le, hx₁.2.trans ht₁_lt_T.le⟩]
      rfl
    have hv₁_eq : v₁ = V₁ := hL₁_inv.injective (hv₁_fp.trans hV₁_fp.symm)
    let φ_tau : ℝ → ℝ := fun τ ↦ z₀⁻¹ * (τ - z₀)
    have hd_eval0 : HasDerivAt (fun η : ℝ ↦ y ((1 + η) * z₀)) (V ⟨z₀, hz₀.1.le, hz₀.2.le⟩) 0 := by
      have hev : (fun η : ℝ ↦ y ((1 + η) * z₀)) =ᶠ[𝓝 0]
          (ContinuousMap.evalCLM ℝ (⟨z₀, hz₀_t₁⟩ : Icc 0 t₁)) ∘ ψ :=
        hψ_eq_dil.mono fun η hη ↦ by
          dsimp only [Function.comp_apply]; rw [ContinuousMap.evalCLM_apply, hη]
      simpa [ContinuousMap.evalCLM_apply, hv₁_eq, V₁] using
        ((ContinuousMap.evalCLM ℝ (⟨z₀, hz₀_t₁⟩ : Icc 0 t₁)).hasFDerivAt.comp_hasDerivAt 0 hv₁_hd
          |>.congr_of_eventuallyEq hev)
    have hd_eval : HasDerivAt (fun η : ℝ ↦ y ((1 + η) * z₀))
        (V ⟨z₀, hz₀.1.le, hz₀.2.le⟩) (φ_tau z₀) := by
      rw [show φ_tau z₀ = 0 by dsimp [φ_tau]; ring]; exact hd_eval0
    have hφ_hd : HasDerivAt φ_tau z₀⁻¹ z₀ := by
      simpa [φ_tau] using ((hasDerivAt_id z₀).sub_const z₀).const_mul z₀⁻¹
    refine (hd_eval.scomp z₀ hφ_hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Function.comp_apply, φ_tau]; congr 1; field_simp [hz₀.1.ne']; ring
  have hy_diff : DifferentiableOn ℝ y (Ioo 0 T) :=
    fun z hz ↦ (hderiv_y z hz).differentiableAt.differentiableWithinAt
  have hy_deriv_eq : ∀ z (hz : z ∈ Ioo 0 T), deriv y z = z⁻¹ • V ⟨z, hz.1.le, hz.2.le⟩ :=
    fun z hz ↦ (hderiv_y z hz).deriv
  have hy_deriv_cont : ContinuousOn (deriv y) (Ioo 0 T) :=
    ((continuousOn_id.inv₀ fun _ (hz : _ ∈ Ioo 0 T) ↦ hz.1.ne').smul
      (V.continuous.comp (continuous_projIcc (h := hT))).continuousOn).congr fun z hz ↦ by
      rw [hy_deriv_eq z hz]
      change z⁻¹ • V ⟨z, hz.1.le, hz.2.le⟩ = z⁻¹ • V (Set.projIcc 0 T hT z)
      rw [Set.projIcc_of_mem hT ⟨hz.1.le, hz.2.le⟩]
  have hy_deriv_int : IntegrableOn (deriv y) (Ioo 0 T) := by
    have hdom : IntegrableOn (fun z : ℝ ↦ C_V * z ^ (α - 1)) (Ioo 0 T) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hT_pos).mpr (by linarith)).const_mul C_V
    refine hdom.mono' (hy_deriv_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [hy_deriv_eq z hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz.1)]
    calc z⁻¹ * ‖V ⟨z, hz.1.le, hz.2.le⟩‖
        ≤ z⁻¹ * (C_V * z ^ α) :=
          mul_le_mul_of_nonneg_left (hV_bound z ⟨hz.1.le, hz.2.le⟩) (inv_nonneg.mpr hz.1.le)
      _ = C_V * (z ^ (-1 : ℝ) * z ^ α) := by rw [Real.rpow_neg_one]; ring
      _ = C_V * z ^ (α - 1) := by rw [← Real.rpow_add hz.1, show (-1 : ℝ) + α = α - 1 by ring]
  have hderiv_fy : ∀ z (hz : z ∈ Ioo 0 T),
      HasDerivAt (fun x ↦ f (y x)) (K ⟨z, hz.1.le, hz.2.le⟩ (deriv y z)) z := fun z hz ↦
    (((hf.contDiffAt (hU.mem_nhds (hyU ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt z (hderiv_y z hz)).congr_deriv
      (congr_arg (fderiv ℝ f (y z)) (hy_deriv_eq z hz).symm)
  have hfy_diff : DifferentiableOn ℝ (fun x ↦ f (y x)) (Ioo 0 T) :=
    fun z hz ↦ (hderiv_fy z hz).differentiableAt.differentiableWithinAt
  have hfy_deriv_cont : ContinuousOn (deriv fun x ↦ f (y x)) (Ioo 0 T) :=
    (((K.continuous.comp (continuous_projIcc (h := hT))).continuousOn).clm_apply
      hy_deriv_cont).congr fun z hz ↦ by
      rw [(hderiv_fy z hz).deriv]
      change K ⟨z, hz.1.le, hz.2.le⟩ (deriv y z) = K (Set.projIcc 0 T hT z) (deriv y z)
      rw [Set.projIcc_of_mem hT ⟨hz.1.le, hz.2.le⟩]
  have hfy_deriv_int : IntegrableOn (deriv fun x ↦ f (y x)) (Ioo 0 T) := by
    refine (hy_deriv_int.norm.const_mul ‖K‖).mono'
      (hfy_deriv_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [(hderiv_fy z hz).deriv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm K _) (norm_nonneg _))
  exact ⟨hy_diff, hy_deriv_cont, hy_deriv_int, hfy_diff, hfy_deriv_cont, hfy_deriv_int⟩

/-- Callback-free Volterra-to-Caputo regularity for autonomous fractional IVPs: if $y$ solves the
Abel–Volterra equation on $[0, T]$ inside an open $C^1$ domain $U$ of $f$, then $y$ is
continuously differentiable on $(0, T)$ with integrable first derivative on $(0, T)$ and solves
the Caputo fractional initial value problem $y^{(\alpha)}(t) = f(y(t))$ on $[0, T]$. -/
theorem isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hy : IsVolterraIVPSolution α T f ρ₀ y)
    (hU : IsOpen U) (hyU : y '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    DifferentiableOn ℝ y (Ioo 0 T) ∧
      ContinuousOn (deriv y) (Ioo 0 T) ∧
      IntegrableOn (deriv y) (Ioo 0 T) ∧
      IsCaputoIVPSolution α T f ρ₀ y := by
  rcases isVolterraIVPSolution_iff.mp hy with ⟨hy_cont, hy_eq⟩
  obtain ⟨hy_diff, hy_dcont, hy_dint, hfy_diff, hfy_dcont, hfy_dint⟩ :=
    c1Alpha_of_autonomous_volterra_contDiffOn hα0 hT hy_cont hy_eq hU hyU hf
  exact ⟨hy_diff, hy_dcont, hy_dint, isCaputoIVPSolution_of_c1Alpha hα0 hα1 hT hy
    (hf.continuousOn.comp hy_cont fun x hx ↦ hyU ⟨x, hx, rfl⟩) hfy_diff hfy_dcont hfy_dint⟩

/-- Caputo fractional variational equation $\Phi^{(\alpha)}(t, \rho_0) = f'(y(t, \rho_0))
\Phi(t, \rho_0)$ on $(0, T]$ with $\Phi(0, \rho_0) = I$ when $f'(y(\cdot, \rho_0))
\Phi(\cdot, \rho_0)$ is entrywise $C^1$ on $(0, T)$ with integrable derivative. -/
theorem isCaputoVariationalSolution_variationalMatrix {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hsol : IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀))
    (hU : IsOpen U) (himg : ivpFlow α T f ρ₀ '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hG_diff : ∀ i j : Fin m, DifferentiableOn ℝ
      (fun x ↦ (jacobianMatrix f (ivpFlow α T f ρ₀ x) * variationalMatrix α T f ρ₀ x) i j)
      (Ioo 0 T))
    (hG_deriv_cont : ∀ i j : Fin m, ContinuousOn
      (deriv fun x ↦ (jacobianMatrix f (ivpFlow α T f ρ₀ x) * variationalMatrix α T f ρ₀ x) i j)
      (Ioo 0 T))
    (hG_int : ∀ i j : Fin m, IntegrableOn
      (deriv fun x ↦ (jacobianMatrix f (ivpFlow α T f ρ₀ x) * variationalMatrix α T f ρ₀ x) i j)
      (Ioo 0 T)) :
    IsCaputoVariationalSolution α T f (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) := by
  have hJ_cont := continuousOn_jacobianMatrix_comp hU hf
    (isVolterraIVPSolution_iff.mp hsol).1 fun x hx ↦ himg ⟨x, hx, rfl⟩
  have hvol : IsLinearVolterraVariationalSolution α T
      (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ₀ x)) (variationalMatrix α T f ρ₀) := by
    rw [variationalMatrix_def]
    exact (existsUnique_linearVolterraVariationalSolution hα0 hT hJ_cont).1
  rw [isCaputoVariationalSolution_iff]
  exact isLinearCaputoVariationalSolution_iff.mp
    (isLinearCaputoVariationalSolution_of_c1Alpha hα0 hα1 hT hJ_cont hvol
      hG_diff hG_deriv_cont hG_int)

/-- Callback-free Caputo fractional variational equation satisfaction: if $f$ is $C^2$ on an open
neighborhood $U$ of the Volterra trajectory $y([0, T])$, then `variationalMatrix α T f ρ₀` solves
$\Phi^{(\alpha)}(t, \rho_0) = f'(y(t, \rho_0)) \Phi(t, \rho_0)$ on $(0, T]$ with
$\Phi(0, \rho_0) = I$. -/
theorem isCaputoVariationalSolution_variationalMatrix_of_contDiffOn {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hsol : IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀))
    (hU : IsOpen U) (himg : ivpFlow α T f ρ₀ '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    IsCaputoVariationalSolution α T f (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) := by
  let E₀ := EuclideanSpace ℝ (Fin m)
  let M_clm := E₀ →L[ℝ] E₀
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le one_le_two
  have hf'1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (m := 1) (by norm_num)
  let W : Set (E₀ × M_clm) := U ×ˢ univ
  have hW : IsOpen W := hU.prod isOpen_univ
  let F : E₀ × M_clm → E₀ × M_clm := fun p ↦ (f p.1, mulOpCLM E₀ (fderiv ℝ f p.1) p.2)
  have hF : ContDiffOn ℝ 1 F W := by
    have hF1 : ContDiffOn ℝ 1 (fun p : E₀ × M_clm ↦ f p.1) W :=
      hf1.comp contDiffOn_fst fun _ (hp : _ ∈ W) ↦ hp.1
    have hF2 : ContDiffOn ℝ 1 (fun p : E₀ × M_clm ↦ mulOpCLM E₀ (fderiv ℝ f p.1) p.2) W :=
      ((contDiff_mulOpCLM (F := E₀) 1).comp_contDiffOn
        (hf'1.comp contDiffOn_fst fun _ (hp : _ ∈ W) ↦ hp.1)).clm_apply contDiffOn_snd
    exact hF1.prodMk hF2
  rcases isVolterraIVPSolution_iff.mp hsol with ⟨hy_cont, hy_eq⟩
  have hJ_cont := continuousOn_jacobianMatrix_comp hU hf1 hy_cont fun x hx ↦ himg ⟨x, hx, rfl⟩
  obtain ⟨hΦ_cont, heΦ_eq⟩ := toEuclideanCLM_variationalMatrix_eq hα0 hT hJ_cont
  let Y : ℝ → E₀ × M_clm := fun t ↦ (ivpFlow α T f ρ₀ t, e (variationalMatrix α T f ρ₀ t))
  have hY_cont : ContinuousOn Y (Icc 0 T) :=
    hy_cont.prodMk (Matrix.continuous_toEuclideanCLM.continuousOn.comp hΦ_cont (mapsTo_image _ _))
  have hYW : Y '' Icc 0 T ⊆ W := by rintro _ ⟨t, ht, rfl⟩; exact ⟨himg ⟨t, ht, rfl⟩, trivial⟩
  have hY_eq : ∀ t ∈ Icc 0 T, Y t = (ρ₀, (1 : M_clm)) +
      riemannLiouvilleIntegral α 0 (fun x ↦ F (Y x)) t := fun t ht ↦ by
    have hFY_int : IntegrableOn
        (fun x ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • F (Y x)) (Ioo 0 t) :=
      riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα0
        ((hF.continuousOn.comp hY_cont fun x hx ↦ hYW ⟨x, hx, rfl⟩).mono
          (Icc_subset_Icc_right ht.2)))
    apply Prod.ext
    · change ivpFlow α T f ρ₀ t = ρ₀ + ContinuousLinearMap.fst ℝ E₀ M_clm
        (riemannLiouvilleIntegral α 0 (fun x ↦ F (Y x)) t)
      rw [riemannLiouvilleIntegral_def, ← (ContinuousLinearMap.fst ℝ E₀ M_clm).integral_comp_comm
        hFY_int, hy_eq t ht, riemannLiouvilleIntegral_def]; rfl
    · change e (variationalMatrix α T f ρ₀ t) = 1 + ContinuousLinearMap.snd ℝ E₀ M_clm
        (riemannLiouvilleIntegral α 0 (fun x ↦ F (Y x)) t)
      rw [riemannLiouvilleIntegral_def, ← (ContinuousLinearMap.snd ℝ E₀ M_clm).integral_comp_comm
        hFY_int, heΦ_eq t ht, riemannLiouvilleIntegral_def]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp [e, F, Y]
  obtain ⟨_, _, _, hFY_diff, hFY_dcont, hFY_dint⟩ :=
    c1Alpha_of_autonomous_volterra_contDiffOn hα0 hT hY_cont hY_eq hW hYW hF
  let π : Fin m → Fin m → (E₀ × M_clm) →L[ℝ] ℝ := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.apply ℝ E₀ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.snd ℝ E₀ M_clm))
  have hentry : ∀ (i j : Fin m) (x : ℝ),
      (jacobianMatrix f (ivpFlow α T f ρ₀ x) * variationalMatrix α T f ρ₀ x) i j =
        π i j (F (Y x)) := fun i j x ↦ by
    have h1 : π i j (F (Y x)) =
        ((e (jacobianMatrix f (ivpFlow α T f ρ₀ x) * variationalMatrix α T f ρ₀ x))
          (EuclideanSpace.single j 1)).ofLp i := by
      simp only [π, F, Y, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.apply_apply, mulOpCLM_apply]
      rw [← toEuclideanCLM_jacobianMatrix, map_mul]; rfl
    rw [h1, Matrix.ofLp_toEuclideanCLM,
      show (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 from rfl,
      Matrix.mulVec_single_one]; rfl
  have hπ_deriv : ∀ (i j : Fin m) (x : ℝ), x ∈ Ioo 0 T →
      deriv (fun z ↦
        (jacobianMatrix f (ivpFlow α T f ρ₀ z) * variationalMatrix α T f ρ₀ z) i j) x =
        π i j (deriv (fun z ↦ F (Y z)) x) := fun i j x hx ↦
    (((π i j).hasFDerivAt.comp_hasDerivAt x
      (hFY_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_apply]; exact hentry i j z)).deriv
  refine isCaputoVariationalSolution_variationalMatrix hα0 hα1 hT hsol hU himg hf1
    (fun i j ↦ ((π i j).differentiable.comp_differentiableOn hFY_diff).congr
      fun x _ ↦ by dsimp only [Function.comp_apply]; exact hentry i j x)
    (fun i j ↦ ((π i j).continuous.comp_continuousOn hFY_dcont).congr
      fun x hx ↦ by dsimp only [Function.comp_apply]; exact hπ_deriv i j x hx)
    fun i j ↦ ((π i j).integrable_comp hFY_dint).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (hπ_deriv i j x hx).symm

/-! ### Smooth Initial-Value Dependence and Variational Perturbation -/

private lemma contDiffOn_eval_rlVolterraInverse {P F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {n : ℕ∞} {V : Set P}
    {κ : P → C(Icc 0 T, F →L[ℝ] F)} (hκ : ContDiffOn ℝ (n : ℕ∞ω) κ V)
    (g : C(Icc 0 T, F)) (t : Icc 0 T) :
    ContDiffOn ℝ (n : ℕ∞ω)
      (fun p ↦ (ContinuousLinearMap.id ℝ C(Icc 0 T, F) -
        rlVolterraOpCLM α T hα hT (κ p)).inverse g t) V :=
  (((ContinuousMap.evalCLM ℝ t : C(Icc 0 T, F) →L[ℝ] F).contDiff
    (n := (n : ℕ∞ω))).comp_contDiffOn
    (((contDiff_rlVolterraInverse (F := F) hα hT).of_le
      (by exact_mod_cast (le_top : n ≤ ⊤))).comp_contDiffOn
      (hκ.prodMk (contDiffOn_const (c := g))))).congr fun _ _ ↦ by simp

private lemma contDiffOn_eval_rlVolterraInverse_mkD.{u} {P E F : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) {n : ℕ∞} {U : Set E} {V : Set P}
    {g : E → F →L[ℝ] F} {ψ : P → C(Icc 0 T, E)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ (n : ℕ∞ω) g U)
    (hψ : ∀ p ∈ V, ContDiffAt ℝ (n : ℕ∞ω) ψ p ∧ ∀ s : Icc 0 T, ψ p s ∈ U)
    (c : C(Icc 0 T, F)) (t : Icc 0 T) :
    ContDiffOn ℝ (n : ℕ∞ω)
      (fun p ↦ (ContinuousLinearMap.id ℝ C(Icc 0 T, F) -
        rlVolterraOpCLM α T hα hT
          (ContinuousMap.mkD (fun s : Icc 0 T ↦ g (ψ p s)) 0)).inverse c t) V := by
  have hκ : ContDiffOn ℝ (n : ℕ∞ω)
      (fun p ↦ ContinuousMap.mkD (fun s : Icc 0 T ↦ g (ψ p s)) 0) V := fun p₀ hp₀ ↦
    ((ContinuousMap.contDiffAt_mkD_comp n hU hg (hψ p₀ hp₀).2 0).comp p₀
      (hψ p₀ hp₀).1).contDiffWithinAt
  exact contDiffOn_eval_rlVolterraInverse hα hT hκ c t

private lemma rlVolterraInverse_const_one_eq_variationalMatrix {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hU : IsOpen U) (hf1 : ContDiffOn ℝ 1 f U)
    {ρ : EuclideanSpace ℝ (Fin m)} {u : C(Icc 0 T, EuclideanSpace ℝ (Fin m))}
    (huU : ∀ s : Icc 0 T, u s ∈ U)
    (hflow : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), ivpFlow α T f ρ t = u ⟨t, ht⟩)
    (hJ_cont : ContinuousOn (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ x)) (Icc 0 T))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ t) =
      (ContinuousLinearMap.id ℝ
          C(Icc 0 T, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) -
        rlVolterraOpCLM α T hα0 hT
          (ContinuousMap.mkD
            (fun s : Icc 0 T ↦ mulOpCLM (EuclideanSpace ℝ (Fin m)) (fderiv ℝ f (u s))) 0)).inverse
        (ContinuousMap.const (Icc 0 T) 1) ⟨t, ht⟩ := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let κ : C(Icc 0 T, (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousMap.mkD (fun s : Icc 0 T ↦ mulOpCLM E (fderiv ℝ f (u s))) 0
  have hκ_eq : ∀ s : Icc 0 T, κ s = mulOpCLM E (fderiv ℝ f (ivpFlow α T f ρ s.1)) := fun s ↦ by
    have hc : Continuous (fun s : Icc 0 T ↦ mulOpCLM E (fderiv ℝ f (u s))) :=
      (mulOpCLM E).continuous.comp
        ((hf1.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp_continuous
          u.continuous huU)
    rw [ContinuousMap.mkD_apply_of_continuous hc, hflow s.1 s.2]
  obtain ⟨hΦ_cont, heΦ_eq⟩ := toEuclideanCLM_variationalMatrix_eq hα0 hT hJ_cont
  let Ψ₂ : C(Icc 0 T, E →L[ℝ] E) := ⟨fun s ↦ e (variationalMatrix α T f ρ s.1),
    Matrix.continuous_toEuclideanCLM.comp
      (hΦ_cont.comp_continuous continuous_subtype_val Subtype.prop)⟩
  have hΨ₂_fp : (ContinuousLinearMap.id ℝ C(Icc 0 T, E →L[ℝ] E) -
      rlVolterraOpCLM α T hα0 hT κ) Ψ₂ = ContinuousMap.const (Icc 0 T) 1 := by
    apply ContinuousMap.ext; rintro ⟨s, hs⟩
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, rlVolterraOpCLM_apply]
    change e (variationalMatrix α T f ρ s) - _ = 1
    have hcongr : riemannLiouvilleIntegral α 0
        (fun x ↦ κ (Set.projIcc 0 T hT x) (Ψ₂ (Set.projIcc 0 T hT x))) s =
        riemannLiouvilleIntegral α 0
          (fun x ↦ fderiv ℝ f (ivpFlow α T f ρ x) ∘L e (variationalMatrix α T f ρ x)) s :=
      riemannLiouvilleIntegral_congr fun x hx ↦ by
        have hx_mem : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans hs.2⟩
        rw [Set.projIcc_of_mem hT hx_mem, hκ_eq ⟨x, hx_mem⟩, mulOpCLM_apply]; rfl
    dsimp only [e] at hcongr ⊢; rw [hcongr, heΦ_eq s hs, add_sub_cancel_right]
  exact ContinuousMap.congr_fun
    ((isInvertible_id_sub_rlVolterraOpCLM hα0 hT κ).inverse_apply_eq.mpr hΨ₂_fp.symm).symm ⟨t, ht⟩

private lemma hasFDerivAt_ivpFlow_of_implicit {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U V : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hU : IsOpen U) (hV : IsOpen V) (hf1 : ContDiffOn ℝ 1 f U)
    {ψ : EuclideanSpace ℝ (Fin m) → C(Icc 0 T, EuclideanSpace ℝ (Fin m))}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} (hρ₀ : ρ₀ ∈ V) (hψ_diff : DifferentiableAt ℝ ψ ρ₀)
    (hU_ρ₀ : ∀ s : Icc 0 T, ψ ρ₀ s ∈ U)
    (hF_zero_V : ∀ ρ ∈ V, ψ ρ - constCLM (Icc 0 T) (EuclideanSpace ℝ (Fin m)) ρ -
      rlIntegralCLM α T hα0 hT (ContinuousMap.mkD (fun s ↦ f (ψ ρ s)) 0) = 0)
    (hFlow_at : ∀ ρ ∈ V, ∀ (t : ℝ) (ht : t ∈ Icc 0 T), ivpFlow α T f ρ t = ψ ρ ⟨t, ht⟩)
    (hJ_cont : ContinuousOn (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ₀ x)) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (fun ρ ↦ ivpFlow α T f ρ t)
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ₀ t)) ρ₀ := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let K₀ : C(Icc 0 T, E →L[ℝ] E) := ⟨fun s ↦ fderiv ℝ f (ψ ρ₀ s),
    (hf1.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp_continuous
      (ψ ρ₀).continuous hU_ρ₀⟩
  let Dψ : E →L[ℝ] C(Icc 0 T, E) := fderiv ℝ ψ ρ₀
  have hDψ_eq : Dψ - constCLM (Icc 0 T) E - (rlVolterraOpCLM α T hα0 hT K₀).comp Dψ = 0 :=
    ((hψ_diff.hasFDerivAt.sub (constCLM (Icc 0 T) E).hasFDerivAt).sub
      ((hasFDerivAt_rlIntegral_mkD hα0 hT hU hf1 hU_ρ₀).comp ρ₀ hψ_diff.hasFDerivAt)).unique
      ((hasFDerivAt_const (0 : C(Icc 0 T, E)) ρ₀).congr_of_eventuallyEq <| by
        filter_upwards [hV.mem_nhds hρ₀] with ρ hρ using hF_zero_V ρ hρ)
  obtain ⟨hΦ_cont, heΦ_eq⟩ := toEuclideanCLM_variationalMatrix_eq hα0 hT hJ_cont
  have hDψ_val : ∀ v : E, Dψ v ⟨t, ht⟩ = e (variationalMatrix α T f ρ₀ t) v := fun v ↦ by
    have h1 : (ContinuousLinearMap.id ℝ C(Icc 0 T, E) - rlVolterraOpCLM α T hα0 hT K₀) (Dψ v) =
        constCLM (Icc 0 T) E v := by
      have hv := DFunLike.congr_fun hDψ_eq v
      simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply] at hv
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      exact sub_eq_zero.mp (by rw [← hv]; abel)
    let zv : C(Icc 0 T, E) := ⟨fun s ↦ e (variationalMatrix α T f ρ₀ s.1) v,
      ((ContinuousLinearMap.apply ℝ E v).continuous.comp Matrix.continuous_toEuclideanCLM).comp
        (hΦ_cont.comp_continuous continuous_subtype_val Subtype.prop)⟩
    have h2 : (ContinuousLinearMap.id ℝ C(Icc 0 T, E) - rlVolterraOpCLM α T hα0 hT K₀) zv =
        constCLM (Icc 0 T) E v := by
      apply ContinuousMap.ext; rintro ⟨s, hs⟩
      simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousMap.sub_apply,
        constCLM_apply, rlVolterraOpCLM_apply]
      have hprod_cont : ContinuousOn
          (fun x ↦ fderiv ℝ f (ivpFlow α T f ρ₀ x) ∘L e (variationalMatrix α T f ρ₀ x))
          (Icc 0 s) :=
        (Matrix.continuous_toEuclideanCLM.continuousOn.comp
          ((hJ_cont.mono (Icc_subset_Icc_right hs.2)).mul
            (hΦ_cont.mono (Icc_subset_Icc_right hs.2)))
          (mapsTo_image _ _)).congr fun x _ ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply]
          rw [map_mul, toEuclideanCLM_jacobianMatrix, ContinuousLinearMap.mul_def]
      have happ_int : (riemannLiouvilleIntegral α 0
          (fun x ↦ fderiv ℝ f (ivpFlow α T f ρ₀ x) ∘L e (variationalMatrix α T f ρ₀ x)) s) v =
          riemannLiouvilleIntegral α 0
            (fun x ↦ K₀ (Set.projIcc 0 T hT x) (zv (Set.projIcc 0 T hT x))) s := by
        change ContinuousLinearMap.apply ℝ E v (riemannLiouvilleIntegral α 0 _ s) = _
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
          ← (ContinuousLinearMap.apply ℝ E v).integral_comp_comm
            (riemannLiouvilleIntegrable_iff.mp
              (ContinuousOn.riemannLiouvilleIntegrable hα0 hprod_cont))]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hx_mem : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans hs.2⟩
        simp only [map_smul, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
          Set.projIcc_of_mem hT hx_mem, K₀, zv, hFlow_at ρ₀ hρ₀ x hx_mem]
        rfl
      have hs_orig := congr_arg (fun M ↦ M v) (heΦ_eq s hs)
      simp only [add_apply, one_apply_eq_self] at hs_orig
      change e (variationalMatrix α T f ρ₀ s) v - _ = v
      rw [← happ_int, hs_orig, add_sub_cancel_right]
    exact ContinuousMap.congr_fun
      ((isInvertible_id_sub_rlVolterraOpCLM hα0 hT K₀).injective (h1.trans h2.symm)) ⟨t, ht⟩
  have hev_fderiv : HasFDerivAt (fun ρ ↦ ψ ρ ⟨t, ht⟩)
      ((ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Icc 0 T)).comp Dψ) ρ₀ :=
    ((ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Icc 0 T)).hasFDerivAt.comp ρ₀
      hψ_diff.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hclm : (ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Icc 0 T)).comp Dψ =
      e (variationalMatrix α T f ρ₀ t) := by ext v; simp [hDψ_val v]
  rw [hclm] at hev_fderiv
  exact hev_fderiv.congr_of_eventuallyEq <| by
    filter_upwards [hV.mem_nhds hρ₀] with ρ hρ using hFlow_at ρ hρ t ht

/-- Local existence, uniqueness, $C^n$ initial-value smoothness, and variational perturbation
identity $\frac{\partial}{\partial \rho_0} y(t, \rho_0) = \Phi(t, \rho_0)$ in an open
neighborhood $V$ of a reference initial value $\rho^*$. -/
theorem exists_nhds_volterraFlow_and_hasFDerivAt {m : ℕ} {α T : ℝ} {n : ℕ∞}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hn : 1 ≤ n)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U)
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f U) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ ρStar ∈ V ∧
      EqOn (ivpFlow α T f ρStar) yStar (Icc 0 T) ∧
      ContDiffOn ℝ (n : ℕ∞ω) (fun ρ ↦ ivpFlow α T f ρ T) V ∧
      ContinuousOn (fun ρ ↦ variationalMatrix α T f ρ T) V ∧
      (2 ≤ n → ContDiffOn ℝ 1
        (fun ρ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ T)) V) ∧
      ∀ ρ₀ ∈ V,
        ivpFlow α T f ρ₀ '' Icc 0 T ⊆ U ∧
        IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
        IsVolterraVariationalSolution α T f (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) ∧
        ∀ t ∈ Icc 0 T,
          HasFDerivAt (fun ρ ↦ ivpFlow α T f ρ t)
            (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ₀ t)) ρ₀ := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast hn)
  have pn : (n : ℕ∞ω) ≠ 0 := fun h0 ↦ by
    have hn0 : n = 0 := by exact_mod_cast h0
    simp [hn0] at hn
  rcases isVolterraIVPSolution_iff.mp hyStar with ⟨hyStar_cont, hyStar_eq⟩
  let uStar : C(Icc 0 T, E) := ⟨fun s ↦ yStar s.1,
    hyStar_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  have huStarU : ∀ s : Icc 0 T, uStar s ∈ U := fun s ↦ hyStarU ⟨s.1, s.2, rfl⟩
  let Θ : C(Icc 0 T, E) → C(Icc 0 T, E) := fun u ↦ ContinuousMap.mkD (fun s ↦ f (u s)) 0
  let F_imp : E × C(Icc 0 T, E) → C(Icc 0 T, E) := fun p ↦
    p.2 - constCLM (Icc 0 T) E p.1 - rlIntegralCLM α T hα0 hT.le (Θ p.2)
  have hF_loc : ∀ (ρ : E) (u : C(Icc 0 T, E)), (∀ s : Icc 0 T, u s ∈ U) →
      ContDiffAt ℝ (n : ℕ∞ω) F_imp (ρ, u) ∧
        (fderiv ℝ F_imp (ρ, u) ∘L .inr ℝ E C(Icc 0 T, E)).IsInvertible := fun ρ u huU ↦ by
    have h1 : ContDiffAt ℝ (n : ℕ∞ω)
        (fun p : E × C(Icc 0 T, E) ↦ constCLM (Icc 0 T) E p.1) (ρ, u) :=
      (constCLM (Icc 0 T) E).contDiff.contDiffAt.comp _ contDiffAt_fst
    have h2 : ContDiffAt ℝ (n : ℕ∞ω)
        (fun p : E × C(Icc 0 T, E) ↦ rlIntegralCLM α T hα0 hT.le (Θ p.2)) (ρ, u) :=
      (rlIntegralCLM (F := E) α T hα0 hT.le).contDiff.contDiffAt.comp _
        ((ContinuousMap.contDiffAt_mkD_comp n hU hf huU 0).comp (ρ, u) contDiffAt_snd)
    have hF_d : ContDiffAt ℝ (n : ℕ∞ω) F_imp (ρ, u) := (contDiffAt_snd.sub h1).sub h2
    let Ku : C(Icc 0 T, E →L[ℝ] E) := ⟨fun s ↦ fderiv ℝ f (u s),
      (hf1.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp_continuous u.continuous huU⟩
    have hcomp : HasFDerivAt (fun w ↦ F_imp (ρ, w))
        (fderiv ℝ F_imp (ρ, u) ∘L .inr ℝ E C(Icc 0 T, E)) u :=
      (hF_d.differentiableAt pn).hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) ρ u)
    have hdf : fderiv ℝ F_imp (ρ, u) ∘L .inr ℝ E C(Icc 0 T, E) =
        ContinuousLinearMap.id ℝ C(Icc 0 T, E) - rlVolterraOpCLM α T hα0 hT.le Ku :=
      hcomp.unique (((hasFDerivAt_id (𝕜 := ℝ) u).sub_const (constCLM (Icc 0 T) E ρ)).sub
        (hasFDerivAt_rlIntegral_mkD hα0 hT.le hU hf1 huU))
    exact ⟨hF_d, hdf ▸ isInvertible_id_sub_rlVolterraOpCLM hα0 hT.le Ku⟩
  obtain ⟨hF_diff, hinv_Star⟩ := hF_loc ρStar uStar huStarU
  have hF_zero : F_imp (ρStar, uStar) = 0 := by
    apply ContinuousMap.ext; rintro ⟨t, ht⟩
    simp only [F_imp, ContinuousMap.sub_apply, ContinuousMap.zero_apply, constCLM_apply,
      rlIntegralCLM_apply]
    have hΘ_uStar : ∀ s : Icc 0 T, Θ uStar s = f (uStar s) := fun s ↦
      ContinuousMap.mkD_apply_of_continuous
        (hf1.continuousOn.comp_continuous uStar.continuous huStarU)
    have hcongr : riemannLiouvilleIntegral α 0 (fun x ↦ Θ uStar (Set.projIcc 0 T hT.le x)) t =
        riemannLiouvilleIntegral α 0 (fun x ↦ f (yStar x)) t :=
      riemannLiouvilleIntegral_congr fun x hx ↦ by
        rw [hΘ_uStar _, Set.projIcc_of_mem hT.le ⟨hx.1.le, hx.2.le.trans ht.2⟩]; rfl
    change yStar t - ρStar - _ = 0; rw [hcongr, hyStar_eq t ht]; abel
  let ψ : E → C(Icc 0 T, E) := hF_diff.implicitFunction pn hinv_Star
  have hψ_self : ψ ρStar = uStar := hF_diff.implicitFunction_apply_self pn hinv_Star
  have hψ_smooth_at : ContDiffAt ℝ (n : ℕ∞ω) ψ ρStar :=
    hF_diff.contDiffAt_implicitFunction pn hinv_Star
  have hev_nhds : ∀ᶠ ρ in 𝓝 ρStar,
      ContDiffAt ℝ 1 ψ ρ ∧ F_imp (ρ, ψ ρ) = 0 ∧ ∀ s : Icc 0 T, ψ ρ s ∈ U := by
    have h1 : ∀ᶠ ρ in 𝓝 ρStar, ContDiffAt ℝ 1 ψ ρ :=
      (hψ_smooth_at.of_le (by exact_mod_cast hn)).eventually (by simp)
    have h2 : ∀ᶠ ρ in 𝓝 ρStar, F_imp (ρ, ψ ρ) = 0 := by
      filter_upwards [hF_diff.eventually_apply_implicitFunction pn hinv_Star] with ρ hρ
      rwa [hF_zero] at hρ
    have hmaps := ContinuousMap.eventually_mapsTo isCompact_univ hU fun s _ ↦ huStarU s
    have h3 : ∀ᶠ ρ in 𝓝 ρStar, ∀ s : Icc 0 T, ψ ρ s ∈ U := by
      filter_upwards [hψ_smooth_at.continuousAt.eventually (hψ_self.symm ▸ hmaps)] with ρ hρ s
      exact hρ (mem_univ s)
    exact h1.and (h2.and h3)
  obtain ⟨V, hV_sub, hV_open, hρStarV⟩ := _root_.eventually_nhds_iff.mp hev_nhds
  have hψ_cn : ∀ ρ₀ ∈ V, ContDiffAt ℝ (n : ℕ∞ω) ψ ρ₀ := fun ρ₀ hρ₀ ↦ by
    obtain ⟨hψ_c1, hF_ρ₀, hU_ρ₀⟩ := hV_sub ρ₀ hρ₀
    obtain ⟨hF_d₀, hinv₀⟩ := hF_loc ρ₀ (ψ ρ₀) hU_ρ₀
    refine (hF_d₀.contDiffAt_implicitFunction pn hinv₀).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk hψ_c1.continuousAt).eventually
      (hF_d₀.eventually_apply_eq_iff_implicitFunction pn hinv₀),
      hV_open.mem_nhds hρ₀] with ρ hiff hρ
    exact (hiff.mp ((hV_sub ρ hρ).2.1.trans hF_ρ₀.symm)).symm
  have hψ_sol : ∀ ρ ∈ V, IsVolterraIVPSolution α T f ρ (fun t ↦ ψ ρ (Set.projIcc 0 T hT.le t)) ∧
      EqOn (ivpFlow α T f ρ) (fun t ↦ ψ ρ (Set.projIcc 0 T hT.le t)) (Icc 0 T) := fun ρ hρ ↦ by
    obtain ⟨_, hFρ, hUρ⟩ := hV_sub ρ hρ
    have hΘρ : ∀ s : Icc 0 T, Θ (ψ ρ) s = f (ψ ρ s) := fun s ↦
      ContinuousMap.mkD_apply_of_continuous
        (hf1.continuousOn.comp_continuous (ψ ρ).continuous hUρ)
    have hsol : IsVolterraIVPSolution α T f ρ (fun t ↦ ψ ρ (Set.projIcc 0 T hT.le t)) := by
      rw [isVolterraIVPSolution_iff]
      refine ⟨((ψ ρ).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn,
        fun t ht ↦ ?_⟩
      have hpt := ContinuousMap.congr_fun hFρ ⟨t, ht⟩
      simp only [F_imp, ContinuousMap.sub_apply, ContinuousMap.zero_apply, constCLM_apply,
        rlIntegralCLM_apply] at hpt
      rw [Set.projIcc_of_mem hT.le ht, sub_eq_iff_eq_add.mp (sub_eq_zero.mp hpt), add_comm]
      congr 1; exact riemannLiouvilleIntegral_congr fun x hx ↦ by
        rw [hΘρ _, Set.projIcc_of_mem hT.le ⟨hx.1.le, hx.2.le.trans ht.2⟩]
    have himg : (fun t ↦ ψ ρ (Set.projIcc 0 T hT.le t)) '' Icc 0 T ⊆ U := by
      rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [Set.projIcc_of_mem hT.le ht]; exact hUρ ⟨t, ht⟩
    obtain ⟨hy_diff, _, hy_dint, hcap⟩ :=
      isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn hα0 hα1 hT.le hsol hU himg hf1
    have hsol_cap := isVolterraIVPSolution_of_isCaputoIVPSolution hα0 hα1 hcap hy_diff hy_dint
    have hivp := isVolterraIVPSolution_ivpFlow_of_exists ⟨_, hsol_cap⟩
    exact ⟨hsol_cap,
      (volterraIVPSolution_unique_of_contDiffOn hα0 hT.le hsol_cap hivp hU himg hf1).symm⟩
  have hFlow_at : ∀ ρ ∈ V, ∀ (t : ℝ) (ht : t ∈ Icc 0 T), ivpFlow α T f ρ t = ψ ρ ⟨t, ht⟩ :=
    fun ρ hρ t ht ↦ ((hψ_sol ρ hρ).2 ht).trans (by dsimp only; rw [Set.projIcc_of_mem hT.le ht])
  have hStar_eq : EqOn (ivpFlow α T f ρStar) yStar (Icc 0 T) := fun t ht ↦ by
    rw [hFlow_at ρStar hρStarV t ht, hψ_self]; rfl
  let T_pt : Icc 0 T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  have hFlowT_smooth : ContDiffOn ℝ (n : ℕ∞ω) (fun ρ ↦ ivpFlow α T f ρ T) V :=
    (((ContinuousMap.evalCLM ℝ T_pt : C(Icc 0 T, E) →L[ℝ] E).contDiff
      (n := (n : ℕ∞ω))).comp_contDiffOn (fun ρ hρ ↦ (hψ_cn ρ hρ).contDiffWithinAt)).congr
      fun ρ hρ ↦ by simp [hFlow_at ρ hρ T ⟨hT.le, le_rfl⟩, T_pt]
  have hJ_cont_at : ∀ ρ ∈ V,
      ContinuousOn (fun x ↦ jacobianMatrix f (ivpFlow α T f ρ x)) (Icc 0 T) := fun ρ hρ ↦
    continuousOn_jacobianMatrix_comp hU hf1
      (((ψ ρ).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn.congr fun t ht ↦ by
        dsimp only [Function.comp_apply]; rw [hFlow_at ρ hρ t ht, Set.projIcc_of_mem hT.le ht])
      fun x hx ↦ by rw [hFlow_at ρ hρ x hx]; exact (hV_sub ρ hρ).2.2 ⟨x, hx⟩
  have hΦT_cont : ContinuousOn (fun ρ ↦ variationalMatrix α T f ρ T) V := by
    have hg_c0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) (fun z ↦ mulOpCLM E (fderiv ℝ f z)) U :=
      (contDiff_mulOpCLM (F := E) 0).comp_contDiffOn (hf1.fderiv_of_isOpen hU (m := 0) (by simp))
    have heΦ_cont := contDiffOn_zero.mp (contDiffOn_eval_rlVolterraInverse_mkD
      (F := E →L[ℝ] E) (n := 0) hα0 hT.le hU hg_c0
      (fun ρ hρ ↦ ⟨(hV_sub ρ hρ).1.of_le zero_le, (hV_sub ρ hρ).2.2⟩)
      (ContinuousMap.const (Icc 0 T) (1 : E →L[ℝ] E)) T_pt)
    exact (Matrix.continuous_toEuclideanCLM_symm (ι := Fin m) (𝕜 := ℝ)
      |>.comp_continuousOn heΦ_cont).congr fun ρ hρ ↦ by
      dsimp only [Function.comp_apply]
      rw [← rlVolterraInverse_const_one_eq_variationalMatrix hα0 hT.le hU hf1
        (hV_sub ρ hρ).2.2 (hFlow_at ρ hρ) (hJ_cont_at ρ hρ) T ⟨hT.le, le_rfl⟩, e.symm_apply_apply]
  have hΦT_c1 : 2 ≤ n → ContDiffOn ℝ 1 (fun ρ ↦ e (variationalMatrix α T f ρ T)) V := fun hn2 ↦ by
    have hf2 : ContDiffOn ℝ ((2 : ℕ∞) : ℕ∞ω) f U := hf.of_le (by exact_mod_cast hn2)
    have hg_c1 : ContDiffOn ℝ ((1 : ℕ∞) : ℕ∞ω) (fun z ↦ mulOpCLM E (fderiv ℝ f z)) U :=
      (contDiff_mulOpCLM (F := E) 1).comp_contDiffOn
        (hf2.fderiv_of_isOpen hU (m := 1) (by norm_num))
    exact (contDiffOn_eval_rlVolterraInverse_mkD (F := E →L[ℝ] E) (n := 1) hα0 hT.le hU hg_c1
      (fun ρ hρ ↦ ⟨(hV_sub ρ hρ).1, (hV_sub ρ hρ).2.2⟩)
      (ContinuousMap.const (Icc 0 T) (1 : E →L[ℝ] E)) T_pt).congr fun ρ hρ ↦
      rlVolterraInverse_const_one_eq_variationalMatrix hα0 hT.le hU hf1
        (hV_sub ρ hρ).2.2 (hFlow_at ρ hρ) (hJ_cont_at ρ hρ) T ⟨hT.le, le_rfl⟩
  refine ⟨V, hV_open, hρStarV, hStar_eq, hFlowT_smooth, hΦT_cont, hΦT_c1, fun ρ₀ hρ₀ ↦ ?_⟩
  obtain ⟨hψ_c1_ρ₀, _, hU_ρ₀⟩ := hV_sub ρ₀ hρ₀
  have himg_ρ₀ : ivpFlow α T f ρ₀ '' Icc 0 T ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; rw [hFlow_at ρ₀ hρ₀ t ht]; exact hU_ρ₀ ⟨t, ht⟩
  have hvar_ρ₀ : IsVolterraVariationalSolution α T f
      (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) := by
    rw [isVolterraVariationalSolution_iff, variationalMatrix_def]
    exact isLinearVolterraVariationalSolution_iff.mp
      (existsUnique_linearVolterraVariationalSolution hα0 hT.le (hJ_cont_at ρ₀ hρ₀)).1
  exact ⟨himg_ρ₀, isVolterraIVPSolution_ivpFlow_of_exists ⟨_, (hψ_sol ρ₀ hρ₀).1⟩, hvar_ρ₀,
    fun t ht ↦ hasFDerivAt_ivpFlow_of_implicit hα0 hT.le hU hV_open hf1 hρ₀
      (hψ_c1_ρ₀.differentiableAt one_ne_zero) hU_ρ₀
      (fun ρ hρ ↦ (hV_sub ρ hρ).2.1) hFlow_at (hJ_cont_at ρ₀ hρ₀) ht⟩

/-! ### Persistence of Terminal Variational Nonsingularity -/

/-- Persistence of terminal variational nonsingularity on a closed ball: if $y^*$ solves the
Volterra IVP at $\rho^*$ inside an open $C^1$ domain $U$ of $f$ and
$\det(\Phi(T, \rho^*)) \neq 0$, then there exists $\delta > 0$ such that
$\|\rho^* - \rho\| \le \delta \implies \det(\Phi(T, \rho)) \neq 0$. -/
theorem exists_closedBall_variationalMatrix_det_ne_zero {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hyStar : IsVolterraIVPSolution α T f ρStar yStar)
    (hU : IsOpen U) (hyStarU : yStar '' Icc 0 T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hdet : (variationalMatrix α T f ρStar T).det ≠ 0) :
    ∃ δ > 0, ∀ ρ, ‖ρStar - ρ‖ ≤ δ → (variationalMatrix α T f ρ T).det ≠ 0 := by
  obtain ⟨V, hV_open, hρStarV, -, -, hΦT_cont, -, -⟩ :=
    exists_nhds_volterraFlow_and_hasFDerivAt (n := 1) hα0 hα1 hT le_rfl hyStar hU hyStarU hf
  have hev : ∀ᶠ ρ in 𝓝 ρStar, (variationalMatrix α T f ρ T).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp
      (hΦT_cont.continuousAt (hV_open.mem_nhds hρStarV))).eventually_ne hdet
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r / 2, half_pos hr_pos, fun ρ hρ ↦ hr ?_⟩
  rw [dist_eq_norm, norm_sub_rev]; exact hρ.trans_lt (half_lt_self hr_pos)

end Papers.arxiv_2312_08516
