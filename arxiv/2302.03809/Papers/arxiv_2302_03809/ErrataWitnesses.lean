
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03809.PositiveCurvatureSharpness
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Joint Non-Vacuity & Compiled-Source Discrepancy Disproof Witnesses

This module proves:
1. `joint_nonvacuity_introThmB` and `joint_nonvacuity_introThmB_large_pos`: explicit
   intended-domain witnesses verifying that all hypotheses of the unconditional `introThmB` hold
   simultaneously both for negative-to-positive curvature brackets $k_0 = -\alpha^2 < 0 < 1/4 = k_1$
   and in the large positive curvature regime $k_0 = k_1 = 4 > 2^{2/3}$.
2. Explicit Lean 4 disproof witnesses (`errata_*`) for the ten compiled-source discrepancies
   documented in `README.md#formalization-notes`, plus a unit-circle sanity check
   (`errata_introThmA_needs_convexity`).
-/

namespace Papers.arxiv_2302_03809

open Set

public section

/-- **Joint intended-domain non-vacuity witness ($k_0 < 0 < k_1$):**
Demonstrates that all hypotheses of the unconditional main theorem `introThmB` are jointly
satisfied on a genuine curved arc (`hyperbolaSharpCurve` on $[0, 3L]$) with non-degenerate
curvature brackets $k_0 = -\alpha^2 < 0 < 1/4 = k_1$. -/
theorem joint_nonvacuity_introThmB :
    let k₀ := -(hyperbolaSharpAlpha ^ 2)
    let k₁ := (1 / 4 : ℝ)
    k₀ ≤ k₁ ∧
    k₁ ≤ (Real.pi / (2 * introThmBLength k₀)) ^ 2 ∧
    ∃ a b : ℝ,
      a ≤ b ∧
      IsAffineUnitSpeedOn hyperbolaSharpCurve (Icc a b) ∧
      ContDiffOn ℝ 4 hyperbolaSharpCurve (Icc a b) ∧
      (∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn hyperbolaSharpCurve (Icc a b) s) ∧
      (∀ s ∈ Icc a b, affineCurvatureOn hyperbolaSharpCurve (Icc a b) s ≤ k₁) ∧
      (hyperbolaSharpCurve '' Icc a b ∩ PlaneLattice.std.carrier).Finite := by
  obtain ⟨hunit, hcurv, _, _, _, _, _⟩ := hyperbolaSharpCurve_unit_curv_and_fibonacci
  have hL_pos := hyperbolaSharpL_pos
  set k₀ := -(hyperbolaSharpAlpha ^ 2)
  set k₁ := (1 / 4 : ℝ)
  have hk₀_neg : k₀ < 0 := neg_lt_zero.2 (pow_pos hyperbolaSharpAlpha_pos 2)
  have hk₀₁ : k₀ ≤ k₁ :=
    show -(hyperbolaSharpAlpha ^ 2) ≤ 1 / 4 by linarith [sq_nonneg hyperbolaSharpAlpha]
  have hw₀ : ((1 : ℝ) / 2) ∈ modelHomotheticIntervalJ k₀ := by
    rw [modelHomotheticIntervalJ_def, ite_eq_left hk₀_neg.le, mem_Ici]
    norm_num
  have hL₀_eq : introThmBLength k₀ = (invModelHomotheticArea k₀ ⟨(1 : ℝ) / 2, hw₀⟩ : ℝ) :=
    introThmBLength_of_mem hw₀
  have hab : (0 : ℝ) ≤ 3 * hyperbolaSharpL := by positivity
  have hsub : Icc 0 (3 * hyperbolaSharpL) ⊆ univ := subset_univ _
  have hud := uniqueDiffOn_Icc (by positivity : (0 : ℝ) < 3 * hyperbolaSharpL)
  have hcurv_icc : ∀ s ∈ Icc 0 (3 * hyperbolaSharpL),
      affineCurvatureOn hyperbolaSharpCurve (Icc 0 (3 * hyperbolaSharpL)) s = k₀ := fun s hs ↦ by
    have h4 : ContDiffOn ℝ 4 hyperbolaSharpCurve univ :=
      (hyperbolaSharpCurve_contDiff.of_le (by norm_num)).contDiffOn
    have hcurv_u := hcurv s
    simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin] at hcurv_u ⊢
    rw [iteratedFDerivWithin_subset hsub hud uniqueDiffOn_univ (h4.of_le (by norm_num)) hs,
      iteratedFDerivWithin_subset hsub hud uniqueDiffOn_univ (h4.of_le (by norm_num)) hs]
    exact hcurv_u
  have hL₀_lt : introThmBLength k₀ < 5 / 2 := by
    rw [hL₀_eq]
    have hF_ge : (1 : ℝ) / 2 < modelHomotheticArea k₀ (5 / 2) := by
      have hge := modelHomotheticArea_ge_cube_sixteenth (k := k₀) (s := 5 / 2)
        hk₀_neg.le (by norm_num)
      linarith
    have h52_in : ((5 : ℝ) / 2) ∈ modelHomotheticIntervalI k₀ := by
      rw [modelHomotheticIntervalI_def, ite_eq_left hk₀_neg.le, mem_Ici]
      norm_num
    by_contra! hge
    have hmono := (strictMonoOn_modelHomotheticArea k₀).monotoneOn
      h52_in (invModelHomotheticArea k₀ ⟨(1 : ℝ) / 2, hw₀⟩).2 hge
    rw [homeomorph_modelHomotheticArea_symm_apply] at hmono
    linarith
  have hL₀_pos : 0 < introThmBLength k₀ := introThmBLength_pos k₀
  have hk₁_len : k₁ ≤ (Real.pi / (2 * introThmBLength k₀)) ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (3 : ℝ) / 5 ≤ Real.pi / (2 * introThmBLength k₀) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    change (1 / 4 : ℝ) ≤ _
    nlinarith
  refine ⟨hk₀₁, hk₁_len, 0, 3 * hyperbolaSharpL, hab,
    hunit.mono hsub hud uniqueDiffOn_univ,
    (hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num)),
    fun s hs ↦ (hcurv_icc s hs).ge,
    fun s hs ↦ (hcurv_icc s hs).le.trans hk₀₁,
    (introThmB hk₁_len hab (hunit.mono hsub hud uniqueDiffOn_univ)
      (hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num))
      (fun s hs ↦ (hcurv_icc s hs).ge)
      (fun s hs ↦ (hcurv_icc s hs).le.trans hk₀₁)).1⟩

/-- **Joint non-vacuity witness for `introThmB` in the $k_0 > 2^{2/3}$ regime:**
At $k_0 = k_1 = 4 > 2^{2/3}$ (where $1/2 \notin J_4$), `introThmBLength 4 = \pi / 4` satisfies
$k_1 \le (\pi / (2 L_4))^2 = 4$, and `circlePosCurv 4` on $[0, \pi / 2]$ satisfies all hypotheses
of `introThmB`, yielding $\#(\mathbb{Z}^2 \cap c([0, \pi/2])) \le 4$. -/
theorem joint_nonvacuity_introThmB_large_pos :
    let k₀ : ℝ := 4
    (2 : ℝ) ^ ((2 : ℝ) / 3) < k₀ ∧
    introThmBLength k₀ = Real.pi / 4 ∧
    k₀ ≤ (Real.pi / (2 * introThmBLength k₀)) ^ 2 ∧
    IsAffineUnitSpeedOn (circlePosCurv k₀) (Icc 0 (Real.pi / 2)) ∧
    (∀ s ∈ Icc 0 (Real.pi / 2),
      affineCurvatureOn (circlePosCurv k₀) (Icc 0 (Real.pi / 2)) s = k₀) ∧
    ((circlePosCurv k₀) '' Icc 0 (Real.pi / 2) ∩ PlaneLattice.std.carrier).ncard ≤
      2 * ⌊(Real.pi / 2 - 0) / (2 * introThmBLength k₀)⌋₊ + 2 := by
  intro k₀
  have hk₀_gt : (2 : ℝ) ^ ((2 : ℝ) / 3) < k₀ := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    dsimp only [k₀]
    rw [h4]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hsq4 : Real.sqrt k₀ = 2 := by
    dsimp only [k₀]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL4 : introThmBLength k₀ = Real.pi / 4 := by
    rw [introThmBLength_of_gt hk₀_gt, hsq4]
    ring
  have hk_len : k₀ ≤ (Real.pi / (2 * introThmBLength k₀)) ^ 2 :=
    le_sq_pi_div_two_mul_introThmBLength k₀
  obtain ⟨hcd, hunit_u, hcurv_u, _⟩ := circlePosCurv_unit_curv (by norm_num : (0 : ℝ) < k₀)
  have hab_lt : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsub : Icc 0 (Real.pi / 2) ⊆ univ := subset_univ _
  have hud := uniqueDiffOn_Icc hab_lt
  have hunit_icc : IsAffineUnitSpeedOn (circlePosCurv k₀) (Icc 0 (Real.pi / 2)) :=
    hunit_u.mono hsub hud uniqueDiffOn_univ
  have hc4_icc : ContDiffOn ℝ 4 (circlePosCurv k₀) (Icc 0 (Real.pi / 2)) :=
    (hcd.of_le le_top).contDiffOn
  have hcurv_icc : ∀ s ∈ Icc 0 (Real.pi / 2),
      affineCurvatureOn (circlePosCurv k₀) (Icc 0 (Real.pi / 2)) s = k₀ := fun s hs ↦ by
    have h4u : ContDiffOn ℝ 4 (circlePosCurv k₀) univ := (hcd.of_le le_top).contDiffOn
    have hu := hcurv_u s
    simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin] at hu ⊢
    rw [iteratedFDerivWithin_subset hsub hud uniqueDiffOn_univ (h4u.of_le (by norm_num)) hs,
      iteratedFDerivWithin_subset hsub hud uniqueDiffOn_univ (h4u.of_le (by norm_num)) hs]
    exact hu
  have hthm := introThmB hk_len hab_lt.le hunit_icc hc4_icc
    (fun s hs ↦ (hcurv_icc s hs).ge) (fun s hs ↦ (hcurv_icc s hs).le)
  exact ⟨hk₀_gt, hL4, hk_len, hunit_icc, hcurv_icc, hthm.2⟩

/-- **Sanity check for Introduction Theorem A (`\label{introthmA}`):**
For the unit circle $c(s) = (\cos s, \sin s)$ ($\varkappa \equiv 1 \ge 0 = k_0$), at $s = 2\pi$
we have $A_{c, 0, c(0)}(2\pi) = \pi < 2\pi^3 / 3 = \overline{A}_0(2\pi)$, consistent with
Theorem A's $\varkappa \ge k_0 \implies A \le \overline{A}_{k_0}$ comparison. -/
theorem errata_introThmA_needs_convexity :
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    sectorAreaOn c (Icc 0 (2 * Real.pi)) 0 (c 0) (2 * Real.pi) = Real.pi ∧
    sectorAreaModel 0 (2 * Real.pi) = 2 * Real.pi ^ 3 / 3 ∧
    sectorAreaOn c (Icc 0 (2 * Real.pi)) 0 (c 0) (2 * Real.pi) <
      sectorAreaModel 0 (2 * Real.pi) := by
  intro c
  have hud := uniqueDiffOn_Icc (by positivity : (0 : ℝ) < 2 * Real.pi)
  let projCoord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hdiff : Differentiable ℝ c := by
    intro τ
    let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hpi : DifferentiableAt ℝ (fun t : ℝ ↦ ![Real.cos t, Real.sin t]) τ :=
      differentiableAt_pi.2 fun i ↦ by
        fin_cases i <;> simp [Real.differentiableAt_cos, Real.differentiableAt_sin]
    exact e.differentiableAt.comp τ hpi
  have hdet_on : ∀ t ∈ Icc 0 (2 * Real.pi),
      Affine.planarDetForm ![c t - c 0, derivWithin c (Icc 0 (2 * Real.pi)) t] =
        1 - Real.cos t := by
    intro t ht
    have hd_eq : derivWithin c (Icc 0 (2 * Real.pi)) t =
        WithLp.toLp 2 ![-Real.sin t, Real.cos t] := by
      rw [(hdiff t).hasDerivAt.hasDerivWithinAt.derivWithin (hud t ht)]
      ext i; fin_cases i
      · have hp := ((projCoord 0).hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).deriv
        dsimp only [Function.comp_def] at hp
        have hfun : (fun τ ↦ projCoord 0 (c τ)) = Real.cos := funext fun τ ↦ rfl
        rw [hfun, (Real.hasDerivAt_cos t).deriv] at hp
        exact hp.symm
      · have hp := ((projCoord 1).hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).deriv
        dsimp only [Function.comp_def] at hp
        have hfun : (fun τ ↦ projCoord 1 (c τ)) = Real.sin := funext fun τ ↦ rfl
        rw [hfun, (Real.hasDerivAt_sin t).deriv] at hp
        exact hp.symm
    rw [hd_eq]
    dsimp only [c]
    simp only [Affine.planarDetForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_zero, Real.sin_zero]
    calc (Real.cos t - 1) * Real.cos t - (Real.sin t - 0) * -Real.sin t
        = (Real.cos t ^ 2 + Real.sin t ^ 2) - Real.cos t := by ring
      _ = 1 - Real.cos t := by rw [Real.cos_sq_add_sin_sq]
  have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Affine.planarDetForm ![c t - c 0, derivWithin c (Icc 0 (2 * Real.pi)) t] =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by positivity)] at ht
    exact hdet_on t ht
  have hint_val : ∫ t in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos t) = 2 * Real.pi := by
    have h1 : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun τ ↦ τ - Real.sin τ) (1 - Real.cos t) t := fun t _ ↦
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    have h2 : IntervalIntegrable (fun t ↦ 1 - Real.cos t) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.sub Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2]
    simp
  have harea : sectorAreaOn c (Icc 0 (2 * Real.pi)) 0 (c 0) (2 * Real.pi) = Real.pi := by
    rw [sectorAreaOn_def]; dsimp only; rw [hint_eq, hint_val]; ring
  have hmod : sectorAreaModel 0 (2 * Real.pi) = 2 * Real.pi ^ 3 / 3 := by
    simp [sectorAreaModel_def]; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨harea, hmod, ?_⟩
  rw [harea, hmod]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- **Errata Witness 2 (`README.md#formalization-notes` #2 — Lemma 3.9, `\label{lem:Sturm}`):**
Without restating $\varkappa \le k_0$ on $[a, b]$, $u(t) = \sin(2\pi t)$ on $[0, 1]$ solves
$u'' + (2\pi)^2 u = 0$ with $u(0) = 0, u'(0) = 2\pi > 0$ and $k_0 = 0 \le (\pi / (2 \cdot 1))^2$,
yet $u(1/2) = 0 \not> 0$. -/
theorem errata_lemma_sturm_needs_curvature_bound :
    let u : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t)
    (∀ t : ℝ, iteratedDeriv 2 u t + (2 * Real.pi) ^ 2 * u t = 0) ∧
    u 0 = 0 ∧ 0 < deriv u 0 ∧ (0 : ℝ) ≤ (Real.pi / (2 * (1 - 0))) ^ 2 ∧
    ¬ (0 < u (1 / 2)) := by
  intro u
  have hd1 : ∀ t : ℝ, HasDerivAt u (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := fun t ↦
    ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))).congr_deriv (by ring)
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 u t = -((2 * Real.pi) ^ 2) * u t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv u = fun τ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * τ) from
        funext fun τ ↦ (hd1 τ).deriv]
    refine (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))).const_mul (2 * Real.pi)).congr_deriv ?_
      |>.deriv
    dsimp only [u]; ring
  refine ⟨fun t ↦ by rw [hd2 t]; ring, by simp [u], ?_, by positivity, ?_⟩
  · rw [(hd1 0).deriv]; simp [Real.pi_pos]
  · have hpi : 2 * Real.pi * ((1 : ℝ) / 2) = Real.pi := by ring
    simp only [u, hpi, Real.sin_pi, lt_self_iff_false, not_false_eq_true]

/-- **Errata Witness 3 (`README.md#formalization-notes` #3 — Corollary 4.2,
`\label{cor:k0-k1-area-bds}`):**
Evaluating the lower bound at the fixed endpoint $L$ rather than $s$ fails at $s = 0$ on the
unit parabola $c(s) = (s, s^2/2)$ ($\varkappa \equiv 0$, $k_0 = k_1 = 0$, $L = 1$), where
$A_{c, 0, c(0)}(0) = 0 < 1/12 = \overline{A}_0(1)$. -/
theorem errata_cor42_endpoint_L_vs_s :
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, s ^ 2 / 2]
    sectorAreaOn c (Icc 0 1) 0 (c 0) 0 = 0 ∧
    sectorAreaModel 0 1 = 1 / 12 ∧
    ¬ (sectorAreaModel 0 1 ≤ sectorAreaOn c (Icc 0 1) 0 (c 0) 0) := by
  intro c
  have h0 : sectorAreaOn c (Icc 0 1) 0 (c 0) 0 = 0 := by
    rw [sectorAreaOn_def]; simp
  have h1 : sectorAreaModel 0 1 = 1 / 12 := by simp [sectorAreaModel_def]
  exact ⟨h0, h1, by rw [h0, h1]; norm_num⟩

/-- **Errata Witness 4 (`README.md#formalization-notes` #4 — Lemma 5.2, `\label{lem:adapted_xy}`):**
On the unit circle $c(s) = (\cos s, \sin s)$ ($\varkappa \equiv 1$), $x(s) = \sin s$ satisfies
$x'''(s) + \varkappa x'(s) = 0$, whereas $x'''(0) + \varkappa x(0) = -1 \ne 0$. -/
theorem errata_lemma52_third_order_ode :
    let x : ℝ → ℝ := Real.sin
    iteratedDeriv 3 x 0 + 1 * x 0 = -1 ∧
    ∀ s : ℝ, iteratedDeriv 3 x s + 1 * deriv x s = 0 := by
  intro x
  have hd1 : deriv x = Real.cos := funext fun t ↦ (Real.hasDerivAt_sin t).deriv
  have hd2 : iteratedDeriv 2 x = fun t ↦ -Real.sin t := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (Real.hasDerivAt_cos t).deriv
  have hd3 : iteratedDeriv 3 x = fun t ↦ -Real.cos t := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd2]
    exact (Real.hasDerivAt_sin t).neg.deriv
  refine ⟨by simp [hd3, x], fun s ↦ by simp [hd3, hd1]⟩

/-- **Errata Witness 5 (`README.md#formalization-notes` #5 — Proposition 5.4 proof,
`\label{prop:C4}`):**
For $f(x) = x^4 / 24$ at $x = 1$, $f''(1) = 1/2$, $f'''(1) = 1$, $f''''(1) = 1$, so the true
identity $\frac{f''''}{3(f'')^{5/3}} - \frac{5(f''')^2}{9(f'')^{8/3}}$ differs from the printed
expression $\frac{f''''}{2(f'')^{5/3}} - \frac{5(f''')^2}{9(f'')^{8/3}}$. -/
theorem errata_prop54_coefficient :
    let f2 : ℝ := 1 / 2
    let f3 : ℝ := 1
    let f4 : ℝ := 1
    f4 / (3 * f2 ^ ((5 : ℝ) / 3)) - 5 * f3 ^ 2 / (9 * f2 ^ ((8 : ℝ) / 3)) ≠
      f4 / (2 * f2 ^ ((5 : ℝ) / 3)) - 5 * f3 ^ 2 / (9 * f2 ^ ((8 : ℝ) / 3)) := by
  intro f2 f3 f4 h
  have hpos : 0 < f2 ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have heq : (1 : ℝ) / (3 * f2 ^ ((5 : ℝ) / 3)) = 1 / (2 * f2 ^ ((5 : ℝ) / 3)) := by
    change 1 / (3 * f2 ^ ((5 : ℝ) / 3)) - 5 * f3 ^ 2 / (9 * f2 ^ ((8 : ℝ) / 3)) =
      1 / (2 * f2 ^ ((5 : ℝ) / 3)) - 5 * f3 ^ 2 / (9 * f2 ^ ((8 : ℝ) / 3)) at h
    linarith
  have hden : 3 * f2 ^ ((5 : ℝ) / 3) = 2 * f2 ^ ((5 : ℝ) / 3) :=
    inv_injective (by simpa only [one_div] using heq)
  linarith

/-- **Errata Witness 6a (`README.md#formalization-notes` #6 — Theorem 6.6, `\label{thm:low_aff_bd}`,
line 1552):**
Line 1552 prints $F_{k_0}(A_\Lambda / 2)$ rather than
$\overline{F}_{k_0}(\mathfrak{m} A_\Lambda / 2)$
for the sub-arc convexity threshold, which is strictly smaller whenever $\mathfrak{m} \ge 2$
(in particular on $\mathbb{Z}^2$ with $\mathfrak{m} = 2$ and $k_0 = 0$,
$\overline{F}_0(1/2) = 6^{1/3} < 12^{1/3} = \overline{F}_0(1)$). -/
theorem errata_thm66_subarc_threshold :
    (∀ (k₀ : ℝ) (Λ : PlaneLattice) {m : ℕ}, 2 ≤ m →
      invSectorAreaModel k₀ (Λ.fundamentalArea / 2) <
        invSectorAreaModel k₀ ((m : ℝ) * Λ.fundamentalArea / 2)) ∧
    invSectorAreaModel 0 (PlaneLattice.std.fundamentalArea / 2) = (6 : ℝ) ^ ((1 : ℝ) / 3) ∧
    invSectorAreaModel 0 (2 * PlaneLattice.std.fundamentalArea / 2) = (12 : ℝ) ^ ((1 : ℝ) / 3) ∧
    invSectorAreaModel 0 (PlaneLattice.std.fundamentalArea / 2) <
      invSectorAreaModel 0 (2 * PlaneLattice.std.fundamentalArea / 2) := by
  have hgen : ∀ (k₀ : ℝ) (Λ : PlaneLattice) {m : ℕ}, 2 ≤ m →
      invSectorAreaModel k₀ (Λ.fundamentalArea / 2) <
        invSectorAreaModel k₀ ((m : ℝ) * Λ.fundamentalArea / 2) := by
    intro k₀ Λ m hm
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact strictMono_invSectorAreaModel k₀ (by nlinarith [Λ.fundamentalArea_pos])
  have h6 : invSectorAreaModel 0 (PlaneLattice.std.fundamentalArea / 2) =
      (6 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [PlaneLattice.std_fundamentalArea]
    have hA : sectorAreaModel 0 ((6 : ℝ) ^ ((1 : ℝ) / 3)) = 1 / 2 := by
      rw [sectorAreaModel_zero_coeff, ← Real.rpow_natCast ((6 : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [← hA, invSectorAreaModel_sectorAreaModel]
  have h12 : invSectorAreaModel 0 (2 * PlaneLattice.std.fundamentalArea / 2) =
      (12 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [PlaneLattice.std_fundamentalArea]
    have hA : sectorAreaModel 0 ((12 : ℝ) ^ ((1 : ℝ) / 3)) = 2 * 1 / 2 := by
      rw [sectorAreaModel_zero_coeff, ← Real.rpow_natCast ((12 : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    rw [← hA, invSectorAreaModel_sectorAreaModel]
  exact ⟨hgen, h6, h12, by simpa using hgen 0 PlaneLattice.std (m := 2) le_rfl⟩

/-- **Errata Witness 6b (`README.md#formalization-notes` #6 — Theorem 6.6, `\label{thm:low_aff_bd}`,
line 1555):**
At zero affine length ($a = b = 0$), a single lattice point $(0, 0) \in \mathbb{Z}^2$ yields
$\#(\mathbb{Z}^2 \cap c([0, 0])) = 1 > 0 = 2 \lceil 0 \rceil$. -/
theorem errata_thm66_zero_length :
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, s ^ 2 / 2]
    (c '' Icc (0 : ℝ) 0 ∩ PlaneLattice.std.carrier).ncard = 1 ∧
    2 * ⌈(0 : ℝ)⌉₊ = 0 ∧
    ¬ ((c '' Icc (0 : ℝ) 0 ∩ PlaneLattice.std.carrier).ncard ≤ 2 * ⌈(0 : ℝ)⌉₊) := by
  intro c
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ PlaneLattice.std.carrier := by
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ PlaneLattice.std
    rw [PlaneLattice.mem_std_iff]
    exact ⟨0, 0, by simp, by simp⟩
  have hset : c '' Icc (0 : ℝ) 0 ∩ PlaneLattice.std.carrier = {0} := by
    ext p
    simp only [Icc_self, image_singleton, mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl, _⟩; ext i; fin_cases i <;> simp [c]
    · rintro rfl; refine ⟨?_, h0_mem⟩; ext i; fin_cases i <;> simp [c]
  rw [hset, Set.ncard_singleton]
  exact ⟨rfl, by simp, by simp⟩

/-- **Errata Witness 7 (`README.md#formalization-notes` #7 — Theorem 6.10, Theorem 6.11, and Section
1 lines 310–311):**
At $k_0 = 4$ and $\Lambda = \mathbb{Z}^2$, the codomain of $H_4$ (and domain of $G_4$) is
$J_4 = [0, 1/8]$, whereas $\mathfrak{m}(\mathcal{C}, \mathbb{Z}^2) A_{\mathbb{Z}^2} / 2 \ge 1/2
\notin J_4$ for every curve $\mathcal{C}$, $H_4(L) \le 1/8$ for all $L \in I_4 = [0, \pi/4]$, and
$H_4(L) \le 1/4 < 1/2$ for every $L \in \mathbb{R}$ (so no $L$ solves $H_4(L) = 1/2$). -/
theorem errata_thm610_G_k0_domain :
    modelHomotheticIntervalJ 4 = Icc 0 (1 / 8) ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      ((latticeTriangleMultiplicity S PlaneLattice.std : ℝ) *
        PlaneLattice.std.fundamentalArea / 2) ∉ modelHomotheticIntervalJ 4) ∧
    ((1 : ℝ) / 2) ∉ modelHomotheticIntervalJ 4 ∧
    (∀ L ∈ modelHomotheticIntervalI 4, modelHomotheticArea 4 L ≤ 1 / 8) ∧
    (∀ L : ℝ, modelHomotheticArea 4 L ≤ 1 / 4 ∧ modelHomotheticArea 4 L ≠ 1 / 2) := by
  have hk4 : ¬ ((4 : ℝ) ≤ 0) := by norm_num
  have hpow4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hJ4 : modelHomotheticIntervalJ 4 = Icc 0 (1 / 8) := by
    rw [modelHomotheticIntervalJ_def, ite_eq_right hk4, hpow4]
  refine ⟨hJ4, ?_, ?_, ?_, ?_⟩
  · intro S hmem
    rw [hJ4, PlaneLattice.std_fundamentalArea, mem_Icc] at hmem
    have hm_ge : (1 : ℝ) ≤ (latticeTriangleMultiplicity S PlaneLattice.std : ℝ) := by
      exact_mod_cast one_le_latticeTriangleMultiplicity S PlaneLattice.std
    linarith [hmem.2]
  · rw [hJ4, mem_Icc]
    norm_num
  · intro L hL
    have hmem := (bijOn_modelHomotheticArea 4).mapsTo hL
    rw [hJ4, mem_Icc] at hmem
    exact hmem.2
  · intro L
    have hx : modelX 4 L = genSin 4 L := rfl
    have hy : modelY 4 L = (1 - genCos 4 L) / 4 := by
      change constThirdKernel 4 L 0 = _
      rw [constThirdKernel_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0), sub_zero]
    have hpyth := genCos_sq_add_mul_genSin_sq 4 L
    have hs1 : genSin 4 L ≤ 1 / 2 := by nlinarith [hpyth, sq_nonneg (genCos 4 L)]
    have hc1 : genCos 4 L ≤ 1 := by nlinarith [hpyth, sq_nonneg (genSin 4 L)]
    have hc2 : -1 ≤ genCos 4 L := by nlinarith [hpyth, sq_nonneg (genSin 4 L)]
    have hle : modelHomotheticArea 4 L ≤ 1 / 4 := by
      rw [modelHomotheticArea_def, hx, hy]
      rcases le_or_gt (genSin 4 L) 0 with hsn | hsp
      · have hprod : genSin 4 L * ((1 - genCos 4 L) / 4) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hsn (by linarith)
        linarith
      · have hprod : genSin 4 L * ((1 - genCos 4 L) / 4) ≤ (1 / 2) * (1 / 2) :=
          mul_le_mul hs1 (by linarith) (by linarith) (by norm_num)
        linarith
    exact ⟨hle, by linarith⟩

/-- **Errata Witness 8a (`README.md#formalization-notes` #8 — Theorem 6.11, `\label{thm:rigid_lat}`,
line 1681):**
Line 1681 assumes $\mathcal{C}$ is open (not the boundary of a bounded convex domain), which does
not by itself imply `InjOn c (Icc a b)`:
1. The smooth curve $c(s) = ((2 + (s - \pi)^2)\cos s, (2 + (s - \pi)^2)\sin s)$ on $[0, 3\pi]$ is
   non-closed ($c(3\pi) \ne c(0)$) and its image is not `frontier D` for any convex domain
   $D \subseteq \mathbb{R}^2$, yet $c(2\pi) = c(0)$ so `¬ InjOn c (Icc 0 (3 * Real.pi))`.
2. On the non-closed unit-circle parameterization $c_1(s) = (\cos s, \sin s)$ on $[0, 3\pi]$
   ($c_1(3\pi) \ne c_1(0)$, $L = \pi/2$, $m = 3$), the parameter grid image
   $\{c_1(j \cdot \pi/2) : 0 \le j \le 6\}$ has cardinality $4 < 7 = 2m + 1$. -/
theorem errata_thm611_open_not_injective :
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      WithLp.toLp 2 ![(2 + (s - Real.pi) ^ 2) * Real.cos s, (2 + (s - Real.pi) ^ 2) * Real.sin s]
    let c₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    c (3 * Real.pi) ≠ c 0 ∧
    (∀ D : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ D → frontier D ≠ c '' Icc 0 (3 * Real.pi)) ∧
    ¬ InjOn c (Icc 0 (3 * Real.pi)) ∧
    c₁ (3 * Real.pi) ≠ c₁ 0 ∧
    ((fun j : ℕ ↦ c₁ ((j : ℝ) * (Real.pi / 2))) '' Iic 6).ncard = 4 := by
  intro c c₁
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcos3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hsin3 : Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  have hc_ne : c (3 * Real.pi) ≠ c 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [c, hcos3, Real.cos_zero, Matrix.cons_val_zero] at h0
    nlinarith [sq_nonneg Real.pi]
  have hc_not_fr : ∀ D : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ D → frontier D ≠ c '' Icc 0 (3 * Real.pi) := by
    intro D hconv hfr
    have hc0_mem : c 0 ∈ closure D :=
      frontier_subset_closure (hfr.symm ▸ mem_image_of_mem c (left_mem_Icc.2 (by positivity)))
    have hc3_mem : c (3 * Real.pi) ∈ closure D :=
      frontier_subset_closure (hfr.symm ▸ mem_image_of_mem c (right_mem_Icc.2 (by positivity)))
    have hcpi_fr : c Real.pi ∈ frontier D :=
      hfr.symm ▸ mem_image_of_mem c ⟨by positivity, by linarith⟩
    let w₀ : ℝ := (2 + 4 * Real.pi ^ 2) / (4 + 5 * Real.pi ^ 2)
    let w₃ : ℝ := (2 + Real.pi ^ 2) / (4 + 5 * Real.pi ^ 2)
    have hden_pos : 0 < 4 + 5 * Real.pi ^ 2 := by positivity
    have hw_sum : w₀ + w₃ = 1 := by dsimp [w₀, w₃]; field_simp [hden_pos.ne']; ring
    have h0_comb : w₀ • c 0 + w₃ • c (3 * Real.pi) = 0 := by
      ext i; fin_cases i
      · simp [c, w₀, w₃, hcos3]
        field_simp [hden_pos.ne']; ring
      · simp [c, hsin3]
    have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure D := by
      rw [← h0_comb]
      exact hconv.closure hc0_mem hc3_mem (by positivity) (by positivity) hw_sum
    have h0_not_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∉ frontier D := by
      rw [hfr]
      rintro ⟨s, _, hs0⟩
      have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs0
      have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs0
      simp only [c, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hx hy
      have hrad : ((2 + (s - Real.pi) ^ 2) * Real.cos s) ^ 2 +
          ((2 + (s - Real.pi) ^ 2) * Real.sin s) ^ 2 = (2 + (s - Real.pi) ^ 2) ^ 2 := by
        calc ((2 + (s - Real.pi) ^ 2) * Real.cos s) ^ 2 +
              ((2 + (s - Real.pi) ^ 2) * Real.sin s) ^ 2
            = (2 + (s - Real.pi) ^ 2) ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
          _ = (2 + (s - Real.pi) ^ 2) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hx, hy] at hrad
      nlinarith [sq_nonneg (s - Real.pi)]
    have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior D := by
      rw [closure_eq_interior_union_frontier] at h0_cl
      exact h0_cl.resolve_right h0_not_fr
    let θ : ℝ := 2 / (2 + 4 * Real.pi ^ 2)
    have hden2_pos : 0 < 2 + 4 * Real.pi ^ 2 := by positivity
    have hθ_lt : θ < 1 := by
      dsimp [θ]
      rw [div_lt_one hden2_pos]
      nlinarith [sq_pos_of_pos hpi_pos]
    have hcpi_comb : (1 - θ) • (0 : EuclideanSpace ℝ (Fin 2)) + θ • c (3 * Real.pi) =
        c Real.pi := by
      ext i; fin_cases i
      · simp [c, θ, hcos3]
        field_simp [hden2_pos.ne']; ring
      · simp [c, hsin3]
    have hcpi_int : c Real.pi ∈ interior D := by
      rw [← hcpi_comb]
      exact hconv.combo_interior_closure_mem_interior h0_int hc3_mem
        (sub_pos.2 hθ_lt) (by positivity) (by ring)
    exact hcpi_fr.2 hcpi_int
  have hc_not_inj : ¬ InjOn c (Icc 0 (3 * Real.pi)) := by
    intro hinj
    have heq2 : c (2 * Real.pi) = c 0 := by
      ext i; fin_cases i
      · simp [c]; ring
      · simp [c]
    have h20 := hinj ⟨by positivity, by linarith⟩ (left_mem_Icc.2 (by positivity)) heq2
    linarith
  have hc1_ne : c₁ (3 * Real.pi) ≠ c₁ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [c₁, hcos3, Real.cos_zero, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hgrid_eq : (fun j : ℕ ↦ c₁ ((j : ℝ) * (Real.pi / 2))) '' Iic 6 =
      {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
       WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]} := by
    have hg0 : c₁ (((0 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [c₁]
    have hg1 : c₁ (((1 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp [c₁]
    have hg2 : c₁ (((2 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![-1, 0] := by
      rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring]
      ext i; fin_cases i <;> simp [c₁]
    have hg3 : c₁ (((3 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![0, -1] := by
      rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by push_cast; ring]
      ext i; fin_cases i <;> simp [c₁, Real.cos_add_pi, Real.sin_add_pi]
    have hg4 : c₁ (((4 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![1, 0] := by
      rw [show ((4 : ℕ) : ℝ) * (Real.pi / 2) = 2 * Real.pi by push_cast; ring]
      ext i; fin_cases i <;> simp [c₁]
    have hg5 : c₁ (((5 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![0, 1] := by
      rw [show ((5 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by push_cast; ring]
      ext i; fin_cases i <;> simp [c₁, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hg6 : c₁ (((6 : ℕ) : ℝ) * (Real.pi / 2)) = WithLp.toLp 2 ![-1, 0] := by
      rw [show ((6 : ℕ) : ℝ) * (Real.pi / 2) = 3 * Real.pi by push_cast; ring]
      ext i; fin_cases i <;> simp [c₁, hcos3, hsin3]
    ext p
    simp only [mem_image, mem_Iic, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      interval_cases j
      · exact Or.inl hg0
      · exact Or.inr (Or.inl hg1)
      · exact Or.inr (Or.inr (Or.inl hg2))
      · exact Or.inr (Or.inr (Or.inr hg3))
      · exact Or.inl hg4
      · exact Or.inr (Or.inl hg5)
      · exact Or.inr (Or.inr (Or.inl hg6))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, hg0⟩
      · exact ⟨1, by decide, hg1⟩
      · exact ⟨2, by decide, hg2⟩
      · exact ⟨3, by decide, hg3⟩
  have hgrid_card : ((fun j : ℕ ↦ c₁ ((j : ℝ) * (Real.pi / 2))) '' Iic 6).ncard = 4 := by
    rw [hgrid_eq]
    have hne : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ ≠ x₂ ∨ y₁ ≠ y₂ →
        (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x₂, y₂] := by
      rintro x₁ y₁ x₂ y₂ (hx | hy) heq
      · exact hx (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
      · exact hy (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)
    rw [Set.ncard_insert_of_notMem (by simp [hne (Or.inl (by norm_num : (1 : ℝ) ≠ 0)),
        hne (Or.inl (by norm_num : (1 : ℝ) ≠ -1))]),
      Set.ncard_insert_of_notMem (by simp [hne (Or.inl (by norm_num : (0 : ℝ) ≠ -1)),
        hne (Or.inr (by norm_num : (1 : ℝ) ≠ -1))]),
      Set.ncard_pair (hne (Or.inl (by norm_num : (-1 : ℝ) ≠ 0)))]
  exact ⟨hc_ne, hc_not_fr, hc_not_inj, hc1_ne, hgrid_card⟩

/-- **Errata Witness 8b (`README.md#formalization-notes` #8 — Theorem 6.11,
`\label{thm:rigid_lat}`):**
On the closed unit circle $c(s) = (\cos s, \sin s)$ on $[0, 2\pi]$ with $\mathbb{Z}^2$,
$c(0) = (1, 0) = c(2\pi)$ so the curve is not injective (`¬ InjOn c (Icc 0 (2 * Real.pi))`)
and its endpoints coincide. -/
theorem errata_thm611_closed_curve :
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    c (2 * Real.pi) = c 0 ∧ ¬ InjOn c (Icc 0 (2 * Real.pi)) := by
  intro c
  have heq : c (2 * Real.pi) = c 0 := by ext i; fin_cases i <;> simp [c]
  refine ⟨heq, fun hinj ↦ ?_⟩
  have h0 := hinj (right_mem_Icc.2 (by positivity)) (left_mem_Icc.2 (by positivity)) heq
  linarith [Real.pi_pos]

/-- **Errata Witness 9 (`README.md#formalization-notes` #9 — Section 7.1, line 1760):**
Line 1760 prints $c_{\mathrm{printed}}(s) = v_0 + (\alpha s) v_2 +
\frac{(\alpha s)(\alpha s + 1)}{2} v_2$
with $v_2$ instead of $v_1$ in the linear term: for every planar lattice $\Lambda$ with
$v_1 \wedge v_2 > 0$, the printed formula has $c_{\mathrm{printed}}'(s) \wedge
c_{\mathrm{printed}}''(s) = 0 \ne 1$ and $c_{\mathrm{printed}}(1/\alpha) \ne v_0 + v_1 + v_2$,
whereas `parabolaSharpCurve Λ` has unit affine speed everywhere. -/
theorem errata_sec71_parabola_v1_typo (Λ : PlaneLattice)
    (hpos : 0 < Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) :
    let α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
    let cPrinted : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      Λ.origin + (α * s) • Λ.gen₂ + ((α * s) * (α * s + 1) / 2) • Λ.gen₂
    (∀ s : ℝ, Affine.planarDetForm ![deriv cPrinted s, iteratedDeriv 2 cPrinted s] = 0) ∧
    cPrinted (1 / α) ≠ Λ.origin + Λ.gen₁ + Λ.gen₂ ∧
    IsAffineUnitSpeedOn (parabolaSharpCurve Λ) univ := by
  intro α cPrinted
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hpos _
  have hfun : cPrinted =
      fun s ↦ Λ.origin + ((α * s) + (α * s) * (α * s + 1) / 2) • Λ.gen₂ := by
    ext s i
    simp [cPrinted, add_assoc, add_smul]
  have hd1 : ∀ s : ℝ,
      deriv cPrinted s = (α + α ^ 2 * s + α / 2) • Λ.gen₂ := fun s ↦ by
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ α * t) α s := by
      simpa using (hasDerivAt_id' s).const_mul α
    have hlin : HasDerivAt (fun t : ℝ ↦ (α * t) + (α * t) * (α * t + 1) / 2)
        (α + α ^ 2 * s + α / 2) s := by
      refine (h1.add ((h1.mul (h1.add_const 1)).div_const 2)).congr_deriv ?_
      ring
    have hc_d : HasDerivAt
        (fun t : ℝ ↦ Λ.origin + ((α * t) + (α * t) * (α * t + 1) / 2) • Λ.gen₂)
        (0 + (α + α ^ 2 * s + α / 2) • Λ.gen₂) s :=
      (hasDerivAt_const s Λ.origin).add (hlin.smul_const Λ.gen₂)
    rw [hc_d.deriv, zero_add]
  have hd2 : ∀ s : ℝ, iteratedDeriv 2 cPrinted s = (α ^ 2) • Λ.gen₂ := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv cPrinted =
      fun t ↦ (α + α ^ 2 * t + α / 2) • Λ.gen₂ from funext hd1]
    have hlin : HasDerivAt (fun t : ℝ ↦ α + α ^ 2 * t + α / 2) (α ^ 2) s := by
      refine (((hasDerivAt_const s α).add
        ((hasDerivAt_id' s).const_mul (α ^ 2))).add_const (α / 2)).congr_deriv ?_
      ring
    exact (hlin.smul_const Λ.gen₂).deriv
  refine ⟨fun s ↦ ?_, ?_, (parabolaSharpCurve_unit_curv_and_lattice Λ hpos).1⟩
  · rw [hd1 s, hd2 s, Affine.planarDetForm_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · intro heq
    have hmul : α * (1 / α) = 1 := mul_one_div_cancel hα_pos.ne'
    have hc1 : cPrinted (1 / α) = Λ.origin + Λ.gen₂ + Λ.gen₂ := by
      dsimp only [cPrinted]
      rw [hmul]
      norm_num
    rw [hc1] at heq
    have hgen_eq : Λ.gen₂ = Λ.gen₁ := by
      have h1 : Λ.origin + Λ.gen₂ + Λ.gen₂ - Λ.gen₂ - Λ.origin =
          Λ.origin + Λ.gen₁ + Λ.gen₂ - Λ.gen₂ - Λ.origin := by rw [heq]
      abel_nf at h1
      exact h1
    have hdet0 : Affine.planarDetForm ![Λ.gen₁, Λ.gen₂] = 0 := by
      rw [hgen_eq, Affine.planarDetForm_apply]
      ring
    linarith

/-- **Errata Witness 10 (`README.md#formalization-notes` #10 — Example 7.5, line 1990):**
For $v_1 = (2, 0)$ and $v_2 = (0, 4)$, $v_1 \wedge v_2 = 8 > 0$. With the printed exponent
$\beta_{\mathrm{printed}} = (v_1 \wedge v_2)^{1/3} = 2$, the scaling factor
$\beta^3 (v_1 \wedge v_2)$ governing $\widehat{c}'(s) \wedge \widehat{c}''(s)$ equals
$8 \cdot 8 = 64 \ne 1$ (violating unit affine speed), whereas with the repaired exponent
$\beta = (v_1 \wedge v_2)^{-1/3} = 1/2$ it equals $(1/2)^3 \cdot 8 = 1$. -/
theorem errata_example75_beta_exponent :
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
    let D : ℝ := Affine.planarDetForm ![v₁, v₂]
    D = 8 ∧
    (D ^ ((1 : ℝ) / 3)) ^ 3 * D = 64 ∧
    (D ^ ((1 : ℝ) / 3)) ^ 3 * D ≠ 1 ∧
    (D ^ (-(1 : ℝ) / 3)) ^ 3 * D = 1 := by
  intro v₁ v₂ D
  have hD : D = 8 := by
    dsimp only [D, v₁, v₂]
    rw [Affine.planarDetForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  have hp1 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hm1 : (8 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 2 := by
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hD, hp1, hm1]
  norm_num

/-- **Errata Witness 11 (`README.md#formalization-notes` #11 — Section 7.4, lines 2030 & 2068):**
1. At $k_0 = 4$, with the printed radius $r_{\mathrm{printed}} = k_0^{-3/2} = 1/8$, the affine
   Wronskian factor $r_{\mathrm{printed}}^2 (\sqrt{k_0})^3$ of
   $c(s) = (r\cos(\sqrt{k_0}\,s), r\sin(\sqrt{k_0}\,s))$ equals $(1/8)^2 \cdot 2^3 = 1/8 \ne 1$
   (violating unit affine speed), whereas with the repaired radius $r = k_0^{-3/4}$ it equals
   $(4^{-3/4})^2 \cdot 2^3 = 1$.
2. When $\theta = 2\pi/3$ ($\cos\theta = -1/2$), the fourth equally spaced point
   $c(3L) = (\cos(2\pi), \sin(2\pi))$ coincides with $c(0) = (\cos 0, \sin 0)$, so four
   *distinct* equally spaced points require $c(0) \ne c(3L)$ (ruling out $\cos\theta = -1/2$). -/
theorem errata_sec74_circle_radius_and_distinctness :
    let k₀ : ℝ := 4
    let rPrinted : ℝ := k₀ ^ (-(3 : ℝ) / 2)
    let rRepaired : ℝ := k₀ ^ (-(3 : ℝ) / 4)
    rPrinted ^ 2 * Real.sqrt k₀ ^ 3 = 1 / 8 ∧
    rPrinted ^ 2 * Real.sqrt k₀ ^ 3 ≠ 1 ∧
    rRepaired ^ 2 * Real.sqrt k₀ ^ 3 = 1 ∧
    (Real.cos (3 * (2 * Real.pi / 3)) = Real.cos 0 ∧
      Real.sin (3 * (2 * Real.pi / 3)) = Real.sin 0) := by
  intro k₀ rPrinted rRepaired
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hsq : Real.sqrt k₀ = 2 := by
    dsimp only [k₀]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpr : rPrinted = 1 / 8 := by
    dsimp only [rPrinted, k₀]
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrep : rRepaired ^ 2 * Real.sqrt k₀ ^ 3 = 1 := by
    dsimp only [rRepaired, k₀]
    rw [hsq, ← Real.rpow_natCast (4 ^ (-(3 : ℝ) / 4)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp : (-(3 : ℝ) / 4) * ((2 : ℕ) : ℝ) = -(3 : ℝ) / 2 := by push_cast; norm_num
    rw [hexp, h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have harg : 3 * (2 * Real.pi / 3) = 2 * Real.pi := by ring
  refine ⟨?_, ?_, hrep, ?_, ?_⟩
  · rw [hsq, hpr]; norm_num
  · rw [hsq, hpr]; norm_num
  · rw [harg, Real.cos_two_pi, Real.cos_zero]
  · rw [harg, Real.sin_two_pi, Real.sin_zero]

end
end Papers.arxiv_2302_03809
