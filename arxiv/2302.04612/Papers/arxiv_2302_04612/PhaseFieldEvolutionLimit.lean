module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import PaperLib.Analysis.PDE.PhaseField.Concentration
public import Papers.arxiv_2302_04612.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Phase-Field Evolution Equations and Hamilton–Jacobi Sharp-Interface Limit

Formalization of Section 4.3 (`Phase field evolution equations`, L8636–8749) of
Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in $\mathbb{R}^3$ under standard Lean axioms,
together with a non-degenerate curved-sphere witness.

## Main declarations

- **Phase-field evolution & Hamilton–Jacobi limit**: `isPhaseFieldEvolution_outer_of_const`,
  `isPhaseFieldEvolution_outer_pm_one`, `deriv_time_secondOrder_profile_isBigO`,
  `phaseField_advection_lhs_isBigO`, `laurent_vec_norm_sq_eq`,
  `erratum_mobility_grad_sq_coeff_zero_counterexample`, `rescaled_tube_time_integral_isBigO`,
  `laurent_vec_negOne_ae_eq_zero`, `tube_energy_grad_negOne_ae_eq_zero`,
  `mobility_div_comp_interfacialCoord_isBigO`, `sharp_normalVelocity_and_hamiltonJacobi_limit`,
  `membr_and_cortex_hamiltonJacobi_limit`.
- **Curved-sphere intended-domain witness**: `expandingSphere_isNormalVelocityEvolution`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`):
- Section 4.3 (L8636–8749): outer tautology (L8637–8642), order-$\varepsilon^{-1}$ advection
  LHS (`\label{equ:formal asymptotics:sharp interface limit:pf evol equations:lhs}`, L8643–8660),
  energy-dissipation mobility bound and Laurent elimination (`\label{equ:formal asymptotics:sharp
  interface limit:pf evol equations:bound on energy gradient}`, L8662–8736), and normal-velocity /
  Hamilton–Jacobi limit (L8733–8749).

## Formalization notes

- **L8702**: The $O(1)$ coefficient of
  $\|\varepsilon^{-1}\hat f_{-1} + \hat f_0 + \varepsilon\hat f_1 + \varepsilon^2\hat f_2\|^2$
  writes $\hat f_0^2 + \hat f_{-1}\hat f_1$, omitting the factor `2` on
  $\langle \hat f_{-1}, \hat f_1\rangle$ (harmless once $\hat f_{-1} = 0$). Witness:
  `erratum_mobility_grad_sq_coeff_zero_counterexample`.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private asymptotic and calculus helpers -/

section PrivateHelpers

private lemma isBigO_pow_one_le {n : ℕ} (hn : 1 ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ pow_one _)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 n),
    abs_of_pos (pow_pos hε.1 1)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le hn

private lemma isBigO_id_one : (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((continuousAt_id : ContinuousAt (fun ε : ℝ ↦ ε) 0).tendsto.mono_left
    nhdsWithin_le_nhds).isBigO_one ℝ

private lemma isBigO_const_one {α : Type*} [NormedAddCommGroup α] (a : α) :
    (fun _ : ℝ ↦ a) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_const_const a one_ne_zero _

private lemma isBigO_one_inv :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε.1)]
  exact (one_le_inv₀ hε.1).mpr hε.2.le

private lemma isBigO_const_mul_inv (c : ℝ) :
    (fun ε : ℝ ↦ ε⁻¹ * c) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) :=
  ((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left c).congr'
    (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl

private lemma isBigO_inv_mul {f : ℝ → ℝ} {c : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ε⁻¹ * c * f ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ((isBigO_const_mul_inv c).mul hf).congr' (Eventually.of_forall fun _ ↦ by ring) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact inv_mul_cancel₀ hε.ne'

private lemma tendsto_zero_of_isBigO_rpow {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ p)) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  hf.trans_tendsto <| by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto.mono_left
        nhdsWithin_le_nhds

private lemma isBigO_inner {l : Filter ℝ} {u v : ℝ → E3} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ ⟪u ε, v ε⟫) =O[l] (fun ε ↦ f ε * g ε) := by
  obtain ⟨C, hC⟩ := (hu.norm_left.mul hv.norm_left).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ ?_⟩
  rw [Real.norm_eq_abs] at hε ⊢
  exact (abs_real_inner_le_norm (u ε) (v ε)).trans
    (by simpa [Real.norm_eq_abs, abs_mul] using hε)

private lemma eventually_small_mul_lt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
    (gt_mem_nhds (by simpa using hδ)))

private lemma normalRay_tube_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) {r : ℝ} (hr : |r| < δ) :
    normalRay d y r ∈ openTube d δ ∧ gradient d (normalRay d y r) = gradient d y ∧
      d (normalRay d y r) = r ∧ closestPointMap d (normalRay d y r) = y := by
  have hy0 : d y = 0 := mem_levelSet_iff.mp hy
  have hseg := normalRay_mem_openTube hcont hC2 heik
    (show y ∈ openTube d δ by simpa [mem_openTube_iff, hy0] using hδ)
    (by rw [hy0, zero_add]; exact hr)
  have hd := signedDist_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  have hg := gradient_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  rw [hy0, zero_add] at hd
  exact ⟨hseg r right_mem_uIcc, hg, hd, by
    rw [closestPointMap_def, hd, hg, normalRay_def, add_sub_cancel_right]⟩

private lemma normalRay_coord_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε ∧ normalRay d y (ε * z) ∈ openTube d δ ∧
        gradient d (normalRay d y (ε * z)) = gradient d y ∧
        d (normalRay d y (ε * z)) / ε = z ∧
        closestPointMap d (normalRay d y (ε * z)) = y ∧
        interfacialCoord d ε (normalRay d y (ε * z)) = (y, z) := by
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z] with ε (hε : 0 < ε) hlt
  obtain ⟨hmem, hgr, hd, hP⟩ := normalRay_tube_props hδ hcont hC2 heik hy hlt
  have hdz : d (normalRay d y (ε * z)) / ε = z := by rw [hd, mul_div_cancel_left₀ z hε.ne']
  exact ⟨hε, hmem, hgr, hdz, hP, by rw [interfacialCoord_def, hP, hdz]⟩

private lemma differentiableAt_interfacialCoord_of_tube {d : E3 → ℝ} {δ ε : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    {x : E3} (hx : x ∈ openTube d δ) : DifferentiableAt ℝ (interfacialCoord d ε) x := by
  have hd2 : ContDiffAt ℝ 2 d x := (hC2 x hx).contDiffAt ((isOpen_openTube hcont δ).mem_nhds hx)
  rw [show interfacialCoord d ε = fun w ↦ (closestPointMap d w, d w * ε⁻¹) from
    funext fun w ↦ by rw [interfacialCoord_def, div_eq_mul_inv]]
  exact (differentiableAt_closestPointMap hd2).prodMk
    ((hd2.differentiableAt (by norm_num)).mul_const _)

private lemma differentiableAt_normalRay_sub_isBigO {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (d : E3 → ℝ) {y : E3} (z : ℝ) {f : E3 → α} (hf : DifferentiableAt ℝ f y) :
    (fun ε : ℝ ↦ f (normalRay d y (ε * z)) - f y) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hray : HasDerivAt (fun ε : ℝ ↦ normalRay d y (ε * z)) (z • gradient d y) 0 := by
    rw [show (fun ε : ℝ ↦ normalRay d y (ε * z)) = fun ε ↦ y + (ε * z) • gradient d y from
      funext fun ε ↦ normalRay_def d y (ε * z)]
    simpa [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const z).smul_const (gradient d y)).const_add y
  have hf0 : HasFDerivAt f (fderiv ℝ f y) (normalRay d y (0 * z)) := by
    simpa [normalRay_zero] using hf.hasFDerivAt
  exact ((hf0.comp_hasDerivAt 0 hray).isBigO_sub.mono nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun _ ↦ by simp [normalRay_zero])
    (Eventually.of_forall fun _ ↦ sub_zero _)

private lemma euclideanDiv_congr_eventuallyEq {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i := by
    filter_upwards [h] with y hy; exact congrArg (fun v : E3 ↦ v i) hy
  rw [hi.fderiv_eq]

private lemma eq_zero_of_inv_mul_isBigO_rpow_add_one {c : ℝ} {p : ℝ} (hp : 0 < p)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : g₁ =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-1 + p)))
    (hg₂ : g₂ =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ * c = g₁ ε + g₂ ε) : c = 0 := by
  have h₁ : (fun ε : ℝ ↦ ε * g₁ ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ p) := by
    refine ((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hg₁).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    calc ε * ε ^ (-1 + p) = ε ^ (1 : ℝ) * ε ^ (-1 + p) := by rw [Real.rpow_one]
      _ = ε ^ (1 + (-1 + p)) := (Real.rpow_add hε _ _).symm
      _ = ε ^ p := by ring_nf
  have h₂ : (fun ε : ℝ ↦ ε * g₂ ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (1 : ℝ)) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hg₂).congr' EventuallyEq.rfl
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_one, Real.rpow_one])
  have hlim := (tendsto_zero_of_isBigO_rpow hp h₁).add (tendsto_zero_of_isBigO_rpow zero_lt_one h₂)
  rw [add_zero] at hlim
  have hc_ev : (fun ε : ℝ ↦ ε * g₁ ε + ε * g₂ ε) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ c := by
    filter_upwards [self_mem_nhdsWithin, heq] with ε (hε : 0 < ε) h
    rw [← mul_add, ← h, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hc_ev)

private lemma norm_sq_le_two_mul_norm_sq_add {ε : ℝ} (hε : 0 < ε) {a f r : E3}
    (h : a = ε⁻¹ • f + r) : ‖f‖ ^ 2 ≤ 2 * ε ^ 2 * ‖a‖ ^ 2 + 2 * ε ^ 2 * ‖r‖ ^ 2 := by
  have h1 := sq_nonneg ‖a + r‖
  have h2 : ‖ε⁻¹ • f‖ ^ 2 = ‖a - r‖ ^ 2 := by rw [eq_sub_of_add_eq h.symm]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
  rw [norm_add_sq_real] at h1; rw [norm_sub_sq_real] at h2
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (ε⁻¹) ^ 2 * ‖f‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖r‖ ^ 2) (sq_nonneg ε)
  have hcan : ε ^ 2 * ((ε⁻¹) ^ 2 * ‖f‖ ^ 2) = ‖f‖ ^ 2 := by field_simp [hε.ne']
  linarith

end PrivateHelpers

/-! ### 1. Phase-field evolution equations and Hamilton–Jacobi sharp limit -/

section PhaseFieldEvolutionLimit

/-- In an open outer region $U \subseteq \mathbb{R}^3$ where the phase field $\varphi$ takes a
constant value $c$ near time $t$ and the degenerate mobility satisfies $m(c) = 0$, the phase-field
evolution equation holds tautologically ($0 = 0$). -/
theorem isPhaseFieldEvolution_outer_of_const {U : Set E3} (hU : IsOpen U) {m : ℝ → ℝ}
    {c : ℝ} (hm : m c = 0) (v : ℝ → E3 → E3) {φ : ℝ → E3 → ℝ} (l2Grad : E3 → ℝ) {t : ℝ}
    (hφ : ∀ᶠ s in 𝓝 t, ∀ x ∈ U, φ s x = c) :
    IsPhaseFieldEvolution U m v φ l2Grad t := by
  rw [isPhaseFieldEvolution_iff]; intro x hx
  have hs : (fun s ↦ φ s x) =ᶠ[𝓝 t] fun _ ↦ c := hφ.mono fun s hs ↦ hs x hx
  have hx_ev : φ t =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hφ.self_of_nhds y hy
  have hm_ev : (fun y ↦ m (φ t y) • gradient l2Grad y) =ᶠ[𝓝 x] fun _ ↦ (0 : E3) :=
    hx_ev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy, hm, zero_smul]
  rw [hs.deriv_eq, deriv_const, hx_ev.gradient_eq,
    show gradient (fun _ : E3 ↦ c) x = 0 by simp [gradient], inner_zero_right, add_zero,
    euclideanDiv_congr_eventuallyEq hm_ev, euclideanDiv_const]

/-- On the union $U_+ \cup U_-$ of open outer bulk domains where $\varphi = +1$ on $U_+$,
$\varphi = -1$ on $U_-$, and $m(\pm 1) = 0$, the phase-field evolution equation holds
tautologically ($0 = 0$). -/
theorem isPhaseFieldEvolution_outer_pm_one {Upos Uneg : Set E3} (hUpos : IsOpen Upos)
    (hUneg : IsOpen Uneg) {m : ℝ → ℝ} (hm1 : m 1 = 0) (hm_neg1 : m (-1) = 0)
    (v : ℝ → E3 → E3) {φ : ℝ → E3 → ℝ} (l2Grad : E3 → ℝ) {t : ℝ}
    (hpos : ∀ᶠ s in 𝓝 t, ∀ x ∈ Upos, φ s x = 1)
    (hneg : ∀ᶠ s in 𝓝 t, ∀ x ∈ Uneg, φ s x = -1) :
    IsPhaseFieldEvolution (Upos ∪ Uneg) m v φ l2Grad t := by
  have hp := (isPhaseFieldEvolution_iff Upos m v φ l2Grad t).mp
    (isPhaseFieldEvolution_outer_of_const hUpos hm1 v l2Grad hpos)
  have hn := (isPhaseFieldEvolution_iff Uneg m v φ l2Grad t).mp
    (isPhaseFieldEvolution_outer_of_const hUneg hm_neg1 v l2Grad hneg)
  rw [isPhaseFieldEvolution_iff]; rintro x (hx | hx); exacts [hp x hx, hn x hx]

/-- For a $C^1$ second-order correction $\varepsilon^2 \varphi_2(s, \Phi_{d(s),\varepsilon}(w))$,
its time derivative along $x_\varepsilon = y + \varepsilon z \nabla d(t, y)$ is $O(\varepsilon)$. -/
theorem deriv_time_secondOrder_profile_isBigO {d : ℝ → E3 → ℝ} {δ t : ℝ} (hδ : 0 < δ)
    (hcont : Continuous (d t)) (hC2 : ContDiffOn ℝ 2 (d t) (openTube (d t) δ))
    (heik : IsEikonalOn (d t) (openTube (d t) δ)) {y : E3} (hy : y ∈ levelSet (d t) 0) (z : ℝ)
    (hd_t : ∀ w ∈ openTube (d t) δ, DifferentiableAt ℝ (fun s ↦ d s w) t)
    (hgrad_t : ∀ w ∈ openTube (d t) δ, DifferentiableAt ℝ (fun s ↦ gradient (d s) w) t)
    (hV_bdd : (fun ε : ℝ ↦ normalVelocity d t (normalRay (d t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgt_bdd : (fun ε : ℝ ↦ deriv (fun s ↦ gradient (d s) (normalRay (d t) y (ε * z))) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    {φ₂ : ℝ → E3 × ℝ → ℝ} (hφ₂ : ContDiff ℝ 1 (Function.uncurry φ₂)) :
    (fun ε : ℝ ↦ deriv (fun s ↦ ε ^ 2 * φ₂ s (interfacialCoord (d s) ε
        (normalRay (d t) y (ε * z)))) t) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  set x : ℝ → E3 := fun ε ↦ normalRay (d t) y (ε * z)
  have hq_diff := hφ₂.differentiable one_ne_zero (t, (y, z))
  set a₁ := deriv (fun s ↦ φ₂ s (y, z)) t
  set g_y := gradient (fun p ↦ φ₂ t (p, z)) y
  set a_z := deriv (fun r ↦ φ₂ t (y, r)) z
  have hP_bdd : (fun ε : ℝ ↦ deriv (fun s ↦ closestPointMap (d s) (x ε)) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hν_bdd : (fun ε : ℝ ↦ gradient (d t) (x ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_small_mul_lt hδ z] with ε hε
      rw [heik.2 _ (normalRay_tube_props hδ hcont hC2 heik hy hε).1, norm_one, mul_one]
    have hd_bdd : (fun ε : ℝ ↦ d t (x ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine (isBigO_id_one.const_mul_left z).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_small_mul_lt hδ z] with ε hε
      rw [(normalRay_tube_props hδ hcont hC2 heik hy hε).2.2.1, mul_comm]
    refine (((hV_bdd.smul hν_bdd).sub (hd_bdd.smul hgt_bdd)).congr' ?_
      (Eventually.of_forall fun _ ↦ mul_one _))
    filter_upwards [eventually_small_mul_lt hδ z] with ε hε
    have hm := (normalRay_tube_props hδ hcont hC2 heik hy hε).1
    exact (deriv_time_closestPointMap (hd_t _ hm) (hgrad_t _ hm)).symm
  have ht1 : (fun ε : ℝ ↦ ε ^ 2 * (a₁ + ⟪g_y, deriv (fun s ↦ closestPointMap (d s) (x ε)) t⟫))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul ((isBigO_const_one a₁).add
      ((isBigO_inner (isBigO_const_one g_y) hP_bdd).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ mul_one _)))).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ mul_one _)).trans (isBigO_pow_one_le (by decide : 1 ≤ 2))
  have ht2 : (fun ε : ℝ ↦ ε * (normalVelocity d t (x ε) * a_z)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) _).mul (hV_bdd.const_mul_left a_z)).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ mul_one _)
  refine (ht1.sub ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [normalRay_coord_props hδ hcont hC2 heik hy z] with ε
    ⟨hε, hx_mem, _, hdz, hP_x, hcoord⟩
  have hP_diff : DifferentiableAt ℝ (fun s ↦ closestPointMap (d s) (x ε)) t := by
    rw [show (fun s ↦ closestPointMap (d s) (x ε)) =
        fun s ↦ x ε - d s (x ε) • gradient (d s) (x ε) from
      funext fun s ↦ closestPointMap_def (d s) (x ε)]
    exact (differentiableAt_const _).fun_sub ((hd_t _ hx_mem).fun_smul (hgrad_t _ hx_mem))
  have hdt := deriv_time_comp_interfacialCoord (d := d) (q := φ₂) (ε := ε) (t := t) (x := x ε)
    (hd_t _ hx_mem) hP_diff (by rwa [hcoord])
  rw [deriv_const_mul_field, hdt, hcoord, hP_x, hdz]
  dsimp only [a₁, g_y, a_z]; field_simp [hε.ne']

/-- Leading-order $\varepsilon^{-1}$ inner expansion of
$\partial_t \varphi_\varepsilon + \langle v_\varepsilon, \nabla\varphi_\varepsilon \rangle$ along
$x_\varepsilon = y + \varepsilon z \nabla d(t, y)$: equals
$\varepsilon^{-1}(-V_\nu(t, y) + \langle v_0(t, y), \nabla d(t, y) \rangle) q'(z) + O(1)$. -/
theorem phaseField_advection_lhs_isBigO {d : ℝ → E3 → ℝ} {δ t : ℝ} (hδ : 0 < δ)
    (hcont : Continuous (d t)) (hC2 : ContDiffOn ℝ 2 (d t) (openTube (d t) δ))
    (heik : IsEikonalOn (d t) (openTube (d t) δ)) {y : E3} (hy : y ∈ levelSet (d t) 0) (z : ℝ)
    (hd_t : ∀ w ∈ openTube (d t) δ, DifferentiableAt ℝ (fun s ↦ d s w) t)
    (hV_diff : DifferentiableAt ℝ (normalVelocity d t) y)
    {φ rem : ℝ → ℝ → E3 → ℝ}
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      φ ε s (normalRay (d t) y (ε * z)) =
        optimalProfile (d s (normalRay (d t) y (ε * z)) / ε) +
          rem ε s (normalRay (d t) y (ε * z)))
    (hrem_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ rem ε s (normalRay (d t) y (ε * z))) t)
    (hrem_dt : (fun ε : ℝ ↦ deriv (fun s ↦ rem ε s (normalRay (d t) y (ε * z))) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgrad : (fun ε : ℝ ↦ gradient (φ ε t) (normalRay (d t) y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient (d t) (normalRay (d t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    {v : ℝ → ℝ → E3 → E3} {v₀ : ℝ → E3 → E3} (hv₀_diff : DifferentiableAt ℝ (v₀ t) y)
    (hv : (fun ε : ℝ ↦ v ε t (normalRay (d t) y (ε * z)) - v₀ t (normalRay (d t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ deriv (fun s ↦ φ ε s (normalRay (d t) y (ε * z))) t +
        ⟪v ε t (normalRay (d t) y (ε * z)), gradient (φ ε t) (normalRay (d t) y (ε * z))⟫ -
        ε⁻¹ * (-normalVelocity d t y + ⟪v₀ t y, gradient (d t) y⟫) * optimalProfileDeriv z)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set x : ℝ → E3 := fun ε ↦ normalRay (d t) y (ε * z)
  have hV_ray : (fun ε : ℝ ↦ -ε⁻¹ * normalVelocity d t (x ε) * optimalProfileDeriv z +
        ε⁻¹ * normalVelocity d t y * optimalProfileDeriv z)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_inv_mul (differentiableAt_normalRay_sub_isBigO (d t) z hV_diff)
      (c := -optimalProfileDeriv z)).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hv_y : (fun ε : ℝ ↦ v ε t (x ε) - v₀ t y) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (hv.add (differentiableAt_normalRay_sub_isBigO (d t) z hv₀_diff)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [x]; abel) EventuallyEq.rfl
  have hv_bdd : (fun ε : ℝ ↦ v ε t (x ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hv_y.trans isBigO_id_one).add (isBigO_const_one (v₀ t y))).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hadv1 := (isBigO_inner hv_bdd hgrad).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ mul_one _)
  have hadv2 := isBigO_inv_mul (c := optimalProfileDeriv z)
    ((isBigO_inner hv_y (isBigO_const_one (gradient (d t) y))).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _))
  refine (((hV_ray.add hrem_dt).add hadv1).add hadv2).congr' ?_ EventuallyEq.rfl
  filter_upwards [normalRay_coord_props hδ hcont hC2 heik hy z, hdecomp, hrem_diff] with
    ε ⟨_, hx_mem, hg_eq, hdz, _, _⟩ hdec hrd
  have hdiv : HasDerivAt (fun s ↦ d s (x ε) / ε) (ε⁻¹ * deriv (fun s ↦ d s (x ε)) t) t := by
    rw [show (fun s ↦ d s (x ε) / ε) = fun s ↦ ε⁻¹ * d s (x ε) from
      funext fun s ↦ div_eq_inv_mul _ _]
    exact (hd_t _ hx_mem).hasDerivAt.const_mul ε⁻¹
  have hopt_hd : HasDerivAt (fun s ↦ optimalProfile (d s (x ε) / ε))
      (-ε⁻¹ * normalVelocity d t (x ε) * optimalProfileDeriv z) t := by
    refine ((by rw [hdz]; exact hasDerivAt_optimalProfile z :
      HasDerivAt optimalProfile _ (d t (x ε) / ε)).comp t hdiv).congr_deriv ?_
    rw [normalVelocity_def]; ring
  rw [Filter.EventuallyEq.deriv_eq hdec,
    (hopt_hd.fun_add hrd.hasDerivAt).deriv, hg_eq]
  dsimp only [x]; rw [inner_sub_right, real_inner_smul_right, inner_sub_left]; ring

/-- Exact Euclidean norm-square expansion of
$\varepsilon^{-1} f_{-1} + f_0 + \varepsilon f_1 + \varepsilon^2 f_2$ in $\mathbb{R}^3$. -/
theorem laurent_vec_norm_sq_eq (fNeg1 f0 f1 f2 : E3) {ε : ℝ} (hε : ε ≠ 0) :
    ‖ε⁻¹ • fNeg1 + f0 + ε • f1 + ε ^ 2 • f2‖ ^ 2 =
      (ε⁻¹) ^ 2 * ‖fNeg1‖ ^ 2 + 2 * ε⁻¹ * ⟪fNeg1, f0⟫ + (‖f0‖ ^ 2 + 2 * ⟪fNeg1, f1⟫) +
        ε * (2 * ⟪fNeg1, f2⟫ + 2 * ⟪f0, f1⟫) + ε ^ 2 * (‖f1‖ ^ 2 + 2 * ⟪f0, f2⟫) +
        ε ^ 3 * (2 * ⟪f1, f2⟫) + ε ^ 4 * ‖f2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm f0 fNeg1, real_inner_comm f1 fNeg1, real_inner_comm f1 f0,
    real_inner_comm f2 fNeg1, real_inner_comm f2 f0, real_inner_comm f2 f1]
  field_simp [hε]; ring

/-- Counterexample in $\mathbb{R}^3$ showing that omitting `2` on $\langle f_{-1}, f_1 \rangle$
shifts the $O(1)$ coefficient of $\|\varepsilon^{-1} f_{-1} + \varepsilon f_1\|^2$ by $1 \ne 0$. -/
theorem erratum_mobility_grad_sq_coeff_zero_counterexample :
    let e0 : E3 := stdBasisVec 0
    (‖(0 : E3)‖ ^ 2 + 2 * ⟪e0, e0⟫ ≠ ‖(0 : E3)‖ ^ 2 + ⟪e0, e0⟫) ∧
      ∀ ε : ℝ, ε ≠ 0 →
        ‖ε⁻¹ • e0 + ε • e0‖ ^ 2 ≠
          (ε⁻¹) ^ 2 * ‖e0‖ ^ 2 + ⟪e0, e0⟫ + ε ^ 2 * ‖e0‖ ^ 2 := by
  dsimp only
  have hn : ‖stdBasisVec (d := 3) 0‖ = 1 := norm_stdBasisVec 0
  have hi : ⟪stdBasisVec (d := 3) 0, stdBasisVec (d := 3) 0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  refine ⟨by rw [norm_zero, hi]; norm_num, fun ε hε h ↦ ?_⟩
  have hexp := laurent_vec_norm_sq_eq (stdBasisVec 0) 0 (stdBasisVec 0) 0 hε
  simp only [add_zero, smul_zero, norm_zero, inner_zero_left, inner_zero_right, mul_zero,
    zero_pow two_ne_zero, zero_add, hn, hi, one_pow, mul_one] at hexp h
  linarith

/-- Coarea rescaling of the space-time energy-dissipation gradient bound:
$\varepsilon^\alpha \int_0^T \int_{T_\delta(S(t))} \|F_\varepsilon\|^2\,dx\,dt = O(1)$ implies
$\int_0^T \int_{-\delta/\varepsilon}^{\delta/\varepsilon} \int_{\{d(t)=\varepsilon z\}}
\|F_\varepsilon\|^2\,d\mathcal{H}^2\,dz\,dt = O(\varepsilon^{-\alpha-1})$. -/
theorem rescaled_tube_time_integral_isBigO {d : ℝ → E3 → ℝ} {T δ α : ℝ}
    (hcont : ∀ t ∈ Ioo 0 T, Continuous (d t))
    (heik : ∀ t ∈ Ioo 0 T, IsEikonalOn (d t) (openTube (d t) δ))
    {F : ℝ → ℝ → E3 → E3}
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T,
      IntegrableOn (fun x ↦ ‖F ε t x‖ ^ 2) (openTube (d t) δ))
    (hbound : (fun ε : ℝ ↦ ε ^ α *
        ∫ t in Ioo 0 T, ∫ x in openTube (d t) δ, ‖F ε t x‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ z in Ioo (-(δ / ε)) (δ / ε),
        ∫ x in levelSet (d t) (ε * z), ‖F ε t x‖ ^ 2 ∂μHE[2])
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-α - 1)) := by
  refine ((isBigO_refl (fun ε : ℝ ↦ ε ^ (-α - 1)) _).mul hbound).congr' ?_
    (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [self_mem_nhdsWithin, hint] with ε (hε : 0 < ε) hint_ε
  have hmul : ε ^ (-α - 1) * (ε ^ α *
        ∫ t in Ioo 0 T, ∫ x in openTube (d t) δ, ‖F ε t x‖ ^ 2) =
      ε⁻¹ * ∫ t in Ioo 0 T, ∫ x in openTube (d t) δ, ‖F ε t x‖ ^ 2 := by
    rw [← mul_assoc, ← Real.rpow_add hε, show -α - 1 + α = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [hmul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    tubular_coarea_rescaled (hcont t ht) (heik t ht) hε (hint_ε t ht)

/-- Measure-space Laurent vector elimination:
$F_\varepsilon = \varepsilon^{-1} f_{-1} + r_\varepsilon$ with
$\int \|r_\varepsilon\|^2 = O(1)$ and $\int \|F_\varepsilon\|^2 = O(\varepsilon^{-\alpha-1})$
($\alpha < 1$) forces $f_{-1} = 0$ $\mu$-a.e. -/
theorem laurent_vec_negOne_ae_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α : ℝ} (hα : α < 1) {F rem : ℝ → X → E3} {fNeg1 : X → E3}
    (hf1 : Integrable (fun w ↦ ‖fNeg1 w‖ ^ 2) μ)
    (hF_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun w ↦ ‖F ε w‖ ^ 2) μ)
    (hrem_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun w ↦ ‖rem ε w‖ ^ 2) μ)
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂μ, F ε w = ε⁻¹ • fNeg1 w + rem ε w)
    (hrem : (fun ε : ℝ ↦ ∫ w, ‖rem ε w‖ ^ 2 ∂μ) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hF : (fun ε : ℝ ↦ ∫ w, ‖F ε w‖ ^ 2 ∂μ) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-α - 1))) :
    fNeg1 =ᵐ[μ] 0 := by
  have h1 : (fun ε : ℝ ↦ 2 * (ε ^ 2 * ∫ w, ‖F ε w‖ ^ 2 ∂μ))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (1 - α)) := by
    refine (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul hF).const_mul_left 2).congr'
      (Eventually.of_forall fun _ ↦ by ring) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; congr 1; push_cast; ring
  have h2 : (fun ε : ℝ ↦ 2 * (ε ^ 2 * ∫ w, ‖rem ε w‖ ^ 2 ∂μ))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (2 : ℝ)) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul hrem).const_mul_left 2).congr'
      (Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_one, ← Real.rpow_natCast]; norm_num)
  have hB_lim : Tendsto (fun ε : ℝ ↦ 2 * (ε ^ 2 * ∫ w, ‖F ε w‖ ^ 2 ∂μ) +
      2 * (ε ^ 2 * ∫ w, ‖rem ε w‖ ^ 2 ∂μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [add_zero] using (tendsto_zero_of_isBigO_rpow (by linarith : 0 < 1 - α) h1).add
      (tendsto_zero_of_isBigO_rpow zero_lt_two h2)
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ w, ‖fNeg1 w‖ ^ 2 ∂μ ≤
      2 * (ε ^ 2 * ∫ w, ‖F ε w‖ ^ 2 ∂μ) + 2 * (ε ^ 2 * ∫ w, ‖rem ε w‖ ^ 2 ∂μ) := by
    filter_upwards [self_mem_nhdsWithin, hF_int, hrem_int, hdecomp] with ε (hε : 0 < ε) hFi hri hd
    have hint := integral_mono_ae hf1 ((hFi.const_mul (2 * ε ^ 2)).add (hri.const_mul (2 * ε ^ 2)))
      (hd.mono fun w hw ↦ norm_sq_le_two_mul_norm_sq_add hε hw)
    dsimp only [Pi.add_apply] at hint
    rw [integral_add (hFi.const_mul _) (hri.const_mul _), integral_const_mul,
      integral_const_mul] at hint
    linarith
  have hzero : ∫ w, ‖fNeg1 w‖ ^ 2 ∂μ = 0 :=
    le_antisymm (ge_of_tendsto hB_lim hle) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf1).mp hzero).mono
    fun _ hw ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hw)

/-- Tubular energy-dissipation elimination of $\hat f_{-1}$: for $\alpha < 1$, an
$O(\varepsilon^{-\alpha})$ space-time $L^2$ gradient bound forces the $\varepsilon^{-1}$ Laurent
coefficient $\hat f_{-1}$ to vanish in $L^2$ on every bounded $z$-window $(-Z, Z)$. -/
theorem tube_energy_grad_negOne_ae_eq_zero {d : ℝ → E3 → ℝ} {T δ α : ℝ}
    (hδ : 0 < δ) (hα : α < 1)
    (hcont : ∀ t ∈ Ioo 0 T, Continuous (d t))
    (hC2 : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (d t) (openTube (d t) δ))
    (heik : ∀ t ∈ Ioo 0 T, IsEikonalOn (d t) (openTube (d t) δ))
    (hcomp : ∀ t ∈ Ioo 0 T, IsCompact (levelSet (d t) 0))
    {C_K : ℝ}
    (hcurv : ∀ t ∈ Ioo 0 T, ∀ x ∈ levelSet (d t) 0,
      |extMeanCurv (d t) x| ≤ C_K ∧ |extGaussCurv (d t) x| ≤ C_K)
    {F : ℝ → ℝ → E3 → E3} {fNeg1 : ℝ → E3 → ℝ → E3} {rem : ℝ → ℝ → E3 → ℝ → E3}
    (hF_tube_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T,
      IntegrableOn (fun x ↦ ‖F ε t x‖ ^ 2) (openTube (d t) δ))
    (hF_time_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦ ∫ x in openTube (d t) δ, ‖F ε t x‖ ^ 2) (Ioo 0 T))
    (hbound : (fun ε : ℝ ↦ ε ^ α *
        ∫ t in Ioo 0 T, ∫ x in openTube (d t) δ, ‖F ε t x‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    {Z : ℝ}
    (hf1_surf : ∀ t ∈ Ioo 0 T, ∀ z ∈ Ioo (-Z) Z,
      IntegrableOn (fun x ↦ ‖fNeg1 t x z‖ ^ 2) (levelSet (d t) 0) μHE[2])
    (hf1_z : ∀ t ∈ Ioo 0 T,
      IntegrableOn (fun z ↦ ∫ x in levelSet (d t) 0, ‖fNeg1 t x z‖ ^ 2 ∂μHE[2]) (Ioo (-Z) Z))
    (hf1_t : IntegrableOn (fun t ↦ ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖fNeg1 t x z‖ ^ 2 ∂μHE[2]) (Ioo 0 T))
    (hrem_surf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ z ∈ Ioo (-Z) Z,
      IntegrableOn (fun x ↦ ‖rem ε t x z‖ ^ 2) (levelSet (d t) 0) μHE[2])
    (hrem_z : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T,
      IntegrableOn (fun z ↦ ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2]) (Ioo (-Z) Z))
    (hrem_t : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2]) (Ioo 0 T))
    (hrem_bdd : (fun ε : ℝ ↦ ∫ t in Ioo 0 T, ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2])
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo 0 T, ∀ z ∈ Ioo (-Z) Z,
      ∀ x ∈ levelSet (d t) 0,
        F ε t (normalRay (d t) x (ε * z)) = ε⁻¹ • fNeg1 t x z + rem ε t x z) :
    ∫ t in Ioo 0 T, ∫ z in Ioo (-Z) Z,
      ∫ x in levelSet (d t) 0, ‖fNeg1 t x z‖ ^ 2 ∂μHE[2] = 0 := by
  have h1 : (fun ε : ℝ ↦ 4 * (ε ^ 2 * ∫ t in Ioo 0 T, ∫ z in Ioo (-(δ / ε)) (δ / ε),
        ∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2]))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (1 - α)) := by
    refine (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul
      (rescaled_tube_time_integral_isBigO hcont heik hF_tube_int hbound)).const_mul_left 4).congr'
      (Eventually.of_forall fun _ ↦ by ring) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; congr 1; push_cast; ring
  have h2 : (fun ε : ℝ ↦ 2 * (ε ^ 2 * ∫ t in Ioo 0 T, ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2]))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (2 : ℝ)) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul hrem_bdd).const_mul_left 2).congr'
      (Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_one, ← Real.rpow_natCast]; norm_num)
  have hB_lim : Tendsto (fun ε : ℝ ↦
      4 * (ε ^ 2 * ∫ t in Ioo 0 T, ∫ z in Ioo (-(δ / ε)) (δ / ε),
        ∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2]) +
      2 * (ε ^ 2 * ∫ t in Ioo 0 T, ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2])) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [add_zero] using (tendsto_zero_of_isBigO_rpow (by linarith : 0 < 1 - α) h1).add
      (tendsto_zero_of_isBigO_rpow zero_lt_two h2)
  have hsmall_J : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (ε * |Z|) * |C_K| + (ε * |Z|) ^ 2 * |C_K| ≤ 1 / 2 := by
    let fJ : ℝ → ℝ := fun ε ↦ (ε * |Z|) * |C_K| + (ε * |Z|) ^ 2 * |C_K|
    have hcontJ : ContinuousAt fJ 0 := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (hcontJ.eventually (gt_mem_nhds
      (show fJ 0 < 1 / 2 by simp [fJ])))] with _ h
    exact h.le
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in Ioo 0 T, ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖fNeg1 t x z‖ ^ 2 ∂μHE[2] ≤
      4 * (ε ^ 2 * ∫ t in Ioo 0 T, ∫ z in Ioo (-(δ / ε)) (δ / ε),
        ∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2]) +
      2 * (ε ^ 2 * ∫ t in Ioo 0 T, ∫ z in Ioo (-Z) Z,
        ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2]) := by
    filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ |Z|, hsmall_J, hF_tube_int,
      hF_time_int, hrem_surf, hrem_z, hrem_t, hdecomp] with
      ε (hε : 0 < ε) hεδ hεJ hFt_int hFtime_int hrem_s hrem_zi hrem_ti hdec
    have hεδ' : ε * |Z| < δ := by rwa [abs_of_nonneg (mul_nonneg hε.le (abs_nonneg Z))] at hεδ
    have hZ_sub : Ioo (-Z) Z ⊆ Ioo (-(δ / ε)) (δ / ε) := fun z hz ↦ by
      have hlt : |z| < |Z| := (abs_lt.mpr hz).trans_le (le_abs_self Z)
      exact ⟨by rw [neg_lt, lt_div_iff₀' hε]; nlinarith [neg_abs_le z],
        by rw [lt_div_iff₀' hε]; nlinarith [le_abs_self z]⟩
    have ht_le : ∀ t ∈ Ioo 0 T,
        ∫ z in Ioo (-Z) Z, ∫ x in levelSet (d t) 0, ‖fNeg1 t x z‖ ^ 2 ∂μHE[2] ≤
        4 * ε ^ 2 * (∫ z in Ioo (-(δ / ε)) (δ / ε),
          ∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2]) +
        2 * ε ^ 2 * (∫ z in Ioo (-Z) Z,
          ∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2]) := by
      intro t ht
      have hU_meas := (isOpen_openTube (hcont t ht) δ).measurableSet
      have hqm : QuasiMeasurePreserving (fun z : ℝ ↦ ε * z) volume volume := by
        refine ⟨(measurable_const_mul ε).aemeasurable,
          Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
        rw [Measure.map_apply (measurable_const_mul ε) hs]
        change volume ((fun z : ℝ ↦ ε • z) ⁻¹' s) = 0
        rw [Measure.addHaar_preimage_smul volume hε.ne' s, h0, mul_zero]
      have hbig_int : IntegrableOn
          (fun z ↦ ∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2])
          (Ioo (-(δ / ε)) (δ / ε)) := by
        have hcomp_mul := (integrable_comp_mul_left_iff _ hε.ne').mpr
          ((integrable_indicator_iff measurableSet_Ioo).mpr
            (integrableOn_levelSet_integral (heik t ht) hU_meas Subset.rfl (hFt_int t ht)))
        rw [← integrable_indicator_iff measurableSet_Ioo]
        refine hcomp_mul.congr (Eventually.of_forall fun z ↦ ?_)
        have hiff : ε * z ∈ Ioo (-δ) δ ↔ z ∈ Ioo (-(δ / ε)) (δ / ε) := by
          rw [mem_Ioo, mem_Ioo, ← neg_div, div_lt_iff₀' hε, lt_div_iff₀' hε]
        dsimp only; by_cases hz : z ∈ Ioo (-(δ / ε)) (δ / ε)
        · rw [indicator_of_mem (hiff.mpr hz), indicator_of_mem hz,
            inter_eq_right.mpr (levelSet_subset_openTube (abs_lt.mpr (hiff.mpr hz)))]
        · rw [indicator_of_notMem (mt hiff.mp hz), indicator_of_notMem hz]
      have hz_ae_le : ∀ᵐ z ∂(volume.restrict (Ioo (-Z) Z)),
          ∫ x in levelSet (d t) 0, ‖fNeg1 t x z‖ ^ 2 ∂μHE[2] ≤
          4 * ε ^ 2 * (∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2]) +
          2 * ε ^ 2 * (∫ x in levelSet (d t) 0, ‖rem ε t x z‖ ^ 2 ∂μHE[2]) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae
          (hqm.ae (ae_integrableOn_levelSet_of_integrableOn (heik t ht) hU_meas Subset.rfl
            (hFt_int t ht)))] with z hz hz_r
        have hrz_Z : |ε * z| ≤ ε * |Z| := by
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_mul_of_nonneg_left ((abs_lt.mpr hz).le.trans (le_abs_self Z)) hε.le
        have hrz : |ε * z| < δ := hrz_Z.trans_lt hεδ'
        have hz_int : IntegrableOn (fun y ↦ ‖F ε t y‖ ^ 2) (levelSet (d t) (ε * z)) μHE[2] := by
          simpa [inter_eq_right.mpr (levelSet_subset_openTube hrz)] using hz_r
        have hpull := (integrableOn_levelSet_iff_integrableOn_levelSet_zero_mul_shiftDet
          (hcont t ht) (hC2 t ht) (heik t ht) (hcomp t ht) hrz _).mp hz_int
        rw [integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet (hcont t ht) (hC2 t ht)
          (heik t ht) (hcomp t ht) hrz, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hpull.const_mul _) ((hrem_s t ht z hz).const_mul _)]
        refine setIntegral_mono_on (hf1_surf t ht z hz)
          ((hpull.const_mul _).add ((hrem_s t ht z hz).const_mul _))
          (isClosed_levelSet (hcont t ht) 0).measurableSet fun x hx ↦ ?_
        have h1_bound := norm_sq_le_two_mul_norm_sq_add hε (hdec t ht z hz x hx)
        obtain ⟨hH, hK⟩ := hcurv t ht x hx
        have hHK1 : |(ε * z) * extMeanCurv (d t) x| ≤ (ε * |Z|) * |C_K| :=
          (abs_mul _ _).trans_le (mul_le_mul hrz_Z (hH.trans (le_abs_self C_K))
            (abs_nonneg _) (by positivity))
        have hHK2 : |(ε * z) ^ 2 * extGaussCurv (d t) x| ≤ (ε * |Z|) ^ 2 * |C_K| := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hrz_Z 2) (hK.trans (le_abs_self C_K))
            (abs_nonneg _) (by positivity)
        have hJ_half : (1 / 2 : ℝ) ≤
            1 - (ε * z) * extMeanCurv (d t) x + (ε * z) ^ 2 * extGaussCurv (d t) x := by
          linarith [(abs_le.mp hHK1).2, (abs_le.mp hHK2).1]
        have hnn : 0 ≤ ε ^ 2 * ‖F ε t (normalRay (d t) x (ε * z))‖ ^ 2 := by positivity
        rw [levelShiftMap_eq_normalRay]; nlinarith
      have h1_z := integral_mono_ae (hf1_z t ht)
        (((hbig_int.mono_set hZ_sub).const_mul (4 * ε ^ 2)).add
          ((hrem_zi t ht).const_mul (2 * ε ^ 2))) hz_ae_le
      dsimp only [Pi.add_apply] at h1_z
      rw [integral_add ((hbig_int.mono_set hZ_sub).const_mul _) ((hrem_zi t ht).const_mul _),
        integral_const_mul, integral_const_mul] at h1_z
      have hmono_Z := setIntegral_mono_set hbig_int
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hZ_sub.eventuallySubset
      nlinarith [sq_nonneg ε]
    have hresc_t_int : IntegrableOn
        (fun t ↦ ∫ z in Ioo (-(δ / ε)) (δ / ε),
          ∫ y in levelSet (d t) (ε * z), ‖F ε t y‖ ^ 2 ∂μHE[2]) (Ioo 0 T) :=
      IntegrableOn.congr_fun (hFtime_int.const_mul ε⁻¹)
        (fun t ht ↦ tubular_coarea_rescaled (hcont t ht) (heik t ht) hε (hFt_int t ht))
        measurableSet_Ioo
    have ht_int_le := setIntegral_mono_on hf1_t
      ((hresc_t_int.const_mul (4 * ε ^ 2)).add (hrem_ti.const_mul (2 * ε ^ 2)))
      measurableSet_Ioo ht_le
    dsimp only [Pi.add_apply] at ht_int_le
    rw [integral_add (hresc_t_int.const_mul _) (hrem_ti.const_mul _), integral_const_mul,
      integral_const_mul] at ht_int_le
    linarith
  exact le_antisymm (ge_of_tendsto hB_lim hle)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Scaling bound on the mobility divergence in stretched interfacial coordinates:
$\mathrm{div}(\varepsilon^\alpha (\hat F \circ \Phi_{d,\varepsilon}))(x_\varepsilon) =
O(\varepsilon^{-1 + \alpha})$ along normal rays. -/
theorem mobility_div_comp_interfacialCoord_isBigO {d : E3 → ℝ} {δ α : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {F : E3 × ℝ → E3} (hF : DifferentiableAt ℝ F (y, z))
    (htan_bdd : (fun ε : ℝ ↦ tangentialDiv d (fun w ↦ F (closestPointMap d w, z))
        (normalRay d y (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ euclideanDiv (fun w ↦ (ε ^ α) • F (interfacialCoord d ε w))
        (normalRay d y (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-1 + α)) := by
  set x : ℝ → E3 := fun ε ↦ normalRay d y (ε * z)
  have hdiv_F : (fun ε : ℝ ↦ euclideanDiv (F ∘ interfacialCoord d ε) (x ε))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
    refine ((isBigO_const_mul_inv ⟪deriv (fun s ↦ F (y, s)) z, gradient d y⟫).add
      (htan_bdd.trans isBigO_one_inv)).congr' ?_ EventuallyEq.rfl
    filter_upwards [normalRay_coord_props hδ hcont hC2 heik hy z] with ε
      ⟨_, hx_mem, hg_eq, hdz, hP_x, hcoord⟩
    rw [euclideanDiv_comp_interfacialCoord hcont hC2 heik hx_mem (by rwa [hcoord]),
      hP_x, hg_eq, hdz]
  refine ((isBigO_refl (fun ε : ℝ ↦ ε ^ α) _).mul hdiv_F).congr' ?_ ?_
  · filter_upwards [normalRay_coord_props hδ hcont hC2 heik hy z] with ε
      ⟨_, hx_mem, _, _, _, hcoord⟩
    have hcomp_diff : DifferentiableAt ℝ (F ∘ interfacialCoord d ε) (x ε) :=
      (by rwa [hcoord] : DifferentiableAt ℝ F (interfacialCoord d ε (x ε))).comp (x ε)
        (differentiableAt_interfacialCoord_of_tube (ε := ε) hcont hC2 hx_mem)
    simpa using (euclideanDiv_smul (g := fun _ : E3 ↦ ε ^ α) (differentiableAt_const _)
      hcomp_diff).symm
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε, add_comm]

/-- Kinematic normal-velocity and Hamilton–Jacobi sharp-interface limit: when $\alpha > 0$ and the
degenerate-mobility right-hand side is $O(\varepsilon^{-1 + \alpha})$ along normal rays, matching
`IsPhaseFieldEvolution` at order $\varepsilon^{-1}$ yields `IsNormalVelocityEvolution S d v₀ t`
and the Hamilton–Jacobi equation $\partial_t d(t, y) + \langle v_0(t, y), \nabla d(t, y) \rangle =
0$ on $S \subseteq \{d(t) = 0\}$. -/
theorem sharp_normalVelocity_and_hamiltonJacobi_limit {S : Set E3} {d : ℝ → E3 → ℝ}
    {δ α t : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hS : S ⊆ levelSet (d t) 0)
    (hcont : Continuous (d t)) (hC2 : ContDiffOn ℝ 2 (d t) (openTube (d t) δ))
    (heik : IsEikonalOn (d t) (openTube (d t) δ)) (z : ℝ)
    (hd_t : ∀ w ∈ openTube (d t) δ, DifferentiableAt ℝ (fun s ↦ d s w) t)
    (hV_diff : ∀ y ∈ S, DifferentiableAt ℝ (normalVelocity d t) y)
    {m : ℝ → ℝ → ℝ} {v : ℝ → ℝ → E3 → E3} {v₀ : ℝ → E3 → E3}
    {φ rem : ℝ → ℝ → E3 → ℝ} {l2Grad : ℝ → E3 → ℝ}
    (hevol : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPhaseFieldEvolution (openTube (d t) δ) (m ε) (v ε) (φ ε) (l2Grad ε) t)
    (hdecomp : ∀ y ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      φ ε s (normalRay (d t) y (ε * z)) =
        optimalProfile (d s (normalRay (d t) y (ε * z)) / ε) +
          rem ε s (normalRay (d t) y (ε * z)))
    (hrem_diff : ∀ y ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ rem ε s (normalRay (d t) y (ε * z))) t)
    (hrem_dt : ∀ y ∈ S, (fun ε : ℝ ↦ deriv (fun s ↦ rem ε s (normalRay (d t) y (ε * z))) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgrad : ∀ y ∈ S, (fun ε : ℝ ↦ gradient (φ ε t) (normalRay (d t) y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient (d t) (normalRay (d t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hv₀_diff : ∀ y ∈ S, DifferentiableAt ℝ (v₀ t) y)
    (hv : ∀ y ∈ S,
      (fun ε : ℝ ↦ v ε t (normalRay (d t) y (ε * z)) - v₀ t (normalRay (d t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hdiv : ∀ y ∈ S, (fun ε : ℝ ↦ euclideanDiv
        (fun u ↦ m ε (φ ε t u) • gradient (l2Grad ε) u) (normalRay (d t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-1 + α))) :
    IsNormalVelocityEvolution S d v₀ t ∧
      ∀ y ∈ S, deriv (fun s ↦ d s y) t + ⟪v₀ t y, gradient (d t) y⟫ = 0 := by
  have hnorm_vel : IsNormalVelocityEvolution S d v₀ t := by
    rw [isNormalVelocityEvolution_iff]; intro y hy
    have hlhs := phaseField_advection_lhs_isBigO hδ hcont hC2 heik (hS hy) z hd_t
      (hV_diff y hy) (hdecomp y hy) (hrem_diff y hy) (hrem_dt y hy) (hgrad y hy)
      (hv₀_diff y hy) (hv y hy)
    have hprod_zero :
        (-normalVelocity d t y + ⟪v₀ t y, gradient (d t) y⟫) * optimalProfileDeriv z = 0 := by
      refine eq_zero_of_inv_mul_isBigO_rpow_add_one hα (hdiv y hy) hlhs.neg_left ?_
      filter_upwards [hevol, eventually_small_mul_lt hδ z] with ε hev hε_lt
      have hpde := (isPhaseFieldEvolution_iff _ _ _ _ _ _).mp hev _
        (normalRay_tube_props hδ hcont hC2 heik (hS hy) hε_lt).1
      linarith
    have hc0 := (mul_eq_zero.mp hprod_zero).resolve_right (optimalProfileDeriv_pos z).ne'
    linarith
  exact ⟨hnorm_vel, (isNormalVelocityEvolution_iff_hamiltonJacobi S d v₀ t).mp hnorm_vel⟩

/-- Simultaneous kinematic normal-velocity and Hamilton–Jacobi sharp-interface limits for both the
cell membrane $\Gamma$ and the cell cortex $\Sigma$ under positive energy-dissipation scaling
$\alpha_M, \alpha_C > 0$. -/
theorem membr_and_cortex_hamiltonJacobi_limit {Γ S_C : Set E3} {dM dC : ℝ → E3 → ℝ}
    {δM δC αM αC t : ℝ} (hδM : 0 < δM) (hδC : 0 < δC) (hαM : 0 < αM) (hαC : 0 < αC)
    (hΓ : Γ ⊆ levelSet (dM t) 0) (hSC : S_C ⊆ levelSet (dC t) 0)
    (hcontM : Continuous (dM t)) (hcontC : Continuous (dC t))
    (hC2M : ContDiffOn ℝ 2 (dM t) (openTube (dM t) δM))
    (hC2C : ContDiffOn ℝ 2 (dC t) (openTube (dC t) δC))
    (heikM : IsEikonalOn (dM t) (openTube (dM t) δM))
    (heikC : IsEikonalOn (dC t) (openTube (dC t) δC)) (z : ℝ)
    (hdM_t : ∀ w ∈ openTube (dM t) δM, DifferentiableAt ℝ (fun s ↦ dM s w) t)
    (hdC_t : ∀ w ∈ openTube (dC t) δC, DifferentiableAt ℝ (fun s ↦ dC s w) t)
    (hVM_diff : ∀ y ∈ Γ, DifferentiableAt ℝ (normalVelocity dM t) y)
    (hVC_diff : ∀ x ∈ S_C, DifferentiableAt ℝ (normalVelocity dC t) x)
    {mM mC : ℝ → ℝ → ℝ} {v : ℝ → ℝ → E3 → E3} {v₀ : ℝ → E3 → E3}
    {φ ψ remM remC : ℝ → ℝ → E3 → ℝ} {l2GradM l2GradC : ℝ → E3 → ℝ}
    (hevolM : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPhaseFieldEvolution (openTube (dM t) δM) (mM ε) (v ε) (φ ε) (l2GradM ε) t)
    (hevolC : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPhaseFieldEvolution (openTube (dC t) δC) (mC ε) (v ε) (ψ ε) (l2GradC ε) t)
    (hdecM : ∀ y ∈ Γ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      φ ε s (normalRay (dM t) y (ε * z)) =
        optimalProfile (dM s (normalRay (dM t) y (ε * z)) / ε) +
          remM ε s (normalRay (dM t) y (ε * z)))
    (hdecC : ∀ x ∈ S_C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      ψ ε s (normalRay (dC t) x (ε * z)) =
        optimalProfile (dC s (normalRay (dC t) x (ε * z)) / ε) +
          remC ε s (normalRay (dC t) x (ε * z)))
    (hremM_diff : ∀ y ∈ Γ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ remM ε s (normalRay (dM t) y (ε * z))) t)
    (hremC_diff : ∀ x ∈ S_C, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ remC ε s (normalRay (dC t) x (ε * z))) t)
    (hremM_dt : ∀ y ∈ Γ, (fun ε : ℝ ↦ deriv (fun s ↦ remM ε s (normalRay (dM t) y (ε * z))) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hremC_dt : ∀ x ∈ S_C, (fun ε : ℝ ↦ deriv (fun s ↦ remC ε s (normalRay (dC t) x (ε * z))) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgradM : ∀ y ∈ Γ, (fun ε : ℝ ↦ gradient (φ ε t) (normalRay (dM t) y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient (dM t) (normalRay (dM t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hgradC : ∀ x ∈ S_C, (fun ε : ℝ ↦ gradient (ψ ε t) (normalRay (dC t) x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient (dC t) (normalRay (dC t) x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hv₀M_diff : ∀ y ∈ Γ, DifferentiableAt ℝ (v₀ t) y)
    (hv₀C_diff : ∀ x ∈ S_C, DifferentiableAt ℝ (v₀ t) x)
    (hvM : ∀ y ∈ Γ,
      (fun ε : ℝ ↦ v ε t (normalRay (dM t) y (ε * z)) - v₀ t (normalRay (dM t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hvC : ∀ x ∈ S_C,
      (fun ε : ℝ ↦ v ε t (normalRay (dC t) x (ε * z)) - v₀ t (normalRay (dC t) x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hdivM : ∀ y ∈ Γ, (fun ε : ℝ ↦ euclideanDiv
        (fun u ↦ mM ε (φ ε t u) • gradient (l2GradM ε) u) (normalRay (dM t) y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-1 + αM)))
    (hdivC : ∀ x ∈ S_C, (fun ε : ℝ ↦ euclideanDiv
        (fun u ↦ mC ε (ψ ε t u) • gradient (l2GradC ε) u) (normalRay (dC t) x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-1 + αC))) :
    IsNormalVelocityEvolution Γ dM v₀ t ∧ IsNormalVelocityEvolution S_C dC v₀ t :=
  ⟨(sharp_normalVelocity_and_hamiltonJacobi_limit hδM hαM hΓ hcontM hC2M heikM z hdM_t hVM_diff
      hevolM hdecM hremM_diff hremM_dt hgradM hv₀M_diff hvM hdivM).1,
   (sharp_normalVelocity_and_hamiltonJacobi_limit hδC hαC hSC hcontC hC2C heikC z hdC_t hVC_diff
      hevolC hdecC hremC_diff hremC_dt hgradC hv₀C_diff hvC hdivC).1⟩

end PhaseFieldEvolutionLimit

/-! ### 2. Non-degenerate curved-surface witness on evolving 3D spheres -/

section CurvedSphereWitness

/-- Non-degenerate curved 3D sphere witness for `IsNormalVelocityEvolution` and the
Hamilton–Jacobi equation on the moving sphere $S(0, R_0 + c t)$ ($R_0 + c t > 0$) with radial
velocity $v(t, x) = c\,\|x\|^{-1} x$. -/
theorem expandingSphere_isNormalVelocityEvolution {R₀ c t : ℝ} (hR : 0 < R₀ + c * t) :
    let d : ℝ → E3 → ℝ := fun s x ↦ sphereSignedDist (R₀ + c * s) x
    let v : ℝ → E3 → E3 := fun _ x ↦ c • (‖x‖⁻¹ • x)
    IsNormalVelocityEvolution (levelSet (d t) 0) d v t ∧
      ∀ x ∈ levelSet (d t) 0, normalVelocity d t x = c ∧
        deriv (fun s ↦ d s x) t + ⟪v t x, gradient (d t) x⟫ = 0 := by
  dsimp only
  let d : ℝ → E3 → ℝ := fun s x ↦ sphereSignedDist (R₀ + c * s) x
  let v : ℝ → E3 → E3 := fun _ x ↦ c • (‖x‖⁻¹ • x)
  have hnv : ∀ x ∈ levelSet (d t) 0, normalVelocity d t x = c := fun x _ ↦ by
    have hd : HasDerivAt (fun s ↦ d s x) (-c) t := by
      simpa only [d, sphereSignedDist_apply, mul_one, zero_add, zero_sub] using
        (hasDerivAt_const t ‖x‖).fun_sub
          ((hasDerivAt_const t R₀).fun_add ((hasDerivAt_id' t).const_mul c))
    rw [normalVelocity_def, hd.deriv, neg_neg]
  have hev : IsNormalVelocityEvolution (levelSet (d t) 0) d v t := by
    rw [isNormalVelocityEvolution_iff]; intro x hx
    have hm : x ∈ Metric.sphere (0 : E3) (R₀ + c * t) := by
      change x ∈ levelSet (sphereSignedDist (R₀ + c * t)) 0 at hx
      rwa [levelSet_zero_sphereSignedDist] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hm; linarith
    rw [hnv x hx]; change ⟪c • (‖x‖⁻¹ • x), gradient (sphereSignedDist (R₀ + c * t)) x⟫ = c
    rw [← gradient_sphereSignedDist (R₀ + c * t) hx0, real_inner_smul_left,
      real_inner_self_eq_norm_sq, (isEikonalOn_sphereSignedDist (d := 3) (R₀ + c * t)).2 x hx0,
      one_pow, mul_one]
  exact ⟨hev, fun x hx ↦ ⟨hnv x hx,
    (isNormalVelocityEvolution_iff_hamiltonJacobi (levelSet (d t) 0) d v t).mp hev x hx⟩⟩

end CurvedSphereWitness

end Papers.arxiv_2302_04612
