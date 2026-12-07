module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2303_06265.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2303_06265.BodyApprox
import Papers.arxiv_2303_06265.ConvexEnvelopeReg

/-!
# Global $C^{1,1}_{\mathrm{loc}}$ Approximation of Coercive Convex Functions (`arXiv:2303.06265v2`)

This module formalizes the first part of Section 7 of Daniel Azagra, Anthony Cappello, and
Piotr Hajłasz, *A geometric approach to second-order differentiability of convex functions*
(`arXiv:2303.06265v2`):

- **Coercive global approximation**
  (`Papers.arxiv_2303_06265.exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_coercive`):
  every coercive convex function $f : \mathbb{R}^n \to \mathbb{R}$ can be approximated from above
  by a globally convex $C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$ function $g \ge f$ agreeing with $f$
  outside a set of Lebesgue measure strictly less than $\varepsilon$.
- **Essentially coercive global approximation** (`Papers.arxiv_2303_06265.`
  `exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_isEssentiallyCoercive` and
  `Papers.arxiv_2303_06265.forall_exists_isC11LocOn_volume_lt_iff_isEssentiallyCoercive`):
  for a convex function $f : \mathbb{R}^n \to \mathbb{R}$ not in
  $C^{1,1}_{\mathrm{loc}}(\mathbb{R}^n)$,
  global $C^{1,1}_{\mathrm{loc}}$ Lusin approximation by convex functions is equivalent to
  essential coercivity, and when $f$ is essentially coercive the approximant can be chosen with
  $g \ge f$.

In the proof of Theorem `\label{global theorem for coercive}`, the global second-difference bound
for $\delta_R \le |h| \le R$ uses $M = \sup_{z \in \overline{B}(0, 2R)} |\varphi(z)|$, and choosing
tolerance $\varepsilon / 2^{k+2}$ on the $k$-th ball ($k \ge 0$) yields the strict measure bound
$|\{f \ne g\}| \le \varepsilon / 2 < \varepsilon$ directly.

## Main declarations

- `Papers.arxiv_2303_06265.exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_coercive`
- `Papers.arxiv_2303_06265.`
  `exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_isEssentiallyCoercive`
- `Papers.arxiv_2303_06265.forall_exists_isC11LocOn_volume_lt_iff_isEssentiallyCoercive`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Theorem `\label{global theorem for coercive}` (Section 7, lines 835–838; proof lines 857–934):
  `Papers.arxiv_2303_06265.exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_coercive`.
- Theorem `\label{global theorem}` (Section 1, lines 248–259; proof Section 7, lines 833–838):
  `Papers.arxiv_2303_06265.forall_exists_isC11LocOn_volume_lt_iff_isEssentiallyCoercive`
  (equivalence `(1) ↔ (2)`) and `Papers.arxiv_2303_06265.`
  `exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_isEssentiallyCoercive` ("Moreover" clause).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Local $C^{1,1}$ Regularity and Second-Difference Helpers -/

section LocalHelpers

private lemma isC11LocOn_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    IsC11LocOn U f := by
  refine ⟨hU, hf.of_le (by norm_num), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ f) (ball x r) :=
    (hf.mono hsub).fderiv_of_isOpen isOpen_ball (by norm_num)
  have hloc : LocallyLipschitzOn (ball x r) (fderiv ℝ f) :=
    hfd1.locallyLipschitzOn (convex_ball x r)
  rcases hloc (mem_ball_self hr) with ⟨L, t, ht, hL⟩
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_self hr)] at ht
  obtain ⟨r', hr', hsub'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht (ball_mem_nhds x hr))
  exact ⟨r', hr', (hsub'.trans Set.inter_subset_right).trans hsub, L,
    hL.mono (hsub'.trans Set.inter_subset_left)⟩

private lemma isC11LocOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {u v : E → ℝ} (hu : IsC11LocOn U u) (hv : IsC11LocOn U v) :
    IsC11LocOn U (fun x ↦ u x + v x) := by
  refine ⟨hu.isOpen, hu.contDiffOn.add hv.contDiffOn, fun x hx ↦ ?_⟩
  rcases hu.2.2 x hx with ⟨r₁, hr₁, hsub₁, L₁, hL₁⟩
  rcases hv.2.2 x hx with ⟨r₂, hr₂, hsub₂, L₂, hL₂⟩
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub₁' : ball x r ⊆ ball x r₁ := ball_subset_ball (min_le_left _ _)
  have hsub₂' : ball x r ⊆ ball x r₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨r, hr, hsub₁'.trans hsub₁, L₁ + L₂, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hfdy : fderiv ℝ (fun w ↦ u w + v w) y = fderiv ℝ u y + fderiv ℝ v y :=
    fderiv_fun_add (hu.differentiableAt (hsub₁ (hsub₁' hy)))
      (hv.differentiableAt (hsub₂ (hsub₂' hy)))
  have hfdz : fderiv ℝ (fun w ↦ u w + v w) z = fderiv ℝ u z + fderiv ℝ v z :=
    fderiv_fun_add (hu.differentiableAt (hsub₁ (hsub₁' hz)))
      (hv.differentiableAt (hsub₂ (hsub₂' hz)))
  rw [hfdy, hfdz]
  calc
    dist (fderiv ℝ u y + fderiv ℝ v y) (fderiv ℝ u z + fderiv ℝ v z)
      ≤ dist (fderiv ℝ u y) (fderiv ℝ u z) + dist (fderiv ℝ v y) (fderiv ℝ v z) :=
        dist_add_add_le _ _ _ _
    _ ≤ (L₁ : ℝ) * dist y z + (L₂ : ℝ) * dist y z :=
        add_le_add (hL₁.dist_le_mul y (hsub₁' hy) z (hsub₁' hz))
          (hL₂.dist_le_mul y (hsub₂' hy) z (hsub₂' hz))
    _ = ((L₁ + L₂ : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

private lemma symm_second_diff_le_of_isC11On {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {u : E → ℝ} {L : ℝ≥0}
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hu : DifferentiableOn ℝ u U)
    (hL : LipschitzOnWith L (fderiv ℝ u) U) {x h : E}
    (hx : x ∈ U) (hplus : x + h ∈ U) (hminus : x - h ∈ U) :
    u (x + h) + u (x - h) - 2 * u x ≤ (2 * (L : ℝ)) * ‖h‖ ^ 2 := by
  have h1 := (abs_le.mp (abs_sub_sub_fderiv_le_of_isC11On hU_conv hU_open hu hL hx hplus)).2
  have h2 := (abs_le.mp (abs_sub_sub_fderiv_le_of_isC11On hU_conv hU_open hu hL hx hminus)).2
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel_left, map_neg, norm_neg] at h2
  linarith

private lemma contDiffOn_annulusBarrier_norm {n : ℕ} (k : ℕ) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ annulusBarrier (k + 1) ‖x‖)
      {x : EuclideanSpace ℝ (Fin n) | (k : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (k : ℝ) + 2} := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hk0 : k = 0 := by
      have hlt : (k : ℝ) - 1 < 0 := by simpa using hx.1
      have : (k : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst hk0
    have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ annulusBarrier 1 ‖y‖) =ᶠ[𝓝 0]
        fun _ ↦ (0 : ℝ) := by
      refine Filter.eventuallyEq_of_mem (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one)
        fun y hy ↦ ?_
      have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      have hmem : ‖y‖ ∈ Set.Ioo (((1 : ℕ) : ℝ) - 2) (((1 : ℕ) : ℝ) + 1) := by
        push_cast; exact ⟨by linarith [norm_nonneg y], by linarith⟩
      exact (annulusBarrier_eq_zero_iff hmem).mpr
        ⟨by push_cast; linarith [norm_nonneg y], by push_cast; linarith⟩
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      contDiffAt_id.norm ℝ hx0
    have hmem : ‖x‖ ∈ Set.Ioo (((k + 1 : ℕ) : ℝ) - 2) (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbar_cd : ContDiffAt ℝ 2 (annulusBarrier (k + 1)) ‖x‖ :=
      ((contDiffOn_annulusBarrier (k + 1)).of_le (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hmem)
    exact (hbar_cd.comp x hnorm_cd).contDiffWithinAt

private lemma symm_second_diff_finset_inf' {E ι : Type*} [NormedAddCommGroup E]
    {S : Finset ι} (hS : S.Nonempty) {ψ : ι → E → ℝ} {x h : E} {C : ℝ}
    (hbound : ∀ i ∈ S, ψ i (x + h) + ψ i (x - h) - 2 * ψ i x ≤ C * ‖h‖ ^ 2) :
    S.inf' hS (fun i ↦ ψ i (x + h)) + S.inf' hS (fun i ↦ ψ i (x - h)) -
      2 * S.inf' hS (fun i ↦ ψ i x) ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ ψ i x)
  have h1 : S.inf' hS (fun i ↦ ψ i (x + h)) ≤ ψ i₀ (x + h) :=
    Finset.inf'_le (fun i ↦ ψ i (x + h)) hi₀
  have h2 : S.inf' hS (fun i ↦ ψ i (x - h)) ≤ ψ i₀ (x - h) :=
    Finset.inf'_le (fun i ↦ ψ i (x - h)) hi₀
  linarith [hbound i₀ hi₀]

private lemma continuousAt_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {S : Finset ι} (hS : S.Nonempty) {ψ : ι → X → ℝ} {x₀ : X}
    (hcont : ∀ i ∈ S, ContinuousAt (ψ i) x₀) :
    ContinuousAt (fun x ↦ S.inf' hS (fun i ↦ ψ i x)) x₀ := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hcont a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun x ↦ (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i ↦ ψ i x)) =
        fun x ↦ min (ψ a x) (s.inf' hs (fun i ↦ ψ i x)) := by
      ext x; exact Finset.inf'_cons (H := hs) (f := fun i ↦ ψ i x)
    rw [heq]
    exact (hcont a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hcont i (Finset.mem_cons_of_mem hi))

private lemma local_symm_second_diff_to_ball {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    (hlocal : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ C ≥ 0,
      ∀ x ∈ ball x₀ r, ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ < r →
        φ (x + h) + φ (x - h) - 2 * φ x ≤ C * ‖h‖ ^ 2) :
    ∀ R > 0, ∃ C > 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ h ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
        φ (x + h) + φ (x - h) - 2 * φ x ≤ C * ‖h‖ ^ 2 := by
  choose r hr_pos C hC_nonneg hloc using hlocal
  intro R hR
  obtain ⟨T, hT_cover⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).elim_finite_subcover
      (fun x₀ ↦ ball x₀ (r x₀)) (fun _ ↦ isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_ball_self (hr_pos x)⟩)
  have hT_ne : T.Nonempty := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ⋃ x₀ ∈ T, ball x₀ (r x₀) :=
      hT_cover (mem_closedBall_self hR.le)
    rcases Set.mem_iUnion₂.mp h0 with ⟨x₀, hx₀, _⟩
    exact ⟨x₀, hx₀⟩
  let δ : ℝ := T.inf' hT_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hT_ne).mpr fun x₀ _ ↦ hr_pos x₀
  let C₁ : ℝ := T.sup' hT_ne C
  obtain ⟨zM, -, hzM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ (continuous_abs.comp hφ_cont).continuousOn
  let M : ℝ := |φ zM|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  let C_R : ℝ := max (max C₁ (4 * M / δ ^ 2)) 1
  have hCR_pos : 0 < C_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_R, hCR_pos, fun x hx h hh ↦ ?_⟩
  by_cases hh_lt : ‖h‖ < δ
  · rcases Set.mem_iUnion₂.mp (hT_cover (ball_subset_closedBall hx)) with ⟨x₀, hx₀T, hx_ball⟩
    have hh_r : ‖h‖ < r x₀ := lt_of_lt_of_le hh_lt (Finset.inf'_le r hx₀T)
    have hstep := hloc x₀ x hx_ball h hh_r
    have hCx₀_le : C x₀ ≤ C_R :=
      ((Finset.le_sup' C hx₀T).trans (le_max_left _ _)).trans (le_max_left _ _)
    exact hstep.trans (mul_le_mul_of_nonneg_right hCx₀_le (sq_nonneg ‖h‖))
  · push Not at hh_lt
    have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hh_norm : ‖h‖ < R := mem_ball_zero_iff.mp hh
    have hx_2R : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hplus_2R : x + h ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      rw [mem_closedBall_zero_iff]; exact (norm_add_le x h).trans (by linarith)
    have hminus_2R : x - h ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      rw [mem_closedBall_zero_iff]; exact (norm_sub_le x h).trans (by linarith)
    have hbx : |φ x| ≤ M := hzM hx_2R
    have hbplus : |φ (x + h)| ≤ M := hzM hplus_2R
    have hbminus : |φ (x - h)| ≤ M := hzM hminus_2R
    have h4M : φ (x + h) + φ (x - h) - 2 * φ x ≤ 4 * M := by
      linarith [(abs_le.mp hbx).1, (abs_le.mp hbplus).2, (abs_le.mp hbminus).2]
    have hsq_le : δ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hh_lt 2
    have hcoeff_le : 4 * M / δ ^ 2 ≤ C_R := (le_max_right _ _).trans (le_max_left _ _)
    calc
      φ (x + h) + φ (x - h) - 2 * φ x ≤ 4 * M := h4M
      _ = (4 * M / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
      _ ≤ (4 * M / δ ^ 2) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ ≤ C_R * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖h‖)

/-! ### 2. Annulus Patching Construction -/

private noncomputable def activeIdx {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.floor ‖x‖ + 2)).filter fun k ↦ (k : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (k : ℝ) + 2

private lemma mem_activeIdx_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    k ∈ activeIdx x ↔ (k : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (k : ℝ) + 2 := by
  classical
  simp only [activeIdx, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hlt : (k : ℝ) < (Nat.floor ‖x‖ : ℝ) + 2 := by
    have := Nat.lt_floor_add_one ‖x‖
    linarith [h.1]
  exact_mod_cast hlt

private lemma floor_mem_activeIdx {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Nat.floor ‖x‖ ∈ activeIdx x := by
  rw [mem_activeIdx_iff]
  have h1 : (Nat.floor ‖x‖ : ℝ) ≤ ‖x‖ := Nat.floor_le (norm_nonneg x)
  have h2 : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
  exact ⟨by linarith, by linarith⟩

private lemma activeIdx_nonempty {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (activeIdx x).Nonempty :=
  ⟨Nat.floor ‖x‖, floor_mem_activeIdx x⟩

private lemma exists_ball_activeIdx_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c11 : ∀ k : ℕ, IsC11On (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))) (g k))
    (hfg_le : ∀ k : ℕ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)), f x ≤ g k x)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ r > 0,
      (∀ k ∈ activeIdx x₀, ball x₀ r ⊆ {x | (k : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (k : ℝ) + 2}) ∧
      ∀ x ∈ ball x₀ r,
        (activeIdx x).inf' (activeIdx_nonempty x) (fun k ↦ g k x + annulusBarrier (k + 1) ‖x‖) =
          (activeIdx x₀).inf' (activeIdx_nonempty x₀)
            (fun k ↦ g k x + annulusBarrier (k + 1) ‖x‖) := by
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | (k : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (k : ℝ) + 2}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_sub : ∀ k : ℕ, U k ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)) :=
    fun k x hx ↦ by
      rw [mem_ball_zero_iff]; linarith [hx.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ g k x + annulusBarrier (k + 1) ‖x‖
  have hψ_cont : ∀ k : ℕ, ContinuousOn (ψ k) (U k) := fun k ↦
    ((hg_c11 k).continuousOn.mono (hU_sub k)).add (contDiffOn_annulusBarrier_norm k).continuousOn
  let S₀ : Finset ℕ := activeIdx x₀
  let j₀ : ℕ := Nat.floor ‖x₀‖
  have hj₀ : j₀ ∈ S₀ := floor_mem_activeIdx x₀
  let N₀ : ℕ := Nat.floor ‖x₀‖ + 3
  have hV_nhds : ∀ k : ℕ,
      ∃ V ∈ 𝓝 x₀, (k ∈ S₀ → V ⊆ U k) ∧
        (k ∉ S₀ → ∀ x ∈ V, x ∈ U k → ψ j₀ x ≤ ψ k x) := by
    intro k
    by_cases hkS : k ∈ S₀
    · exact ⟨U k, (hU_open k).mem_nhds (mem_activeIdx_iff.mp hkS), fun _ ↦ Subset.rfl,
        fun h ↦ absurd hkS h⟩
    · have hnotU : ¬ ((k : ℝ) - 1 < ‖x₀‖ ∧ ‖x₀‖ < (k : ℝ) + 2) := by
        simpa only [S₀, mem_activeIdx_iff] using hkS
      have hcont_f : ∀ᶠ x in 𝓝 x₀, f x₀ - 1 ≤ f x :=
        hf_cont.continuousAt.eventually (Ici_mem_nhds (by linarith))
      have hcont_j₀ : ∀ᶠ x in 𝓝 x₀, ψ j₀ x ≤ ψ j₀ x₀ + 1 :=
        ((hψ_cont j₀).continuousAt ((hU_open j₀).mem_nhds (mem_activeIdx_iff.mp hj₀))).eventually
          (Iic_mem_nhds (by linarith))
      let B : ℝ := (ψ j₀ x₀ + 1) - (f x₀ - 1)
      rcases le_or_gt ‖x₀‖ ((k : ℝ) - 1) with hle | hgt
      · rcases lt_or_eq_of_le hle with hlt | heq
        · refine ⟨{x | ‖x‖ < (k : ℝ) - 1},
            (isOpen_lt continuous_norm continuous_const).mem_nhds hlt,
            fun h ↦ absurd h hkS, fun _ x hx hxU ↦ absurd hxU.1 (not_lt.mpr (le_of_lt hx))⟩
        · have hev_bar : ∀ᶠ t in 𝓝[>] ((k : ℝ) - 1), B ≤ annulusBarrier (k + 1) t := by
            have htend := tendsto_annulusBarrier_left (k + 1)
            have hcast : (((k + 1 : ℕ) : ℝ) - 2) = (k : ℝ) - 1 := by push_cast; ring
            rw [hcast] at htend
            exact htend.eventually (Ici_mem_atTop B)
          obtain ⟨b, hb_gt, hb_spec⟩ := (nhdsGT_basis ((k : ℝ) - 1)).eventually_iff.mp hev_bar
          have hlt_b : ∀ᶠ x in 𝓝 x₀, ‖x‖ < b :=
            (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖x₀‖ < b by linarith)
          refine ⟨{x | f x₀ - 1 ≤ f x ∧ ψ j₀ x ≤ ψ j₀ x₀ + 1 ∧ ‖x‖ < b},
            hcont_f.and (hcont_j₀.and hlt_b), fun h ↦ absurd h hkS, fun _ x hx hxU ↦ ?_⟩
          have hbar_ge : B ≤ annulusBarrier (k + 1) ‖x‖ := hb_spec ⟨hxU.1, hx.2.2⟩
          have hfg : f x ≤ g k x := hfg_le k x (hU_sub k hxU)
          dsimp [ψ, B] at hbar_ge ⊢
          linarith [hx.1, hx.2.1]
      · have hge : (k : ℝ) + 2 ≤ ‖x₀‖ := by
          by_contra hlt; exact hnotU ⟨hgt, not_le.mp hlt⟩
        rcases lt_or_eq_of_le hge with hlt | heq
        · refine ⟨{x | (k : ℝ) + 2 < ‖x‖},
            (isOpen_lt continuous_const continuous_norm).mem_nhds hlt,
            fun h ↦ absurd h hkS, fun _ x hx hxU ↦ absurd hxU.2 (not_lt.mpr (le_of_lt hx))⟩
        · have hev_bar : ∀ᶠ t in 𝓝[<] ((k : ℝ) + 2), B ≤ annulusBarrier (k + 1) t := by
            have htend := tendsto_annulusBarrier_right (k + 1)
            have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
            rw [hcast] at htend
            exact htend.eventually (Ici_mem_atTop B)
          obtain ⟨a, ha_lt, ha_spec⟩ := (nhdsLT_basis ((k : ℝ) + 2)).eventually_iff.mp hev_bar
          have hgt_a : ∀ᶠ x in 𝓝 x₀, a < ‖x‖ :=
            (isOpen_lt continuous_const continuous_norm).mem_nhds (show a < ‖x₀‖ by linarith)
          refine ⟨{x | f x₀ - 1 ≤ f x ∧ ψ j₀ x ≤ ψ j₀ x₀ + 1 ∧ a < ‖x‖},
            hcont_f.and (hcont_j₀.and hgt_a), fun h ↦ absurd h hkS, fun _ x hx hxU ↦ ?_⟩
          have hbar_ge : B ≤ annulusBarrier (k + 1) ‖x‖ := ha_spec ⟨hx.2.2, hxU.2⟩
          have hfg : f x ≤ g k x := hfg_le k x (hU_sub k hxU)
          dsimp [ψ, B] at hbar_ge ⊢
          linarith [hx.1, hx.2.1]
  choose V hV_mem hV_in hV_out using hV_nhds
  have hinter_mem : ball x₀ (1 / 2) ∩ ⋂ k ∈ Finset.range N₀, V k ∈ 𝓝 x₀ := by
    refine Filter.inter_mem (ball_mem_nhds x₀ (by norm_num)) ?_
    rw [Filter.biInter_finset_mem]
    exact fun k _ ↦ hV_mem k
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hinter_mem
  have hS₀_range : ∀ k ∈ S₀, k ∈ Finset.range N₀ := fun k hk ↦ by
    rw [Finset.mem_range]
    have hkU : (k : ℝ) - 1 < ‖x₀‖ := (mem_activeIdx_iff.mp hk).1
    have hfl : ‖x₀‖ < (Nat.floor ‖x₀‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x₀‖
    have : (k : ℝ) < (N₀ : ℝ) := by dsimp [N₀]; push_cast; linarith
    exact_mod_cast this
  have hball_sub_U : ∀ k ∈ S₀, ball x₀ r ⊆ U k := fun k hk x hx ↦
    hV_in k hk (Set.mem_iInter₂.mp (hr_sub hx).2 k (hS₀_range k hk))
  refine ⟨r, hr_pos, hball_sub_U, fun x hx ↦ ?_⟩
  have hS₀_sub : S₀ ⊆ activeIdx x := fun k hk ↦
    mem_activeIdx_iff.mpr (hball_sub_U k hk hx)
  have hact_range : ∀ k ∈ activeIdx x, k ∈ Finset.range N₀ := fun k hk ↦ by
    rw [Finset.mem_range]
    have hx_half : ‖x - x₀‖ < 1 / 2 := by
      simpa only [mem_ball, dist_eq_norm] using (hr_sub hx).1
    have hx_norm : ‖x‖ < ‖x₀‖ + 1 / 2 := by
      have := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith
    have hkU : (k : ℝ) - 1 < ‖x‖ := (mem_activeIdx_iff.mp hk).1
    have hfl : ‖x₀‖ < (Nat.floor ‖x₀‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x₀‖
    have : (k : ℝ) < (N₀ : ℝ) := by dsimp [N₀]; push_cast; linarith
    exact_mod_cast this
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' (activeIdx_nonempty x₀) _ fun k hk ↦
      Finset.inf'_le (fun j ↦ ψ j x) (hS₀_sub hk)
  · refine Finset.le_inf' (activeIdx_nonempty x) _ fun k hk ↦ ?_
    by_cases hkS : k ∈ S₀
    · exact Finset.inf'_le (fun j ↦ ψ j x) hkS
    · have hle : ψ j₀ x ≤ ψ k x :=
        hV_out k hkS x (Set.mem_iInter₂.mp (hr_sub hx).2 k (hact_range k hk))
          (mem_activeIdx_iff.mp hk)
      exact (Finset.inf'_le (fun j ↦ ψ j x) hj₀).trans hle

private lemma exists_patched_minorant {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    (g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_c11 : ∀ k : ℕ, IsC11On (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))) (g k))
    (hfg_le : ∀ k : ℕ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)), f x ≤ g k x) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous φ ∧
      (∀ x, f x ≤ φ x) ∧
      (∀ k : ℕ, ∀ x, (k : ℝ) ≤ ‖x‖ → ‖x‖ ≤ (k : ℝ) + 1 → φ x ≤ g k x) ∧
      (∀ x₀, ∃ r > 0, ∃ C ≥ 0, ∀ x ∈ ball x₀ r, ∀ h, ‖h‖ < r →
        φ (x + h) + φ (x - h) - 2 * φ x ≤ C * ‖h‖ ^ 2) := by
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | (k : ℝ) - 1 < ‖x‖ ∧ ‖x‖ < (k : ℝ) + 2}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_sub : ∀ k : ℕ, U k ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)) :=
    fun k x hx ↦ by
      rw [mem_ball_zero_iff]; linarith [hx.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ g k x + annulusBarrier (k + 1) ‖x‖
  have hψ_c11loc : ∀ k : ℕ, IsC11LocOn (U k) (ψ k) := fun k ↦
    isC11LocOn_add ((hg_c11 k).isC11LocOn.mono (hU_open k) (hU_sub k))
      (isC11LocOn_of_contDiffOn_two (hU_open k) (contDiffOn_annulusBarrier_norm k))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (activeIdx x).inf' (activeIdx_nonempty x) (ψ · x)
  have hf_le_φ : ∀ x, f x ≤ φ x := fun x ↦ by
    refine Finset.le_inf' (activeIdx_nonempty x) _ fun k hk ↦ ?_
    have hxU : x ∈ U k := mem_activeIdx_iff.mp hk
    have hbar_nonneg : 0 ≤ annulusBarrier (k + 1) ‖x‖ :=
      annulusBarrier_nonneg (by push_cast; exact ⟨by linarith [hxU.1], by linarith [hxU.2]⟩)
    linarith [hfg_le k x (hU_sub k hxU)]
  have hφ_le_g : ∀ k : ℕ, ∀ x, (k : ℝ) ≤ ‖x‖ → ‖x‖ ≤ (k : ℝ) + 1 → φ x ≤ g k x :=
    fun k x hlo hhi ↦ by
      have hk : k ∈ activeIdx x := mem_activeIdx_iff.mpr ⟨by linarith, by linarith⟩
      have hbar0 : annulusBarrier (k + 1) ‖x‖ = 0 :=
        (annulusBarrier_eq_zero_iff
          (by push_cast; exact ⟨by linarith, by linarith⟩)).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
      calc
        φ x ≤ ψ k x := Finset.inf'_le (fun j ↦ ψ j x) hk
        _ = g k x := by simp [ψ, hbar0]
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    obtain ⟨r, hr_pos, hsub, heq⟩ := exists_ball_activeIdx_eq hf_cont hg_c11 hfg_le x₀
    have hinf_cont : ContinuousAt
        (fun x ↦ (activeIdx x₀).inf' (activeIdx_nonempty x₀) (fun k ↦ ψ k x)) x₀ :=
      continuousAt_finset_inf' (activeIdx_nonempty x₀) fun k hk ↦
        (hψ_c11loc k).continuousOn.continuousAt
          ((hU_open k).mem_nhds (hsub k hk (mem_ball_self hr_pos)))
    exact hinf_cont.congr (Filter.eventuallyEq_of_mem (ball_mem_nhds x₀ hr_pos)
      fun x hx ↦ (heq x hx).symm)
  have hφ_local : ∀ x₀, ∃ r > 0, ∃ C ≥ 0, ∀ x ∈ ball x₀ r, ∀ h, ‖h‖ < r →
      φ (x + h) + φ (x - h) - 2 * φ x ≤ C * ‖h‖ ^ 2 := by
    intro x₀
    obtain ⟨r₀, hr₀_pos, -, heq₀⟩ := exists_ball_activeIdx_eq hf_cont hg_c11 hfg_le x₀
    have hloc_k : ∀ k : ℕ, ∃ r_k > 0, ∃ L_k : ℝ≥0,
        k ∈ activeIdx x₀ →
          ball x₀ r_k ⊆ U k ∧ LipschitzOnWith L_k (fderiv ℝ (ψ k)) (ball x₀ r_k) := by
      intro k
      by_cases hk : k ∈ activeIdx x₀
      · rcases (hψ_c11loc k).2.2 x₀ (mem_activeIdx_iff.mp hk) with ⟨rk, hrk, hsubk, Lk, hLk⟩
        exact ⟨rk, hrk, Lk, fun _ ↦ ⟨hsubk, hLk⟩⟩
      · exact ⟨1, zero_lt_one, 0, fun h ↦ absurd h hk⟩
    choose rk hrk_pos Lk hLk_spec using hloc_k
    let r₁ : ℝ := min r₀ ((activeIdx x₀).inf' (activeIdx_nonempty x₀) rk)
    have hr₁_pos : 0 < r₁ :=
      lt_min hr₀_pos ((Finset.lt_inf'_iff (activeIdx_nonempty x₀)).mpr fun k _ ↦ hrk_pos k)
    let Lmax : ℝ≥0 := (activeIdx x₀).sup' (activeIdx_nonempty x₀) Lk
    refine ⟨r₁ / 2, half_pos hr₁_pos, 2 * (Lmax : ℝ), by positivity, fun x hx h hh ↦ ?_⟩
    have hx_dist : ‖x - x₀‖ < r₁ / 2 := by simpa only [mem_ball, dist_eq_norm] using hx
    have hx_r₁ : x ∈ ball x₀ r₁ := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hplus_r₁ : x + h ∈ ball x₀ r₁ := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖x + h - x₀‖ ≤ ‖x - x₀‖ + ‖h‖ := by
        simpa only [add_sub_right_comm] using norm_add_le (x - x₀) h
      linarith
    have hminus_r₁ : x - h ∈ ball x₀ r₁ := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖x - h - x₀‖ ≤ ‖x - x₀‖ + ‖h‖ := by
        simpa only [sub_right_comm] using norm_sub_le (x - x₀) h
      linarith
    have hr₁_le_r₀ : ball x₀ r₁ ⊆ ball x₀ r₀ := ball_subset_ball (min_le_left _ _)
    dsimp only [φ, ψ]
    rw [heq₀ (x + h) (hr₁_le_r₀ hplus_r₁), heq₀ (x - h) (hr₁_le_r₀ hminus_r₁),
      heq₀ x (hr₁_le_r₀ hx_r₁)]
    refine symm_second_diff_finset_inf' (ψ := ψ) (activeIdx_nonempty x₀) fun k hk ↦ ?_
    have hr₁_le_rk : ball x₀ r₁ ⊆ ball x₀ (rk k) :=
      ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le rk hk))
    have ⟨hsubk, hLk⟩ := hLk_spec k hk
    have hdiff_k : DifferentiableOn ℝ (ψ k) (ball x₀ (rk k)) :=
      (hψ_c11loc k).differentiableOn.mono hsubk
    have hstep := symm_second_diff_le_of_isC11On (convex_ball x₀ (rk k)) isOpen_ball hdiff_k hLk
      (hr₁_le_rk hx_r₁) (hr₁_le_rk hplus_r₁) (hr₁_le_rk hminus_r₁)
    have hL_le : (Lk k : ℝ) ≤ (Lmax : ℝ) := by
      exact_mod_cast Finset.le_sup' Lk hk
    exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖h‖))
  exact ⟨φ, hφ_cont, hf_le_φ, hφ_le_g, hφ_local⟩

end LocalHelpers

/-! ### 3. Theorem `\label{global theorem for coercive}` and Theorem `\label{global theorem}` -/

/-- **Global $C^{1,1}_{\mathrm{loc}}$ Lusin approximation for coercive convex functions**: if
`f : ℝⁿ → ℝ` is convex and coercive (`f x → +∞` along `cocompact`), then for every `ε > 0` there
exists a globally convex function `g` of class `C^{1,1}_{loc}(ℝⁿ)` satisfying `f x ≤ g x` for all
`x` and `volume {x | f x ≠ g x} < ENNReal.ofReal ε`. -/
theorem exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_coercive {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_coerc : Filter.Tendsto f (Filter.cocompact _) Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ IsC11LocOn Set.univ g ∧
      (∀ x, f x ≤ g x) ∧
      volume {x | f x ≠ g x} < ENNReal.ofReal ε := by
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (by simpa only [interior_univ] using hf.continuousOn_interior)
  have happrox : ∀ k : ℕ, ∃ gk : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))) gk ∧
      IsC11On (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))) gk ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)), f x ≤ gk x) ∧
      volume {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)) | f x ≠ gk x} <
        ENNReal.ofReal (ε / (2 : ℝ) ^ (k + 2)) :=
    fun k ↦ exists_convex_isC11On_ball_ge_and_volume_lt hf (by positivity) (by positivity)
  choose gk _ hgk_c11 hfgk_le hgk_vol using happrox
  obtain ⟨φ, hφ_cont, hf_le_φ, hφ_le_gk, hφ_local⟩ :=
    exists_patched_minorant hf_cont gk hgk_c11 hfgk_le
  have hφ_coerc : Tendsto φ (cocompact _) atTop :=
    tendsto_atTop_mono hf_le_φ hf_coerc
  have hφ_diff := local_symm_second_diff_to_ball hφ_cont hφ_local
  let g : EuclideanSpace ℝ (Fin n) → ℝ := convexEnvelope φ
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_convexEnvelope_of_exists_minorant ⟨f, hf, hf_le_φ⟩
  have hg_c11 : IsC11LocOn Set.univ g :=
    (isC11LocOn_convexEnvelope_and_second_diff hφ_cont hφ_coerc hφ_diff).2
  have hfg_le : ∀ x, f x ≤ g x := le_convexEnvelope hf hf_le_φ
  have hgφ_le : ∀ x, g x ≤ φ x := convexEnvelope_le ⟨f, hf, hf_le_φ⟩
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {x | (k : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ (k : ℝ) + 1}
  have hcover : {x | f x ≠ g x} ⊆ ⋃ k : ℕ, {x ∈ A k | f x ≠ g x} := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨Nat.floor ‖x‖, ?_, hx⟩
    exact ⟨Nat.floor_le (norm_nonneg x), (Nat.lt_floor_add_one ‖x‖).le⟩
  have hsub_k : ∀ k : ℕ, {x ∈ A k | f x ≠ g x} ⊆
      {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)) | f x ≠ gk k x} := by
    intro k x ⟨hxA, hne⟩
    refine ⟨?_, fun heq ↦ hne ?_⟩
    · rw [mem_ball_zero_iff]; linarith [hxA.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · have h1 : f x ≤ g x := hfg_le x
      have h2 : g x ≤ gk k x := (hgφ_le x).trans (hφ_le_gk k x hxA.1 hxA.2)
      linarith
  have hgeom_eq :
      (fun k : ℕ ↦ ε / (2 : ℝ) ^ (k + 2)) = fun k : ℕ ↦ (ε / 4) * ((1 / 2 : ℝ) ^ k) := by
    ext k; rw [pow_add, one_div, inv_pow]; ring
  have hsummable : Summable (fun k : ℕ ↦ ε / (2 : ℝ) ^ (k + 2)) := by
    rw [hgeom_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (ε / 4)
  have htsum_real : ∑' k : ℕ, ε / (2 : ℝ) ^ (k + 2) = ε / 2 := by
    rw [hgeom_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hvol_lt : volume {x | f x ≠ g x} < ENNReal.ofReal ε := by
    calc
      volume {x | f x ≠ g x}
        ≤ volume (⋃ k : ℕ, {x ∈ A k | f x ≠ g x}) := measure_mono hcover
      _ ≤ ∑' k : ℕ, volume {x ∈ A k | f x ≠ g x} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ,
            volume {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)) | f x ≠ gk k x} :=
          tsum_le_tsum fun k ↦ measure_mono (hsub_k k)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (ε / (2 : ℝ) ^ (k + 2)) :=
          tsum_le_tsum fun k ↦ (hgk_vol k).le
      _ = ENNReal.ofReal (∑' k : ℕ, ε / (2 : ℝ) ^ (k + 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsummable).symm
      _ = ENNReal.ofReal (ε / 2) := by rw [htsum_real]
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
  exact ⟨g, hg_conv, hg_c11, hfg_le, hvol_lt⟩

/-- **Global $C^{1,1}_{\mathrm{loc}}$ Lusin approximation for essentially coercive convex
functions**: if `f : ℝⁿ → ℝ` is convex and essentially coercive, then for every `ε > 0` there
exists a globally convex function `g` of class `C^{1,1}_{loc}(ℝⁿ)` satisfying `f x ≤ g x` for all
`x` and `volume {x | f x ≠ g x} < ENNReal.ofReal ε`. -/
theorem exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_isEssentiallyCoercive {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_coerc : IsEssentiallyCoercive f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ IsC11LocOn Set.univ g ∧
      (∀ x, f x ≤ g x) ∧
      volume {x | f x ≠ g x} < ENNReal.ofReal ε := by
  rcases hf_coerc with ⟨ℓ, hℓ⟩
  have hf_sub_conv : ConvexOn ℝ Set.univ (fun x ↦ f x - ℓ x) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hfx := hf.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul, map_add, map_smul] at hfx ⊢
    linarith
  obtain ⟨g₀, hg₀_conv, hg₀_c11, hfg₀_le, hg₀_vol⟩ :=
    exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_coercive hf_sub_conv hℓ hε
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g₀ x + ℓ x
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hgx := hg₀_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [g, smul_eq_mul, map_add, map_smul] at hgx ⊢
    linarith
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ℓ.toContinuousLinearMap
  have hL_c11 : IsC11LocOn Set.univ (fun x ↦ ℓ x) :=
    isC11LocOn_of_contDiffOn_two isOpen_univ (L.contDiff.contDiffOn.of_le le_top)
  have hg_c11 : IsC11LocOn Set.univ g := isC11LocOn_add hg₀_c11 hL_c11
  have hfg_le : ∀ x, f x ≤ g x := fun x ↦ by dsimp [g]; linarith [hfg₀_le x]
  have hset_eq : {x | f x ≠ g x} = {x | f x - ℓ x ≠ g₀ x} := by
    ext x; simp only [Set.mem_ofPred_eq, g, ne_eq, sub_eq_iff_eq_add]
  exact ⟨g, hg_conv, hg_c11, hfg_le, hset_eq ▸ hg₀_vol⟩

/-- **Characterization of global $C^{1,1}_{\mathrm{loc}}$ Lusin approximation**: for a convex
function `f : ℝⁿ → ℝ` that is not of class `C^{1,1}_{loc}(ℝⁿ)`, global `C^{1,1}_{loc}` Lusin
approximation by convex functions is equivalent to
`Papers.arxiv_2303_06265.IsEssentiallyCoercive f`. -/
theorem forall_exists_isC11LocOn_volume_lt_iff_isEssentiallyCoercive {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_not_c11 : ¬ IsC11LocOn Set.univ f) :
    (∀ ε > 0, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ IsC11LocOn Set.univ g ∧
      volume {x | f x ≠ g x} < ENNReal.ofReal ε) ↔
    IsEssentiallyCoercive f := by
  constructor
  · intro happrox
    by_contra hnot
    have hline_epi : ContainsLine (epigraphOn Set.univ f) :=
      not_not.mp ((isEssentiallyCoercive_iff_not_containsLine_epigraph hf).not.mp hnot)
    have hline_gr : ContainsLine (graphOn Set.univ f) :=
      (containsLine_epigraphOn_iff_containsLine_graphOn hf).mp hline_epi
    obtain ⟨g, hg_conv, hg_c11, hg_vol⟩ := happrox 1 zero_lt_one
    have hvol_top : volume {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | f x ≠ g x} < ⊤ := by
      simpa using hg_vol.trans ENNReal.ofReal_lt_top
    have heq : Set.EqOn f g Set.univ :=
      eqOn_of_containsLine_graphOn_of_volume_lt_top isOpen_univ convex_univ hf hg_conv
        hline_gr hvol_top
    exact hf_not_c11 (hg_c11.congr heq.symm)
  · intro hf_coerc ε hε
    obtain ⟨g, hg_conv, hg_c11, -, hg_vol⟩ :=
      exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_isEssentiallyCoercive hf hf_coerc hε
    exact ⟨g, hg_conv, hg_c11, hg_vol⟩

end Papers.arxiv_2303_06265
