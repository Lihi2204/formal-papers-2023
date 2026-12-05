module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, Peter Ochs,
   "Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
   arXiv:2311.10053, https://arxiv.org/abs/2311.10053v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, and Peter Ochs,
"Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
arXiv:2311.10053 (v1), https://arxiv.org/abs/2311.10053v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_10053/README.md.
-/

public import Papers.arxiv_2311_10053.Defs

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Existence and Uniqueness of Lyapunov-Damped Trajectories

Classical local Picard–Lindelöf existence and uniqueness on open subsets of Banach spaces,
maximal interval continuations of ODE solutions via Zorn's lemma, and global existence and
uniqueness of trajectories for the closed-loop Lyapunov Damping (`LD`) system on real Hilbert
spaces for Severin Maier, Camille Castera, and Peter Ochs, *Near-optimal Closed-loop Method via
Lyapunov Damping for Convex Optimization* (`arXiv:2311.10053v1`).

## Main declarations

* `Papers.arxiv_2311_10053.IsRightLocalIVPSol`,
  `Papers.arxiv_2311_10053.existsUnique_localIVPSol_picardLindelof`:
  local `[t₀, t₀ + δ)` initial value problem solutions and the classical Picard–Lindelöf existence
  and uniqueness theorem on open subsets of real Banach spaces.
* `Papers.arxiv_2311_10053.IsOpenIntervalODESol`, `Papers.arxiv_2311_10053.erealInf`,
  `Papers.arxiv_2311_10053.erealSup`,
  `Papers.arxiv_2311_10053.HasRightODEExtension`, `Papers.arxiv_2311_10053.HasLeftODEExtension`,
  `Papers.arxiv_2311_10053.HasODEExtension`, `Papers.arxiv_2311_10053.IsMaximalODESol`,
  `Papers.arxiv_2311_10053.openInterval_eq_iff_erealInf_erealSup`,
  `Papers.arxiv_2311_10053.exists_isMaximalODESol_extension`: open-interval ODE solutions,
  extended-real
  endpoint bounds, right and left continuations, maximal solutions, open-interval endpoint
  characterization, and Zorn's-lemma existence of maximal continuations on real normed spaces.
* `Papers.arxiv_2311_10053.ldStateEnergy`, `Papers.arxiv_2311_10053.ldActiveDomain`,
  `Papers.arxiv_2311_10053.ldVectorField`,
  `Papers.arxiv_2311_10053.locallyLipschitzOn_ldVectorField`: first-order phase-space energy, open
  active
  phase domain `(H × H) \ (argminSet f ×ˢ {0})`, autonomous first-order vector field, and its local
  Lipschitz continuity on `ldActiveDomain f`.
* `Papers.arxiv_2311_10053.IsLDSolution.eqOn_Ici`,
  `Papers.arxiv_2311_10053.exists_isLDSolution`,
  `Papers.arxiv_2311_10053.existsUnique_isLDSolution`, `Papers.arxiv_2311_10053.ldTrajectory`:
  global uniqueness, global
  existence, combined global existence and uniqueness, and the canonical trajectory of the `(LD)`
  system on any real Hilbert space.

## Source correspondence

Read against `arxiv.tex` (`arXiv:2311.10053v1`):

* Section 3 (`\label{sec::prelandexistence}`, `lines 268–275`): `\label{thm::existence}`
  (`Papers.arxiv_2311_10053.IsLDSolution.eqOn_Ici`,
  `Papers.arxiv_2311_10053.exists_isLDSolution`,
  `Papers.arxiv_2311_10053.existsUnique_isLDSolution`, `Papers.arxiv_2311_10053.ldTrajectory`).
* Appendix A (`\label{app::existence}`, `lines 813–887`):
  - `\label{thm::piclind}` (`Papers.arxiv_2311_10053.IsRightLocalIVPSol`,
    `Papers.arxiv_2311_10053.existsUnique_localIVPSol_picardLindelof`).
  - `\label{def::maxtime}` (`Papers.arxiv_2311_10053.IsOpenIntervalODESol`,
    `Papers.arxiv_2311_10053.erealInf`,
    `Papers.arxiv_2311_10053.erealSup`, `Papers.arxiv_2311_10053.HasRightODEExtension`,
    `Papers.arxiv_2311_10053.HasLeftODEExtension`, `Papers.arxiv_2311_10053.HasODEExtension`,
    `Papers.arxiv_2311_10053.IsMaximalODESol`,
    `Papers.arxiv_2311_10053.openInterval_eq_iff_erealInf_erealSup`).
  - `\label{thm::maxtime}` and subsequent remark
    (`Papers.arxiv_2311_10053.exists_isMaximalODESol_extension`,
    proved directly on arbitrary real normed spaces).
  - `\label{eq::firstorder}` and proof of `\label{thm::existence}`
    (`Papers.arxiv_2311_10053.ldStateEnergy`, `Papers.arxiv_2311_10053.ldActiveDomain`,
    `Papers.arxiv_2311_10053.ldVectorField`,
    `Papers.arxiv_2311_10053.locallyLipschitzOn_ldVectorField`,
    `Papers.arxiv_2311_10053.exists_isLDSolution`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2311_10053

/-! ### Classical Picard–Lindelöf theorem on open domains -/

section PicardLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-hand local `[t₀, t₀ + δ)` solution of `u'(t) = G(t, u(t))` (`t ∈ (t₀, t₀ + δ)`),
`u(t₀) = x₀`, remaining in `Ω ⊆ ℝ × E` on `[t₀, t₀ + δ)`. -/
def IsRightLocalIVPSol (G : ℝ × E → E) (Ω : Set (ℝ × E)) (t₀ : ℝ) (x₀ : E) (δ : ℝ)
    (u : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 u (Set.Ico t₀ (t₀ + δ)) ∧ u t₀ = x₀ ∧
    (∀ t ∈ Set.Ico t₀ (t₀ + δ), (t, u t) ∈ Ω) ∧
    ∀ t ∈ Set.Ioo t₀ (t₀ + δ), deriv u t = G (t, u t)

theorem isRightLocalIVPSol_def (G : ℝ × E → E) (Ω : Set (ℝ × E)) (t₀ : ℝ) (x₀ : E) (δ : ℝ)
    (u : ℝ → E) :
    IsRightLocalIVPSol G Ω t₀ x₀ δ u =
      (ContDiffOn ℝ 1 u (Set.Ico t₀ (t₀ + δ)) ∧ u t₀ = x₀ ∧
        (∀ t ∈ Set.Ico t₀ (t₀ + δ), (t, u t) ∈ Ω) ∧
        ∀ t ∈ Set.Ioo t₀ (t₀ + δ), deriv u t = G (t, u t)) := rfl

@[simp, grind =]
theorem isRightLocalIVPSol_iff {G : ℝ × E → E} {Ω : Set (ℝ × E)} {t₀ : ℝ} {x₀ : E} {δ : ℝ}
    {u : ℝ → E} :
    IsRightLocalIVPSol G Ω t₀ x₀ δ u ↔
      ContDiffOn ℝ 1 u (Set.Ico t₀ (t₀ + δ)) ∧ u t₀ = x₀ ∧
        (∀ t ∈ Set.Ico t₀ (t₀ + δ), (t, u t) ∈ Ω) ∧
        ∀ t ∈ Set.Ioo t₀ (t₀ + δ), deriv u t = G (t, u t) := Iff.rfl

namespace IsRightLocalIVPSol

variable {G : ℝ × E → E} {Ω : Set (ℝ × E)} {t₀ : ℝ} {x₀ : E} {δ : ℝ} {u : ℝ → E}

/-- Continuous differentiability (`C¹`) of `u` on `Set.Ico t₀ (t₀ + δ)`. -/
theorem contDiffOn (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) :
    ContDiffOn ℝ 1 u (Set.Ico t₀ (t₀ + δ)) := hu.1

/-- Initial value condition `u t₀ = x₀`. -/
theorem apply_init (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) : u t₀ = x₀ := hu.2.1

/-- Graph membership `(t, u t) ∈ Ω` for all `t ∈ Set.Ico t₀ (t₀ + δ)`. -/
theorem mem_domain (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) {t : ℝ}
    (ht : t ∈ Set.Ico t₀ (t₀ + δ)) : (t, u t) ∈ Ω := hu.2.2.1 t ht

/-- Differential equation `deriv u t = G (t, u t)` on `Set.Ioo t₀ (t₀ + δ)`. -/
theorem deriv_eq (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ (t₀ + δ)) : deriv u t = G (t, u t) := hu.2.2.2 t ht

/-- Continuity of `u` on `Set.Ico t₀ (t₀ + δ)`. -/
theorem continuousOn (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) :
    ContinuousOn u (Set.Ico t₀ (t₀ + δ)) := hu.contDiffOn.continuousOn

/-- Two-sided differentiability `HasDerivAt u (G (t, u t)) t` on `Set.Ioo t₀ (t₀ + δ)`. -/
theorem hasDerivAt (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ (t₀ + δ)) : HasDerivAt u (G (t, u t)) t := by
  have hd := (hu.contDiffOn.differentiableOn one_ne_zero).differentiableAt (Ico_mem_nhds ht.1 ht.2)
  simpa only [hu.deriv_eq ht] using hd.hasDerivAt

/-- Right-hand differentiability `HasDerivWithinAt u (G (t, u t)) (Set.Ici t) t` on
`Set.Ico t₀ (t₀ + δ)` when `G` is continuous on `Ω` and `0 < δ`. -/
theorem hasDerivWithinAt_Ici (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) (hG : ContinuousOn G Ω)
    (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Ico t₀ (t₀ + δ)) :
    HasDerivWithinAt u (G (t, u t)) (Set.Ici t) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have hdiff : DifferentiableOn ℝ u (Set.Ioo t₀ (t₀ + δ)) := fun s hs ↦
      (hu.hasDerivAt hs).differentiableAt.differentiableWithinAt
    have hcont : ContinuousWithinAt u (Set.Ioo t₀ (t₀ + δ)) t₀ :=
      (hu.continuousOn t₀ ⟨le_rfl, by linarith⟩).mono Set.Ioo_subset_Ico_self
    have hG_cont : ContinuousOn (fun s ↦ G (s, u s)) (Set.Ico t₀ (t₀ + δ)) :=
      hG.comp (continuousOn_id.prodMk hu.continuousOn) fun s hs ↦ hu.mem_domain hs
    have hG_lim := (hG_cont t₀ ⟨le_rfl, by linarith⟩).mono Set.Ioo_subset_Ico_self
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT (by linarith)] at hG_lim
    have hderiv_lim : Tendsto (deriv u) (𝓝[>] t₀) (𝓝 (G (t₀, u t₀))) :=
      hG_lim.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (by linarith)) fun s hs ↦
        (hu.deriv_eq hs).symm)
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont
      (Ioo_mem_nhdsGT (by linarith)) hderiv_lim
  · exact (hu.hasDerivAt ⟨hgt, ht.2⟩).hasDerivWithinAt

/-- Relative differentiability `HasDerivWithinAt u (G (t, u t)) (Set.Ico t₀ (t₀ + δ)) t` on
`Set.Ico t₀ (t₀ + δ)` when `G` is continuous on `Ω` and `0 < δ`. -/
theorem hasDerivWithinAt (hu : IsRightLocalIVPSol G Ω t₀ x₀ δ u) (hG : ContinuousOn G Ω)
    (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Ico t₀ (t₀ + δ)) :
    HasDerivWithinAt u (G (t, u t)) (Set.Ico t₀ (t₀ + δ)) t :=
  (eq_or_lt_of_le ht.1).elim
    (fun h ↦ h ▸ (hu.hasDerivWithinAt_Ici hG hδ (h ▸ ht)).mono Set.Ico_subset_Ici_self)
    (fun hgt ↦ (hu.hasDerivAt ⟨hgt, ht.2⟩).hasDerivWithinAt)

end IsRightLocalIVPSol

/-- **Classical Picard–Lindelöf theorem on open domains**: given an open subset `Ω ⊆ ℝ × E` of a
real Banach space `E`, a continuous map `G : ℝ × E → E` on `Ω` that is `L`-Lipschitz in its second
argument on `Ω`, and `(t₀, x₀) ∈ Ω`, there exist `δ > 0` and a `[t₀, t₀ + δ)` solution `u` of
`u'(t) = G(t, u(t))`, `u(t₀) = x₀`, unique on `[t₀, t₀ + δ)`. -/
theorem existsUnique_localIVPSol_picardLindelof [CompleteSpace E] {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω) {G : ℝ × E → E} (hG : ContinuousOn G Ω) {t₀ : ℝ} {x₀ : E}
    (htx₀ : (t₀, x₀) ∈ Ω) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t x y, (t, x) ∈ Ω → (t, y) ∈ Ω → ‖G (t, x) - G (t, y)‖ ≤ L * ‖x - y‖) :
    ∃ δ > (0 : ℝ), ∃ u : ℝ → E, IsRightLocalIVPSol G Ω t₀ x₀ δ u ∧
      ∀ v : ℝ → E, IsRightLocalIVPSol G Ω t₀ x₀ δ v → Set.EqOn v u (Set.Ico t₀ (t₀ + δ)) := by
  have hball_nhds : Ω ∩ G ⁻¹' Metric.ball (G (t₀, x₀)) 1 ∈ 𝓝 t₀ ×ˢ 𝓝 x₀ := by
    rw [← nhds_prod_eq]
    exact Filter.inter_mem (hΩ.mem_nhds htx₀)
      ((hG.continuousAt (hΩ.mem_nhds htx₀)).preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos))
  obtain ⟨U₁, hU₁, U₂, hU₂, hprod⟩ := Filter.mem_prod_iff.mp hball_nhds
  obtain ⟨η, hη, hη_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU₁
  obtain ⟨a_val, ha, ha_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU₂
  let M_val : ℝ := ‖G (t₀, x₀)‖ + 1
  have hM_pos : 0 < M_val := by positivity
  let δ : ℝ := min η (a_val / M_val)
  have hδ_pos : 0 < δ := lt_min hη (div_pos ha hM_pos)
  have hδ_le_η : δ ≤ η := min_le_left _ _
  let a : ℝ≥0 := ⟨a_val, ha.le⟩
  let M : ℝ≥0 := ⟨M_val, hM_pos.le⟩
  let K : ℝ≥0 := ⟨L, hL⟩
  have hbox_mem : ∀ {t : ℝ} {x : E}, t ∈ Set.Icc t₀ (t₀ + δ) →
      x ∈ Metric.closedBall x₀ (a : ℝ) →
      (t, x) ∈ Ω ∧ G (t, x) ∈ Metric.ball (G (t₀, x₀)) 1 := fun ht hx ↦
    hprod ⟨hη_sub (Real.closedBall_eq_Icc.symm ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      ha_sub hx⟩
  let t₀_icc : Set.Icc t₀ (t₀ + δ) := ⟨t₀, le_rfl, by linarith⟩
  have hpl : IsPicardLindelof (fun t x ↦ G (t, x)) t₀_icc x₀ a 0 M K :=
    { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hlip t x y (hbox_mem ht hx).1 (hbox_mem ht hy).1
      continuousOn := fun x hx ↦ hG.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ (hbox_mem ht hx).1
      norm_le := fun t ht x hx ↦ by
        have hlt : ‖G (t, x) - G (t₀, x₀)‖ < 1 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using (hbox_mem ht hx).2
        have hM_coe : (M : ℝ) = ‖G (t₀, x₀)‖ + 1 := rfl
        rw [hM_coe]; linarith [norm_le_norm_sub_add (G (t, x)) (G (t₀, x₀))]
      mul_max_le := by
        change M_val * max (t₀ + δ - t₀) (t₀ - t₀) ≤ a_val - 0
        rw [add_sub_cancel_left, sub_self, sub_zero, max_eq_left hδ_pos.le]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
          (mul_div_cancel₀ a_val hM_pos.ne') }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl
    (Metric.mem_closedBall_self (NNReal.coe_nonneg 0))
  let u : ℝ → E := α.compProj
  have hu_mem_ball : ∀ t : ℝ, u t ∈ Metric.closedBall x₀ (a : ℝ) := fun _ ↦
    α.compProj_mem_closedBall hpl.mul_max_le
  have hu_init : u t₀ = x₀ := by
    change α.compProj t₀_icc.1 = x₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hu_deriv_icc : ∀ t ∈ Set.Icc t₀ (t₀ + δ),
      HasDerivWithinAt u (G (t, u t)) (Set.Icc t₀ (t₀ + δ)) t := fun t ht ↦ by
    refine (ODE.hasDerivWithinAt_picard_Icc t₀_icc.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ hu_mem_ball _) x₀ ht).congr_of_mem
      (fun t' ht' ↦ ?_) ht
    change α.compProj t' = ODE.picard (fun t x ↦ G (t, x)) t₀_icc.1 x₀ α.compProj t'
    nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hu_mem_Ω : ∀ t ∈ Set.Icc t₀ (t₀ + δ), (t, u t) ∈ Ω := fun t ht ↦
    (hbox_mem ht (hu_mem_ball t)).1
  have hu_c1_icc : ContDiffOn ℝ 1 u (Set.Icc t₀ (t₀ + δ)) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by linarith))).mpr
      ⟨fun t ht ↦ (hu_deriv_icc t ht).differentiableWithinAt,
        (hG.comp (continuousOn_id.prodMk α.continuous_compProj.continuousOn) hu_mem_Ω).congr
          fun t ht ↦ (hu_deriv_icc t ht).derivWithin (uniqueDiffOn_Icc (by linarith) t ht)⟩
  have hu_sol : IsRightLocalIVPSol G Ω t₀ x₀ δ u :=
    ⟨hu_c1_icc.mono Set.Ico_subset_Icc_self, hu_init,
      fun t ht ↦ hu_mem_Ω t (Set.Ico_subset_Icc_self ht),
      fun t ht ↦ ((hu_deriv_icc t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).deriv⟩
  refine ⟨δ, hδ_pos, u, hu_sol, fun v hv t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · exact hv.apply_init.trans hu_init.symm
  · have hsub : Set.Icc t₀ t ⊆ Set.Ico t₀ (t₀ + δ) := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun s x ↦ G (s, x)) (s := fun s ↦ {x : E | (s, x) ∈ Ω}) (K := K)
      (fun s _ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hlip s x y hx hy)
      (hv.continuousOn.mono hsub)
      (fun s hs ↦ hv.hasDerivWithinAt_Ici hG hδ_pos (hsub (Set.Ico_subset_Icc_self hs)))
      (fun s hs ↦ hv.mem_domain (hsub (Set.Ico_subset_Icc_self hs)))
      (hu_sol.continuousOn.mono hsub)
      (fun s hs ↦ hu_sol.hasDerivWithinAt_Ici hG hδ_pos (hsub (Set.Ico_subset_Icc_self hs)))
      (fun s hs ↦ hu_sol.mem_domain (hsub (Set.Ico_subset_Icc_self hs)))
      (hv.apply_init.trans hu_init.symm) ⟨hgt.le, le_rfl⟩

end PicardLindelof

/-! ### Open-interval ODE continuations and maximal solutions via Zorn's lemma -/

section MaximalODESolution

/-- Extended-real infimum `sInf (Real.toEReal '' I)` of a subset `I : Set ℝ`. -/
noncomputable def erealInf (I : Set ℝ) : EReal := sInf ((↑) '' I)

theorem erealInf_def (I : Set ℝ) : erealInf I = sInf ((↑) '' I) := rfl

/-- Extended-real supremum `sSup (Real.toEReal '' I)` of a subset `I : Set ℝ`. -/
noncomputable def erealSup (I : Set ℝ) : EReal := sSup ((↑) '' I)

theorem erealSup_def (I : Set ℝ) : erealSup I = sSup ((↑) '' I) := rfl

/-- Monotonicity of `erealSup`: `I ⊆ J → erealSup I ≤ erealSup J`. -/
theorem erealSup_mono {I J : Set ℝ} (hIJ : I ⊆ J) : erealSup I ≤ erealSup J :=
  sSup_le_sSup (Set.image_mono hIJ)

/-- Antitonicity of `erealInf`: `I ⊆ J → erealInf J ≤ erealInf I`. -/
theorem erealInf_anti {I J : Set ℝ} (hIJ : I ⊆ J) : erealInf J ≤ erealInf I :=
  sInf_le_sInf (Set.image_mono hIJ)

/-- Every open, nonempty, order-connected subset `I : Set ℝ` coincides with the open extended-real
interval `{t : ℝ | erealInf I < (t : EReal) ∧ (t : EReal) < erealSup I}` with strict inequality
`erealInf I < erealSup I`. -/
theorem eq_setOf_erealInf_lt_erealSup {I : Set ℝ} (hopen : IsOpen I) (hne : I.Nonempty)
    (hconn : Set.OrdConnected I) :
    erealInf I < erealSup I ∧
      I = {t : ℝ | erealInf I < (t : EReal) ∧ (t : EReal) < erealSup I} := by
  have heq : I = {t : ℝ | erealInf I < (t : EReal) ∧ (t : EReal) < erealSup I} := by
    ext t
    simp only [Set.mem_ofPred_eq, erealInf_def, erealSup_def, sInf_lt_iff, lt_sSup_iff]
    refine ⟨fun ht ↦ ?_, fun ⟨⟨_, ⟨a, ha, rfl⟩, hat⟩, _, ⟨b, hb, rfl⟩, htb⟩ ↦
      hconn.out ha hb ⟨(EReal.coe_lt_coe_iff.mp hat).le, (EReal.coe_lt_coe_iff.mp htb).le⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
    refine ⟨⟨((t - ε / 2 : ℝ) : EReal), ⟨t - ε / 2, hball ?_, rfl⟩,
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩,
      ⟨((t + ε / 2 : ℝ) : EReal), ⟨t + ε / 2, hball ?_, rfl⟩,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith
    · rw [Metric.mem_ball, Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith
  obtain ⟨t₀, ht₀⟩ := hne
  rw [heq] at ht₀
  exact ⟨ht₀.1.trans ht₀.2, heq⟩

/-- Two nested open, nonempty, order-connected subsets `I ⊆ J` of `ℝ` coincide if and only if
their extended-real infima and suprema coincide. -/
theorem openInterval_eq_iff_erealInf_erealSup {I J : Set ℝ}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_conn : Set.OrdConnected I)
    (hJ_open : IsOpen J) (hJ_ne : J.Nonempty) (hJ_conn : Set.OrdConnected J) (hIJ : I ⊆ J) :
    I = J ↔ erealInf J = erealInf I ∧ erealSup I = erealSup J := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hinf, hsup⟩ ↦ Subset.antisymm hIJ ?_⟩
  rw [(eq_setOf_erealInf_lt_erealSup hI_open hI_ne hI_conn).2,
    (eq_setOf_erealInf_lt_erealSup hJ_open hJ_ne hJ_conn).2, hinf, hsup]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution `φ : ℝ → E` of `φ'(t) = G(t, φ(t))` on a nonempty open interval `I ⊆ ℝ` (`IsOpen I`,
`I.Nonempty`, `Set.OrdConnected I`) with graph `(t, φ t) ∈ Ω` for all `t ∈ I`. -/
def IsOpenIntervalODESol (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ Set.OrdConnected I ∧ (∀ t ∈ I, (t, φ t) ∈ Ω) ∧
    ∀ t ∈ I, HasDerivAt φ (G (t, φ t)) t

theorem isOpenIntervalODESol_def (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) :
    IsOpenIntervalODESol G Ω I φ =
      (IsOpen I ∧ I.Nonempty ∧ Set.OrdConnected I ∧ (∀ t ∈ I, (t, φ t) ∈ Ω) ∧
        ∀ t ∈ I, HasDerivAt φ (G (t, φ t)) t) := rfl

@[simp, grind =]
theorem isOpenIntervalODESol_iff {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I : Set ℝ} {φ : ℝ → E} :
    IsOpenIntervalODESol G Ω I φ ↔
      IsOpen I ∧ I.Nonempty ∧ Set.OrdConnected I ∧ (∀ t ∈ I, (t, φ t) ∈ Ω) ∧
        ∀ t ∈ I, HasDerivAt φ (G (t, φ t)) t := Iff.rfl

/-- Congruence of `IsOpenIntervalODESol` under equality on the open interval `I`. -/
theorem IsOpenIntervalODESol.congr {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I : Set ℝ} {φ ψ : ℝ → E}
    (hφ : IsOpenIntervalODESol G Ω I φ) (hψφ : Set.EqOn ψ φ I) :
    IsOpenIntervalODESol G Ω I ψ := by
  refine ⟨hφ.1, hφ.2.1, hφ.2.2.1, fun t ht ↦ hψφ ht ▸ hφ.2.2.2.1 t ht, fun t ht ↦ ?_⟩
  rw [hψφ ht]
  exact (hφ.2.2.2.2 t ht).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hφ.1.mem_nhds ht) hψφ)

/-- Right continuation of an open-interval ODE solution `(I, φ)`: an open-interval solution
`(J, ψ)` of the same ODE with `I ⊆ J`, `Set.EqOn ψ φ I`, and `erealSup I < erealSup J`. -/
def HasRightODEExtension (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) : Prop :=
  ∃ J ψ, IsOpenIntervalODESol G Ω J ψ ∧ I ⊆ J ∧ Set.EqOn ψ φ I ∧ erealSup I < erealSup J

theorem hasRightODEExtension_def (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) :
    HasRightODEExtension G Ω I φ =
      (∃ J ψ, IsOpenIntervalODESol G Ω J ψ ∧ I ⊆ J ∧ Set.EqOn ψ φ I ∧ erealSup I < erealSup J) :=
  rfl

@[simp, grind =]
theorem hasRightODEExtension_iff {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I : Set ℝ} {φ : ℝ → E} :
    HasRightODEExtension G Ω I φ ↔
      ∃ J ψ, IsOpenIntervalODESol G Ω J ψ ∧ I ⊆ J ∧ Set.EqOn ψ φ I ∧ erealSup I < erealSup J :=
  Iff.rfl

/-- Left continuation of an open-interval ODE solution `(I, φ)`: an open-interval solution
`(J, ψ)` of the same ODE with `I ⊆ J`, `Set.EqOn ψ φ I`, and `erealInf J < erealInf I`. -/
def HasLeftODEExtension (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) : Prop :=
  ∃ J ψ, IsOpenIntervalODESol G Ω J ψ ∧ I ⊆ J ∧ Set.EqOn ψ φ I ∧ erealInf J < erealInf I

theorem hasLeftODEExtension_def (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) :
    HasLeftODEExtension G Ω I φ =
      (∃ J ψ, IsOpenIntervalODESol G Ω J ψ ∧ I ⊆ J ∧ Set.EqOn ψ φ I ∧ erealInf J < erealInf I) :=
  rfl

@[simp, grind =]
theorem hasLeftODEExtension_iff {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I : Set ℝ} {φ : ℝ → E} :
    HasLeftODEExtension G Ω I φ ↔
      ∃ J ψ, IsOpenIntervalODESol G Ω J ψ ∧ I ⊆ J ∧ Set.EqOn ψ φ I ∧ erealInf J < erealInf I :=
  Iff.rfl

/-- Continuation of an open-interval ODE solution `(I, φ)` to the right or to the left. -/
def HasODEExtension (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) : Prop :=
  HasRightODEExtension G Ω I φ ∨ HasLeftODEExtension G Ω I φ

theorem hasODEExtension_def (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) :
    HasODEExtension G Ω I φ = (HasRightODEExtension G Ω I φ ∨ HasLeftODEExtension G Ω I φ) := rfl

@[simp, grind =]
theorem hasODEExtension_iff {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I : Set ℝ} {φ : ℝ → E} :
    HasODEExtension G Ω I φ ↔ HasRightODEExtension G Ω I φ ∨ HasLeftODEExtension G Ω I φ :=
  Iff.rfl

/-- An open-interval ODE solution `(I, φ)` is **maximal** if it admits no continuation. -/
def IsMaximalODESol (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) : Prop :=
  IsOpenIntervalODESol G Ω I φ ∧ ¬ HasODEExtension G Ω I φ

theorem isMaximalODESol_def (G : ℝ × E → E) (Ω : Set (ℝ × E)) (I : Set ℝ) (φ : ℝ → E) :
    IsMaximalODESol G Ω I φ = (IsOpenIntervalODESol G Ω I φ ∧ ¬ HasODEExtension G Ω I φ) := rfl

@[simp, grind =]
theorem isMaximalODESol_iff {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I : Set ℝ} {φ : ℝ → E} :
    IsMaximalODESol G Ω I φ ↔ IsOpenIntervalODESol G Ω I φ ∧ ¬ HasODEExtension G Ω I φ := Iff.rfl

private structure CanonicalODESol (G : ℝ × E → E) (Ω : Set (ℝ × E)) where
  dom : Set ℝ
  fn : ℝ → E
  isSol : IsOpenIntervalODESol G Ω dom fn
  eq_zero_outside : ∀ t ∉ dom, fn t = 0

private instance {G : ℝ × E → E} {Ω : Set (ℝ × E)} : PartialOrder (CanonicalODESol G Ω) where
  le p q := p.dom ⊆ q.dom ∧ Set.EqOn q.fn p.fn p.dom
  le_refl p := ⟨Subset.rfl, Set.eqOn_refl _ _⟩
  le_trans _ _ _ hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun _ ht ↦ (hqr.2 (hpq.1 ht)).trans (hpq.2 ht)⟩
  le_antisymm p q hpq hqp := by
    classical
    have hdom : p.dom = q.dom := Subset.antisymm hpq.1 hqp.1
    have hfn : p.fn = q.fn := funext fun t ↦
      if ht : t ∈ p.dom then (hpq.2 ht).symm
      else (p.eq_zero_outside t ht).trans (q.eq_zero_outside t (hdom ▸ ht)).symm
    cases p; cases q; simp only [CanonicalODESol.mk.injEq]; exact ⟨hdom, hfn⟩

/-- **Existence of maximal ODE continuations via Zorn's lemma**: every open-interval solution
`(I₀, φ₀)` of `φ'(t) = G(t, φ(t))` in a real normed space `E` extends to a maximal open-interval
solution `(I, φ)` with `I₀ ⊆ I` and `Set.EqOn φ φ₀ I₀`. -/
theorem exists_isMaximalODESol_extension {G : ℝ × E → E} {Ω : Set (ℝ × E)} {I₀ : Set ℝ}
    {φ₀ : ℝ → E} (hφ₀ : IsOpenIntervalODESol G Ω I₀ φ₀) :
    ∃ I φ, I₀ ⊆ I ∧ Set.EqOn φ φ₀ I₀ ∧ IsMaximalODESol G Ω I φ := by
  classical
  let mkCan (J : Set ℝ) (ψ : ℝ → E) (hJ : IsOpenIntervalODESol G Ω J ψ) : CanonicalODESol G Ω :=
    ⟨J, fun t ↦ if t ∈ J then ψ t else 0, hJ.congr fun _ ht ↦ ite_eq_left ht,
      fun _ ht ↦ ite_eq_right ht⟩
  let p₀ := mkCan I₀ φ₀ hφ₀
  let S : Set (CanonicalODESol G Ω) := {p | p₀ ≤ p}
  have hchain_ub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ q₀ ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hchain q₀ hq₀c
    let U : Set ℝ := ⋃ p ∈ c, p.dom
    let ψ : ℝ → E := fun t ↦ if h : ∃ p ∈ c, t ∈ p.dom then h.choose.fn t else 0
    have hψ_agrees : ∀ p ∈ c, ∀ t ∈ p.dom, ψ t = p.fn t := fun p hpc t htp ↦ by
      have hex : ∃ r ∈ c, t ∈ r.dom := ⟨p, hpc, htp⟩
      dsimp only [ψ]; rw [dite_eq_left hex]
      exact (hchain.total hex.choose_spec.1 hpc).elim
        (fun hrp ↦ (hrp.2 hex.choose_spec.2).symm) (fun hpr ↦ hpr.2 htp)
    have hU_ne : U.Nonempty := let ⟨t, ht⟩ := q₀.isSol.2.1; ⟨t, Set.mem_iUnion₂.mpr ⟨q₀, hq₀c, ht⟩⟩
    have hU_conn : Set.OrdConnected U := ⟨fun a ha b hb x hx ↦ by
      obtain ⟨pa, hpac, ha_pa⟩ := Set.mem_iUnion₂.mp ha
      obtain ⟨pb, hpbc, hb_pb⟩ := Set.mem_iUnion₂.mp hb
      exact (hchain.total hpac hpbc).elim
        (fun hab ↦ Set.mem_iUnion₂.mpr ⟨pb, hpbc, pb.isSol.2.2.1.out (hab.1 ha_pa) hb_pb hx⟩)
        (fun hba ↦ Set.mem_iUnion₂.mpr ⟨pa, hpac, pa.isSol.2.2.1.out ha_pa (hba.1 hb_pb) hx⟩)⟩
    have hU_sol : IsOpenIntervalODESol G Ω U ψ :=
      ⟨isOpen_biUnion fun p _ ↦ p.isSol.1, hU_ne, hU_conn,
        fun t ht ↦ let ⟨p, hpc, htp⟩ := Set.mem_iUnion₂.mp ht
          hψ_agrees p hpc t htp ▸ p.isSol.2.2.2.1 t htp,
        fun t ht ↦ by
          obtain ⟨p, hpc, htp⟩ := Set.mem_iUnion₂.mp ht
          rw [hψ_agrees p hpc t htp]
          exact (p.isSol.2.2.2.2 t htp).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (p.isSol.1.mem_nhds htp) fun s hs ↦ hψ_agrees p hpc s hs)⟩
    let ub : CanonicalODESol G Ω := ⟨U, ψ, hU_sol, fun t ht ↦
      dite_eq_right fun ⟨p, hpc, htp⟩ ↦ ht (Set.mem_iUnion₂.mpr ⟨p, hpc, htp⟩)⟩
    have hle_ub : ∀ z ∈ c, z ≤ ub := fun z hzc ↦
      ⟨fun _ ht ↦ Set.mem_iUnion₂.mpr ⟨z, hzc, ht⟩, fun t ht ↦ hψ_agrees z hzc t ht⟩
    exact ⟨ub, (hcS hq₀c).trans (hle_ub q₀ hq₀c), hle_ub⟩
  obtain ⟨m, hp₀m, _, hmax⟩ := zorn_le_nonempty₀ S hchain_ub p₀ (le_refl p₀)
  refine ⟨m.dom, m.fn, hp₀m.1, fun t ht ↦ (hp₀m.2 ht).trans (ite_eq_left ht), m.isSol, ?_⟩
  have hdom_eq : ∀ {J : Set ℝ} {ψ : ℝ → E},
      IsOpenIntervalODESol G Ω J ψ → m.dom ⊆ J → Set.EqOn ψ m.fn m.dom → m.dom = J :=
    fun hJ hmJ hψm ↦
      have hmq : m ≤ mkCan _ _ hJ := ⟨hmJ, fun _ ht ↦ (ite_eq_left (hmJ ht)).trans (hψm ht)⟩
      Subset.antisymm hmJ (hmax (hp₀m.trans hmq) hmq).1
  rintro (⟨J, ψ, hJ, hmJ, hψm, hsup⟩ | ⟨J, ψ, hJ, hmJ, hψm, hinf⟩)
  · exact hsup.ne (congrArg erealSup (hdom_eq hJ hmJ hψm))
  · exact hinf.ne (congrArg erealInf (hdom_eq hJ hmJ hψm)).symm

end MaximalODESolution

/-! ### First-order phase-space formulation of `(LD)` and local Lipschitz regularity -/

section ActiveDomainDefs

/-- Active non-equilibrium phase domain `(H × H) \ (argminSet f ×ˢ {0})` of `(LD)`. -/
def ldActiveDomain {H : Type*} [Zero H] (f : H → ℝ) : Set (H × H) :=
  {p : H × H | p ∉ argminSet f ×ˢ ({0} : Set H)}

theorem ldActiveDomain_def {H : Type*} [Zero H] (f : H → ℝ) :
    ldActiveDomain f = {p : H × H | p ∉ argminSet f ×ˢ ({0} : Set H)} := rfl

@[simp, grind =]
theorem mem_ldActiveDomain_iff {H : Type*} [Zero H] {f : H → ℝ} {p : H × H} :
    p ∈ ldActiveDomain f ↔ p ∉ argminSet f ×ˢ ({0} : Set H) := Iff.rfl

/-- Openness of `ldActiveDomain f` whenever `f` is continuous and `{0}` is closed in `H`. -/
theorem isOpen_ldActiveDomain {H : Type*} [TopologicalSpace H] [Zero H] [T1Space H] {f : H → ℝ}
    (hf : Continuous f) : IsOpen (ldActiveDomain f) :=
  ((isClosed_argminSet hf).prod isClosed_singleton).isOpen_compl

end ActiveDomainDefs

section StateEnergyDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- First-order phase-space Lyapunov energy `f p.1 - fStar f + (1 / 2) * ‖p.2‖ ^ 2`. -/
noncomputable def ldStateEnergy (f : H → ℝ) (p : H × H) : ℝ :=
  f p.1 - fStar f + (1 / 2) * ‖p.2‖ ^ 2

theorem ldStateEnergy_def (f : H → ℝ) (p : H × H) :
    ldStateEnergy f p = f p.1 - fStar f + (1 / 2) * ‖p.2‖ ^ 2 := rfl

@[simp, grind =] theorem ldStateEnergy_apply (f : H → ℝ) (u v : H) :
    ldStateEnergy f (u, v) = f u - fStar f + (1 / 2) * ‖v‖ ^ 2 := rfl

/-- Nonnegativity of `ldStateEnergy f p` when `f` is bounded from below. -/
theorem ldStateEnergy_nonneg {f : H → ℝ} (hbdd : BddBelow (Set.range f)) (p : H × H) :
    0 ≤ ldStateEnergy f p := by
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by positivity
  linarith [sub_fStar_nonneg hbdd p.1, ldStateEnergy_def f p]

/-- Optimality-gap bound `f p.1 - fStar f ≤ ldStateEnergy f p`. -/
theorem sub_fStar_le_ldStateEnergy (f : H → ℝ) (p : H × H) :
    f p.1 - fStar f ≤ ldStateEnergy f p := by
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by positivity
  linarith [ldStateEnergy_def f p]

/-- Kinetic-energy bound `(1 / 2) * ‖p.2‖ ^ 2 ≤ ldStateEnergy f p` when `f` is bounded below. -/
theorem half_norm_sq_le_ldStateEnergy {f : H → ℝ} (hbdd : BddBelow (Set.range f)) (p : H × H) :
    (1 / 2) * ‖p.2‖ ^ 2 ≤ ldStateEnergy f p := by
  linarith [sub_fStar_nonneg hbdd p.1, ldStateEnergy_def f p]

/-- Zero-set characterization of `ldStateEnergy f` when `f` is bounded below. -/
theorem ldStateEnergy_eq_zero_iff {f : H → ℝ} (hbdd : BddBelow (Set.range f)) {p : H × H} :
    ldStateEnergy f p = 0 ↔ p ∈ argminSet f ×ˢ ({0} : Set H) := by
  rw [ldStateEnergy_def, Set.mem_prod, Set.mem_singleton_iff, mem_argminSet_iff_apply_eq_fStar hbdd]
  have hgap : 0 ≤ f p.1 - fStar f := sub_fStar_nonneg hbdd p.1
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by positivity
  exact ⟨fun _ ↦ ⟨sub_eq_zero.mp (by linarith), norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩,
    fun ⟨hfx, hv⟩ ↦ by simp [hfx, hv]⟩

/-- When `f` is bounded below, `ldActiveDomain f` equals `{p | 0 < ldStateEnergy f p}`. -/
theorem ldActiveDomain_eq_setOf_ldStateEnergy_pos {f : H → ℝ} (hbdd : BddBelow (Set.range f)) :
    ldActiveDomain f = {p : H × H | 0 < ldStateEnergy f p} := by
  ext p
  simp only [mem_ldActiveDomain_iff, Set.mem_ofPred_eq, ← ldStateEnergy_eq_zero_iff hbdd]
  exact ⟨fun hne ↦ lt_of_le_of_ne (ldStateEnergy_nonneg hbdd p) (Ne.symm hne), ne_of_gt⟩

end StateEnergyDefs

section FirstOrderSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Compatibility between `ldEnergy` along a trajectory `x` and `ldStateEnergy` on phase space. -/
theorem ldEnergy_eq_ldStateEnergy (f : H → ℝ) (t₀ : ℝ) (x : ℝ → H) (t : ℝ) :
    ldEnergy f t₀ x t = ldStateEnergy f (x t, derivWithin x (Set.Ici t₀) t) := by
  rw [ldEnergy_def, ldStateEnergy_apply]

end FirstOrderSystem

section VectorFieldRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Autonomous first-order phase-space vector field
`ldVectorField f p = (p.2, -√(ldStateEnergy f p) • p.2 - gradient f p.1)` of `(LD)`. -/
noncomputable def ldVectorField (f : H → ℝ) (p : H × H) : H × H :=
  (p.2, -Real.sqrt (ldStateEnergy f p) • p.2 - gradient f p.1)

theorem ldVectorField_def (f : H → ℝ) (p : H × H) :
    ldVectorField f p = (p.2, -Real.sqrt (ldStateEnergy f p) • p.2 - gradient f p.1) := rfl

@[simp, grind =] theorem ldVectorField_apply (f : H → ℝ) (u v : H) :
    ldVectorField f (u, v) =
      (v, -Real.sqrt (f u - fStar f + (1 / 2) * ‖v‖ ^ 2) • v - gradient f u) := rfl

@[simp, grind =] theorem ldVectorField_fst (f : H → ℝ) (p : H × H) :
    (ldVectorField f p).1 = p.2 := rfl

@[simp, grind =] theorem ldVectorField_snd (f : H → ℝ) (p : H × H) :
    (ldVectorField f p).2 = -Real.sqrt (ldStateEnergy f p) • p.2 - gradient f p.1 := rfl

private lemma locallyLipschitzOn_smul {α E : Type*} [MetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α} {φ : α → ℝ} {ψ : α → E}
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn s ψ) :
    LocallyLipschitzOn s (fun x ↦ φ x • ψ x) := by
  have hsmul : ContDiff ℝ 1 (fun q : ℝ × E ↦ q.1 • q.2) := contDiff_fst.smul contDiff_snd
  rw [locallyLipschitzOn_iff_restrict] at hφ hψ ⊢
  exact hsmul.locallyLipschitz.comp (hφ.prodMk hψ)

/-- Under `IsSmoothConvexLowerBounded f`, `ldStateEnergy f` is locally Lipschitz on `H × H`. -/
theorem locallyLipschitz_ldStateEnergy {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f) :
    LocallyLipschitz (ldStateEnergy f) := by
  have h1 : ContDiff ℝ 1 (fun p : H × H ↦ f p.1 - fStar f) :=
    (hf.contDiff.comp contDiff_fst).sub contDiff_const
  have h2 : ContDiff ℝ 1 (fun p : H × H ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2) := by
    have heq : (fun p : H × H ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2) =
        fun p : H × H ↦ (1 / 2 : ℝ) * ⟪p.2, p.2⟫_ℝ := funext fun _ ↦ by
      rw [real_inner_self_eq_norm_sq]
    exact heq ▸ contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)
  exact (h1.add h2).locallyLipschitz

/-- Under `IsSmoothConvexLowerBounded f`, the autonomous phase-space vector field `ldVectorField f`
is locally Lipschitz on the open active domain `ldActiveDomain f`. -/
theorem locallyLipschitzOn_ldVectorField {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f) :
    LocallyLipschitzOn (ldActiveDomain f) (ldVectorField f) := by
  have hE_lip : LocallyLipschitz (ldStateEnergy f) := locallyLipschitz_ldStateEnergy hf
  have hsqrt_E : LocallyLipschitzOn (ldActiveDomain f)
      (fun p : H × H ↦ -Real.sqrt (ldStateEnergy f p)) := by
    have hsqrt_ioi : LocallyLipschitzOn (Set.Ioi (0 : ℝ)) (fun r : ℝ ↦ -Real.sqrt r) :=
      ((contDiffOn_id.sqrt fun _ hr ↦ ne_of_gt hr).neg).locallyLipschitzOn (convex_Ioi 0)
    intro p₀ hp₀
    have hE₀ : 0 < ldStateEnergy f p₀ := by
      rwa [ldActiveDomain_eq_setOf_ldStateEnergy_pos hf.bddBelow] at hp₀
    obtain ⟨Ks, V, hV, hlips⟩ := hsqrt_ioi hE₀
    rw [isOpen_Ioi.nhdsWithin_eq hE₀] at hV
    obtain ⟨KE, U, hU, hlipE⟩ := hE_lip p₀
    have hpre := hE_lip.continuous.continuousAt.preimage_mem_nhds hV
    exact ⟨Ks * KE, U ∩ ldStateEnergy f ⁻¹' V, nhdsWithin_le_nhds (Filter.inter_mem hU hpre),
      hlips.comp (hlipE.mono Set.inter_subset_left) fun _ hp ↦ hp.2⟩
  have hsnd : LocallyLipschitzOn (ldActiveDomain f) (fun p : H × H ↦ p.2) :=
    LipschitzWith.prod_snd.locallyLipschitz.locallyLipschitzOn
  have hgrad : LocallyLipschitzOn (ldActiveDomain f) (fun p : H × H ↦ gradient f p.1) :=
    (hf.locallyLipschitz_gradient.comp LipschitzWith.prod_fst.locallyLipschitz).locallyLipschitzOn
  have hvec2 : LocallyLipschitzOn (ldActiveDomain f)
      (fun p : H × H ↦ -Real.sqrt (ldStateEnergy f p) • p.2 - gradient f p.1) := by
    have hterm1 : LocallyLipschitzOn (ldActiveDomain f)
        (fun p : H × H ↦ -Real.sqrt (ldStateEnergy f p) • p.2) := by
      simpa only [neg_smul] using locallyLipschitzOn_smul hsqrt_E hsnd
    exact hterm1.sub hgrad
  rw [locallyLipschitzOn_iff_restrict] at hsnd hvec2 ⊢
  exact hsnd.prodMk hvec2

end VectorFieldRegularity

/-! ### Global existence and uniqueness for `(LD)` on real Hilbert spaces -/

section GlobalExistenceUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma to_globalForwardODESol_of_ldEnergy_pos {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hf : IsSmoothConvexLowerBounded f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    (hE₀ : 0 < ldStateEnergy f (x₀, v₀)) :
    ODE.IsGlobalForwardODESol (ldVectorField f) (ldActiveDomain f) (x₀, v₀)
      (fun t ↦ (x (t + t₀), derivWithin x (Set.Ici t₀) (t + t₀))) := by
  have hinit_pos : 0 < ldEnergy f t₀ x t₀ := by rwa [hx.ldEnergy_init]
  have hmaps : Set.MapsTo (fun u : ℝ ↦ u + t₀) (Set.Ici 0) (Set.Ici t₀) := fun u hu ↦ by
    simp only [Set.mem_Ici] at hu ⊢; linarith
  refine ⟨by simp [hx.apply_init, hx.derivWithin_init], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [ldActiveDomain_eq_setOf_ldStateEnergy_pos hf.bddBelow, Set.mem_ofPred_eq,
      ← ldEnergy_eq_ldStateEnergy]
    exact hx.ldEnergy_pos_of_init_pos hf.contDiff hf.bddBelow hinit_pos (hmaps ht)
  · have hdt : HasDerivWithinAt (fun u : ℝ ↦ u + t₀) 1 (Set.Ici 0) t :=
      ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt
    have hx_d : HasDerivWithinAt (fun u ↦ x (u + t₀))
        (derivWithin x (Set.Ici t₀) (t + t₀)) (Set.Ici 0) t := by
      simpa only [one_smul, Function.comp_def] using
        (hx.hasDerivWithinAt (hmaps ht)).scomp t hdt hmaps
    have hv_d : HasDerivWithinAt (fun u ↦ derivWithin x (Set.Ici t₀) (u + t₀))
        (-Real.sqrt (ldEnergy f t₀ x (t + t₀)) • derivWithin x (Set.Ici t₀) (t + t₀) -
          gradient f (x (t + t₀))) (Set.Ici 0) t := by
      simpa only [one_smul, Function.comp_def] using
        (hx.hasDerivWithinAt_derivWithin hf.contDiff (hmaps ht)).scomp t hdt hmaps
    rw [ldEnergy_eq_ldStateEnergy] at hv_d
    exact hx_d.prodMk hv_d

/-- **Global uniqueness for `(LD)`**: under `IsSmoothConvexLowerBounded f`, any two global
trajectories `x, y` of `(LD)` on `[t₀, +∞)` sharing the same initial position `x₀` and initial
right-hand velocity `v₀` agree everywhere on `Set.Ici t₀`. -/
theorem IsLDSolution.eqOn_Ici {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x y : ℝ → H}
    (hf : IsSmoothConvexLowerBounded f)
    (hx : IsLDSolution f t₀ x₀ v₀ x) (hy : IsLDSolution f t₀ x₀ v₀ y) :
    Set.EqOn x y (Set.Ici t₀) := by
  rcases eq_or_lt_of_le (ldStateEnergy_nonneg hf.bddBelow (x₀, v₀)) with h0 | hpos
  · have hx0 : ldEnergy f t₀ x t₀ = 0 := hx.ldEnergy_init.trans h0.symm
    have hy0 : ldEnergy f t₀ y t₀ = 0 := hy.ldEnergy_init.trans h0.symm
    exact fun _ ht ↦
      (hx.eq_init_of_ldEnergy_init_eq_zero hf.contDiff hf.bddBelow hx0 ht).2.2.trans
        (hy.eq_init_of_ldEnergy_init_eq_zero hf.contDiff hf.bddBelow hy0 ht).2.2.symm
  · have heq := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_ldVectorField hf)
      (to_globalForwardODESol_of_ldEnergy_pos hf hx hpos)
      (to_globalForwardODESol_of_ldEnergy_pos hf hy hpos)
    intro t ht
    simpa only [sub_add_cancel] using congrArg Prod.fst (heq (sub_nonneg.mpr ht))

private lemma isLDSolution_zero_of_globalForwardODESol {f : H → ℝ} {x₀ v₀ : H} {p : ℝ → H × H}
    (hf : IsSmoothConvexLowerBounded f)
    (hp : ODE.IsGlobalForwardODESol (ldVectorField f) (ldActiveDomain f) (x₀, v₀) p) :
    IsLDSolution f 0 x₀ v₀ (fun t ↦ (p t).1) := by
  let x : ℝ → H := fun t ↦ (p t).1
  let v : ℝ → H := fun t ↦ (p t).2
  have hx_d_ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hp.hasDerivWithinAt ht)
  have hv_d_ici : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt v (-Real.sqrt (ldStateEnergy f (p t)) • v t - gradient f (x t))
        (Set.Ici 0) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hp.hasDerivWithinAt ht)
  have hdw_eq_v : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin x (Set.Ici 0) t = v t := fun t ht ↦
    (hx_d_ici t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hv_cont_ici : ContinuousOn v (Set.Ici 0) := continuous_snd.comp_continuousOn hp.continuousOn
  have hx_c1 : ContDiffOn ℝ 1 x (Set.Ici 0) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
      ⟨fun t ht ↦ (hx_d_ici t ht).differentiableWithinAt,
        hv_cont_ici.congr fun t ht ↦ hdw_eq_v t ht⟩
  have hderiv_eq_v : ∀ t > (0 : ℝ), deriv x t = v t := fun t ht ↦
    ((hx_d_ici t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
  have hv_d_ioi : ∀ t > (0 : ℝ),
      HasDerivAt v (-Real.sqrt (ldStateEnergy f (p t)) • v t - gradient f (x t)) t := fun t ht ↦
    (hv_d_ici t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hp_cont : ContinuousOn p (Set.Ioi 0) := hp.continuousOn.mono Set.Ioi_subset_Ici_self
  have hw_cont_ioi : ContinuousOn
      (fun t ↦ -Real.sqrt (ldStateEnergy f (p t)) • v t - gradient f (x t)) (Set.Ioi 0) :=
    ((Real.continuous_sqrt.comp_continuousOn
      ((locallyLipschitz_ldStateEnergy hf).continuous.comp_continuousOn hp_cont)).neg.smul
        (hv_cont_ici.mono Set.Ioi_subset_Ici_self)).sub
      (hf.continuous_gradient.comp_continuousOn (continuous_fst.comp_continuousOn hp_cont))
  have hv_c1_ioi : ContDiffOn ℝ 1 v (Set.Ioi 0) :=
    (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun t ht ↦ (hv_d_ioi t ht).differentiableAt.differentiableWithinAt,
        hw_cont_ioi.congr fun t ht ↦
          (hv_d_ioi t ht).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn t ht)⟩
  have hx_c2_ioi : ContDiffOn ℝ 2 x (Set.Ioi 0) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun t ht ↦
        ((hx_d_ici t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt,
      by simp, hv_c1_ioi.congr fun t ht ↦ hderiv_eq_v t ht⟩
  refine ⟨hx_c1, hx_c2_ioi, congrArg Prod.fst hp.apply_zero,
    (hdw_eq_v 0 self_mem_Ici).trans (congrArg Prod.snd hp.apply_zero), fun t ht ↦ ?_⟩
  have hdx_ev : deriv x =ᶠ[𝓝 t] v :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hderiv_eq_v s hs
  have hddx : deriv (deriv x) t =
      -Real.sqrt (ldStateEnergy f (p t)) • v t - gradient f (x t) :=
    ((hv_d_ioi t ht).congr_of_eventuallyEq hdx_ev).deriv
  have hE_eq : ldEnergy f 0 x t = ldStateEnergy f (p t) := by
    rw [ldEnergy_eq_ldStateEnergy, hdw_eq_v t ht.le]
  change deriv (deriv x) t + Real.sqrt (ldEnergy f 0 x t) • deriv x t + gradient f (x t) = 0
  rw [hddx, hderiv_eq_v t ht, hE_eq, neg_smul]; abel

private lemma tendsto_nhdsLT_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℝ → E} {T : ℝ} {C : ℝ≥0} (hT : 0 < T) (hlip : LipschitzOnWith C g (Set.Ioo 0 T)) :
    ∃ l : E, Tendsto g (𝓝[<] T) (𝓝 l) := by
  have heq : 𝓝[<] T ⊓ 𝓟 (Set.Ioo 0 T) = 𝓝[<] T :=
    inf_eq_left.mpr (Filter.le_principal_iff.mpr (Ioo_mem_nhdsLT hT))
  have hne : NeBot (𝓝[<] T ⊓ 𝓟 (Set.Ioo 0 T)) := by
    rw [heq]; exact nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
  have hcauchy := (cauchy_nhds.mono' hne (inf_le_left.trans nhdsWithin_le_nhds)).map_of_le
    hlip.uniformContinuousOn inf_le_right
  rw [heq] at hcauchy; exact CompleteSpace.complete hcauchy

private lemma hasDerivAt_ldStateEnergy_of_forwardSol {f : H → ℝ} {x₀ v₀ : H} {T : ℝ}
    {p : ℝ → H × H} (hf : IsSmoothConvexLowerBounded f)
    (hp : ODE.IsForwardODESolIco (ldVectorField f) (ldActiveDomain f) (x₀, v₀) T p)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ldStateEnergy f (p s))
      (-Real.sqrt (ldStateEnergy f (p t)) * ‖(p t).2‖ ^ 2) t := by
  let x : ℝ → H := fun s ↦ (p s).1
  let v : ℝ → H := fun s ↦ (p s).2
  let E : ℝ → ℝ := fun s ↦ ldStateEnergy f (p s)
  have hx_d : HasDerivAt x (v t) t :=
    (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt ht)
  have hv_d : HasDerivAt v (-Real.sqrt (E t) • v t - gradient f (x t)) t :=
    (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt ht)
  have hgap : HasDerivAt (fun s ↦ f (x s) - fStar f) ⟪gradient f (x t), v t⟫_ℝ t := by
    simpa [Function.comp_def] using
      ((hf.hasGradientAt (x t)).hasFDerivAt.comp_hasDerivAt t hx_d).sub_const (fStar f)
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      ⟪-Real.sqrt (E t) • v t - gradient f (x t), v t⟫_ℝ t := by
    have hsq : (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪v s, v s⟫_ℝ :=
      funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    have hinn := (hv_d.inner ℝ hv_d).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) *
        (⟪v t, -Real.sqrt (E t) • v t - gradient f (x t)⟫_ℝ +
          ⟪-Real.sqrt (E t) • v t - gradient f (x t), v t⟫_ℝ) =
        ⟪-Real.sqrt (E t) • v t - gradient f (x t), v t⟫_ℝ := by rw [real_inner_comm (v t)]; ring
    rwa [hval] at hinn
  have hcancel : ⟪gradient f (x t), v t⟫_ℝ +
      ⟪-Real.sqrt (E t) • v t - gradient f (x t), v t⟫_ℝ = -Real.sqrt (E t) * ‖v t‖ ^ 2 := by
    rw [← inner_add_left,
      show gradient f (x t) + (-Real.sqrt (E t) • v t - gradient f (x t)) =
        -Real.sqrt (E t) • v t by abel,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  exact hcancel ▸ hgap.add hkin

private lemma bounds_ldStateEnergy_of_forwardSol {f : H → ℝ} {x₀ v₀ : H} {T : ℝ} {p : ℝ → H × H}
    (hf : IsSmoothConvexLowerBounded f)
    (hp : ODE.IsForwardODESolIco (ldVectorField f) (ldActiveDomain f) (x₀, v₀) T p) :
    (∀ t ∈ Set.Ico 0 T, ldStateEnergy f (p t) ≤ ldStateEnergy f (p 0)) ∧
      ∀ t ∈ Set.Ico 0 T,
        Real.exp (-2 * Real.sqrt (ldStateEnergy f (p 0)) * T) * ldStateEnergy f (p 0) ≤
          ldStateEnergy f (p t) := by
  let E : ℝ → ℝ := fun s ↦ ldStateEnergy f (p s)
  have hT_pos : 0 < T := hp.pos
  have hE_cont : ContinuousOn E (Set.Ico 0 T) :=
    (locallyLipschitz_ldStateEnergy hf).continuous.comp_continuousOn hp.continuousOn
  have hE_d : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (-Real.sqrt (E t) * ‖(p t).2‖ ^ 2) t :=
    fun _ ht ↦ hasDerivAt_ldStateEnergy_of_forwardSol hf hp ht
  have hE_anti : AntitoneOn E (Set.Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hE_cont
      (f' := fun t ↦ -Real.sqrt (E t) * ‖(p t).2‖ ^ 2) (fun t ht ↦ ?_) (fun t _ ↦ ?_)
    · rw [interior_Ico] at ht; exact (hE_d t ht).hasDerivWithinAt
    · have : 0 ≤ Real.sqrt (E t) * ‖(p t).2‖ ^ 2 := by positivity
      linarith
  have hE_le : ∀ t ∈ Set.Ico 0 T, E t ≤ E 0 := fun t ht ↦ hE_anti ⟨le_rfl, hT_pos⟩ ht ht.1
  refine ⟨hE_le, fun t ht ↦ ?_⟩
  let c : ℝ := 2 * Real.sqrt (E 0)
  have hG_mono : MonotoneOn (fun s ↦ Real.exp (c * s) * E s) (Set.Ico 0 T) := by
    have hG_cont : ContinuousOn (fun s ↦ Real.exp (c * s) * E s) (Set.Ico 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hG_cont
      (f' := fun s ↦ Real.exp (c * s) * (c * E s - Real.sqrt (E s) * ‖(p s).2‖ ^ 2))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ico] at hs
      have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul c).exp
      have hval : Real.exp (c * s) * c * E s +
          Real.exp (c * s) * (-Real.sqrt (E s) * ‖(p s).2‖ ^ 2) =
          Real.exp (c * s) * (c * E s - Real.sqrt (E s) * ‖(p s).2‖ ^ 2) := by ring
      exact (hval ▸ hexp.mul (hE_d s hs)).hasDerivWithinAt
    · rw [interior_Ico] at hs
      have hv_sq : ‖(p s).2‖ ^ 2 ≤ 2 * E s := by
        linarith [half_norm_sq_le_ldStateEnergy hf.bddBelow (p s)]
      have hprod_le : Real.sqrt (E s) * ‖(p s).2‖ ^ 2 ≤ c * E s :=
        (mul_le_mul (Real.sqrt_le_sqrt (hE_le s (Set.Ioo_subset_Ico_self hs))) hv_sq
          (sq_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by dsimp [c]; ring)
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hprod_le)
  have hmul := mul_le_mul_of_nonneg_left
    (by simpa using hG_mono ⟨le_rfl, hT_pos⟩ ht ht.1 : E 0 ≤ Real.exp (c * t) * E t)
    (Real.exp_pos (-c * t)).le
  have hexp1 : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [← mul_assoc, hexp1, one_mul] at hmul
  have hc_nn : 0 ≤ c := by positivity
  have hexp_mono : Real.exp (-2 * Real.sqrt (E 0) * T) ≤ Real.exp (-c * t) :=
    Real.exp_le_exp.mpr (by dsimp [c] at hc_nn ⊢; nlinarith [ht.2])
  exact (mul_le_mul_of_nonneg_right hexp_mono (ldStateEnergy_nonneg hf.bddBelow (p 0))).trans hmul

private lemma no_finite_blowup_ldVectorField {f : H → ℝ} {x₀ v₀ : H} {T : ℝ} {p : ℝ → H × H}
    (hf : IsSmoothConvexLowerBounded f) (hp₀ : (x₀, v₀) ∈ ldActiveDomain f)
    (hp : ODE.IsForwardODESolIco (ldVectorField f) (ldActiveDomain f) (x₀, v₀) T p)
    (hexit : ∀ K : Set (H × H), IsCompact K → K ⊆ ldActiveDomain f →
      ∃ t₀ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₀ T, p t ∉ K) : False := by
  have hT_pos : 0 < T := hp.pos
  let x : ℝ → H := fun t ↦ (p t).1
  let v : ℝ → H := fun t ↦ (p t).2
  let E : ℝ → ℝ := fun t ↦ ldStateEnergy f (p t)
  have hE₀_pos : 0 < E 0 := by
    dsimp [E]; rw [hp.apply_zero]
    rwa [ldActiveDomain_eq_setOf_ldStateEnergy_pos hf.bddBelow] at hp₀
  obtain ⟨hE_le, hE_ge⟩ := bounds_ldStateEnergy_of_forwardSol hf hp
  have hx_d_ioo : ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (v t) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt ht)
  have hv_d_ioo : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt v (-Real.sqrt (E t) • v t - gradient f (x t)) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (hp.hasDerivAt ht)
  let Cv_val : ℝ := Real.sqrt (2 * E 0)
  have hv_norm_le : ∀ t ∈ Set.Ico 0 T, ‖v t‖ ≤ Cv_val := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (v t))]
    exact Real.sqrt_le_sqrt
      (by linarith [half_norm_sq_le_ldStateEnergy hf.bddBelow (p t), hE_le t ht])
  have hx_lip : LipschitzOnWith ⟨Cv_val, Real.sqrt_nonneg _⟩ x (Set.Ioo 0 T) :=
    (convex_Ioo 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hx_d_ioo t ht).hasDerivWithinAt)
      (fun t ht ↦ hv_norm_le t (Set.Ioo_subset_Ico_self ht))
  obtain ⟨x_T, hx_lim⟩ := tendsto_nhdsLT_of_lipschitzOnWith hT_pos hx_lip
  have hx_cont_ioo : ContinuousOn x (Set.Ioo 0 T) :=
    (continuous_fst.comp_continuousOn hp.continuousOn).mono Set.Ioo_subset_Ico_self
  have hx0_lim : Tendsto x (𝓝[>] 0) (𝓝 (x 0)) := by
    have hc : ContinuousWithinAt x (Set.Ioo 0 T) 0 :=
      ((continuous_fst.comp_continuousOn hp.continuousOn) 0 ⟨le_rfl, hT_pos⟩).mono
        Set.Ioo_subset_Ico_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hT_pos] at hc
  let xBar : ℝ → H := extendFrom (Set.Ioo 0 T) x
  have hKx_comp : IsCompact (xBar '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn
    (continuousOn_Icc_extendFrom_Ioo hx_cont_ioo hx0_lim hx_lim)
  obtain ⟨Mg, hMg⟩ := hKx_comp.bddAbove_image hf.continuous_gradient.norm.continuousOn
  let Ca_val : ℝ := Real.sqrt (E 0) * Cv_val + max Mg 0
  have ha_norm_le : ∀ t ∈ Set.Ioo 0 T,
      ‖-Real.sqrt (E t) • v t - gradient f (x t)‖ ≤ Ca_val := fun t ht ↦ by
    have ht_ico := Set.Ioo_subset_Ico_self ht
    have hx_mem : x t ∈ xBar '' Set.Icc 0 T :=
      ⟨t, Set.Ioo_subset_Icc_self ht, extendFrom_extends hx_cont_ioo t ht⟩
    have hgrad_le : ‖gradient f (x t)‖ ≤ max Mg 0 :=
      (hMg (Set.mem_image_of_mem _ hx_mem)).trans (le_max_left _ _)
    have hsmul_le : ‖-Real.sqrt (E t) • v t‖ ≤ Real.sqrt (E 0) * Cv_val := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (Real.sqrt_le_sqrt (hE_le t ht_ico)) (hv_norm_le t ht_ico)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add hsmul_le hgrad_le)
  have hv_lip : LipschitzOnWith ⟨Ca_val, add_nonneg (by positivity) (le_max_right _ _)⟩ v
      (Set.Ioo 0 T) :=
    (convex_Ioo 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hv_d_ioo t ht).hasDerivWithinAt) ha_norm_le
  obtain ⟨v_T, hv_lim⟩ := tendsto_nhdsLT_of_lipschitzOnWith hT_pos hv_lip
  have hp_lim : Tendsto p (𝓝[<] T) (𝓝 (x_T, v_T)) := hx_lim.prodMk_nhds hv_lim
  have hp0_lim : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) := by
    have hc := (hp.continuousOn 0 ⟨le_rfl, hT_pos⟩).mono Set.Ioo_subset_Ico_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hT_pos] at hc
  let pBar : ℝ → H × H := extendFrom (Set.Ioo 0 T) p
  have hpBar_cont : ContinuousOn pBar (Set.Icc 0 T) :=
    continuousOn_Icc_extendFrom_Ioo (hp.continuousOn.mono Set.Ioo_subset_Ico_self) hp0_lim hp_lim
  have hpBar_zero : pBar 0 = p 0 := eq_lim_at_left_extendFrom_Ioo hT_pos hp0_lim
  have hpBar_T : pBar T = (x_T, v_T) := eq_lim_at_right_extendFrom_Ioo hT_pos hp_lim
  have hpBar_ico : ∀ t ∈ Set.Ico 0 T, pBar t = p t := fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hpBar_zero)
      (fun hgt ↦ extendFrom_extends (hp.continuousOn.mono Set.Ioo_subset_Ico_self) t ⟨hgt, ht.2⟩)
  have hE_lim : Tendsto E (𝓝[<] T) (𝓝 (ldStateEnergy f (x_T, v_T))) :=
    ((locallyLipschitz_ldStateEnergy hf).continuous.tendsto (x_T, v_T)).comp hp_lim
  have hne_bot : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0, hT_pos⟩
  have hET_pos : 0 < ldStateEnergy f (x_T, v_T) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hE₀_pos) <| ge_of_tendsto hE_lim <| by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
      exact hE_ge t (Set.Ioo_subset_Ico_self ht)
  let K : Set (H × H) := pBar '' Set.Icc 0 T
  have hK_sub : K ⊆ ldActiveDomain f := by
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [hpBar_ico t ⟨ht.1, hlt⟩]; exact hp.mem_domain ⟨ht.1, hlt⟩
    · rw [hpBar_T, ldActiveDomain_eq_setOf_ldStateEnergy_pos hf.bddBelow]; exact hET_pos
  obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.image_of_continuousOn hpBar_cont) hK_sub
  exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨t₀, Set.Ico_subset_Icc_self ht₀, hpBar_ico t₀ ht₀⟩

/-- **Global existence for `(LD)`**: under `IsSmoothConvexLowerBounded f`, for every initial time
`t₀ : ℝ` and initial state `(x₀, v₀) : H × H`, there exists a global trajectory `x : ℝ → H` of
`(LD)` on `[t₀, +∞)`. -/
theorem exists_isLDSolution {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f)
    (t₀ : ℝ) (x₀ v₀ : H) : ∃ x : ℝ → H, IsLDSolution f t₀ x₀ v₀ x := by
  by_cases hp₀ : (x₀, v₀) ∈ argminSet f ×ˢ ({0} : Set H)
  · rcases hp₀ with ⟨hx₀, hv₀⟩
    rw [Set.mem_singleton_iff] at hv₀; subst hv₀
    exact ⟨fun _ ↦ x₀, isLDSolution_const_of_mem_argminSet (hf.differentiableAt x₀) hx₀⟩
  · have hp₀_act : (x₀, v₀) ∈ ldActiveDomain f := hp₀
    rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_ldActiveDomain hf.continuous)
        (locallyLipschitzOn_ldVectorField hf) hp₀_act with
      ⟨p, hp, _⟩ | ⟨_, _, p, _, hp, _, hexit⟩
    · exact ⟨fun t ↦ (p (t - t₀ + 0)).1,
        (isLDSolution_zero_of_globalForwardODESol hf hp).time_shift⟩
    · exact False.elim (no_finite_blowup_ldVectorField hf hp₀_act hp hexit)

/-- **Global existence and uniqueness for `(LD)`**: under `IsSmoothConvexLowerBounded f`, for every
initial time `t₀ : ℝ` and initial state `(x₀, v₀) : H × H`, there exists a global trajectory `x` of
`(LD)` on `[t₀, +∞)`, unique up to equality on `Set.Ici t₀`. -/
theorem existsUnique_isLDSolution {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f)
    (t₀ : ℝ) (x₀ v₀ : H) :
    ∃ x : ℝ → H, IsLDSolution f t₀ x₀ v₀ x ∧
      ∀ y : ℝ → H, IsLDSolution f t₀ x₀ v₀ y → Set.EqOn y x (Set.Ici t₀) := by
  obtain ⟨x, hx⟩ := exists_isLDSolution hf t₀ x₀ v₀
  exact ⟨x, hx, fun y hy ↦ hy.eqOn_Ici hf hx⟩

/-- Canonical global trajectory of `(LD)` starting at time `t₀` with initial state `(x₀, v₀)`,
returning `fun _ ↦ x₀` outside `IsSmoothConvexLowerBounded f` or for `t < t₀`. -/
noncomputable def ldTrajectory (f : H → ℝ) (t₀ : ℝ) (x₀ v₀ : H) : ℝ → H :=
  @dite _ (IsSmoothConvexLowerBounded f) (Classical.propDecidable _)
    (fun hf ↦ fun t ↦
      @ite _ (t₀ ≤ t) (Classical.propDecidable _)
        ((exists_isLDSolution hf t₀ x₀ v₀).choose t) x₀)
    (fun _ ↦ fun _ ↦ x₀)

theorem ldTrajectory_def (f : H → ℝ) (t₀ : ℝ) (x₀ v₀ : H) :
    ldTrajectory f t₀ x₀ v₀ =
      @dite _ (IsSmoothConvexLowerBounded f) (Classical.propDecidable _)
        (fun hf ↦ fun t ↦
          @ite _ (t₀ ≤ t) (Classical.propDecidable _)
            ((exists_isLDSolution hf t₀ x₀ v₀).choose t) x₀)
        (fun _ ↦ fun _ ↦ x₀) := rfl

/-- Under `IsSmoothConvexLowerBounded f`, `ldTrajectory f t₀ x₀ v₀` solves `(LD)` on `[t₀, +∞)`. -/
theorem isLDSolution_ldTrajectory {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f)
    (t₀ : ℝ) (x₀ v₀ : H) : IsLDSolution f t₀ x₀ v₀ (ldTrajectory f t₀ x₀ v₀) := by
  refine (exists_isLDSolution hf t₀ x₀ v₀).choose_spec.congr_Ici fun t ht ↦ ?_
  rw [ldTrajectory_def, dite_eq_left hf]
  exact (ite_eq_left (Set.mem_Ici.mp ht)).symm

/-- Initial position `ldTrajectory f t₀ x₀ v₀ t₀ = x₀` (unconditional). -/
@[simp, grind =]
theorem ldTrajectory_init (f : H → ℝ) (t₀ : ℝ) (x₀ v₀ : H) :
    ldTrajectory f t₀ x₀ v₀ t₀ = x₀ := by
  by_cases hf : IsSmoothConvexLowerBounded f
  · exact (isLDSolution_ldTrajectory hf t₀ x₀ v₀).apply_init
  · rw [ldTrajectory_def, dite_eq_right hf]

/-- Initial right-hand velocity `derivWithin (ldTrajectory f t₀ x₀ v₀) (Set.Ici t₀) t₀ = v₀` under
`IsSmoothConvexLowerBounded f`. -/
@[grind =]
theorem derivWithin_ldTrajectory_init {f : H → ℝ} (hf : IsSmoothConvexLowerBounded f)
    (t₀ : ℝ) (x₀ v₀ : H) :
    derivWithin (ldTrajectory f t₀ x₀ v₀) (Set.Ici t₀) t₀ = v₀ :=
  (isLDSolution_ldTrajectory hf t₀ x₀ v₀).derivWithin_init

/-- Any global `(LD)` solution `y` agrees with `ldTrajectory f t₀ x₀ v₀` on `Set.Ici t₀`. -/
theorem eqOn_ldTrajectory {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {y : ℝ → H}
    (hf : IsSmoothConvexLowerBounded f) (hy : IsLDSolution f t₀ x₀ v₀ y) :
    Set.EqOn y (ldTrajectory f t₀ x₀ v₀) (Set.Ici t₀) :=
  hy.eqOn_Ici hf (isLDSolution_ldTrajectory hf t₀ x₀ v₀)

end GlobalExistenceUniqueness

end Papers.arxiv_2311_10053
