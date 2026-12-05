module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.BackupSafety
public import PaperLib.Analysis.ODE.LyapunovComparison

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reduced-Order Model Safety: Ideal Tracking and Input-to-State Safe Backup Sets

Formalization of Section III, Theorem 3, and Theorem 4 of Molnar and Ames, *Safety-Critical
Control with Bounded Inputs via
Reduced Order Models* (`arXiv:2303.03247v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_03247.hasDerivWithinAt_reducedState`: disturbed reduced-order dynamics
  $\dot{x} = f(x) + g(x) u + d$ along closed-loop full-order trajectories
  (`(eq:disturbedsystem)`).
- `Papers.arxiv_2303_03247.mem_fosBackupSet_iff_mem_backupEnlargedSet`: equivalence
  $X \in \mathcal{C}_{\rm I} \iff P(X) \in \mathcal{S}_{\rm I}$.
- `Papers.arxiv_2303_03247.idealTrackingSafeSet_subset_fosBackupSet`,
  `Papers.arxiv_2303_03247.idealTrackingSafeSet_subset_fosSafeSet`: inclusions
  $\mathcal{C}_{\rm d}(t) \subseteq \mathcal{C}_{\rm I} \subseteq \mathcal{C}$.
- `Papers.arxiv_2303_03247.ideal_tracking_safety`,
  `Papers.arxiv_2303_03247.ideal_tracking_safety_of_contDiffFlow`: forward invariance of
  $\mathcal{C}_{\rm d}(t)$ and full-order safety under exponential tracking decay (Theorem 3,
  ), in flow-explicit form (guarded at $A = 0$ and
  $D = 0 \vee D_{\rm b} = 0$) and in `IsBackupData` + $C^1$ backup-field form via
  `FlowRegularity`.
- `Papers.arxiv_2303_03247.ideal_tracking_safety_nontrivial_witness`: non-degenerate 3D-to-2D
  bounded-input joint-hypothesis witness for `ideal_tracking_safety`.
- `Papers.arxiv_2303_03247.issf_quadratic_bound`,
  `Papers.arxiv_2303_03247.issfTrackingSafeSet_subset_preimage_robustBackupNeighborhood`,
  `Papers.arxiv_2303_03247.issf_backup_safety`,
  `Papers.arxiv_2303_03247.issf_backup_safety_of_contDiffFlow`,
  `Papers.arxiv_2303_03247.mem_issfTrackingSafeSet_safe_margin`: ISSf quadratic
  completion-of-squares bound (`(eq:ISSf_proof)`), projection into $\mathcal{S}_{\rm d}$, forward
  invariance of $\mathcal{C}_{\rm d}(t)$ for all $A, B \ge 0$ (Theorem 4, ) in
  flow-explicit (guarded at $A = 0$, $B = 0$) and `IsBackupData` + $C^1$ backup-field forms, and
  Remark 2's $O(B / \sigma)$-margin bound near $\mathcal{C}$.

## Source correspondence & formalization notes

- `2022_acc.tex` (`arXiv:2303.03247v1`), Section III:
  - Eq. `(eq:disturbedsystem)`: `hasDerivWithinAt_reducedState`.
  - Section III-A, Theorem 3:
    `mem_fosBackupSet_iff_mem_backupEnlargedSet`, `idealTrackingSafeSet_subset_fosBackupSet`,
    `idealTrackingSafeSet_subset_fosSafeSet`, `ideal_tracking_safety`,
    `ideal_tracking_safety_of_contDiffFlow`, `ideal_tracking_safety_nontrivial_witness`
    (incorporating `HasInwardBackupDirection` at $A = 0$; see
    `Papers/arxiv_2303_03247/README.md` (`## Formalization Notes`) and `Errata.lean`).
  - Section III-B, Theorem 4 and Remark 2: `issf_quadratic_bound`,
    `issfTrackingSafeSet_subset_preimage_robustBackupNeighborhood`, `issf_backup_safety`,
    `issf_backup_safety_of_contDiffFlow`, `mem_issfTrackingSafeSet_safe_margin`.
-/

public section

open Filter Metric Set Topology
open scoped Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2303_03247

section Helpers

variable {N M n m : ℕ}

private lemma neg_opNorm_mul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) : -(‖L‖ * ‖v‖) ≤ L v := by
  have h1 := L.le_opNorm v; rw [Real.norm_eq_abs] at h1; linarith [neg_abs_le (L v)]

private lemma continuousOn_of_isGlobalForwardODESol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) : ContinuousOn x (Ici 0) :=
  fun t ht ↦ ((ODE.isGlobalForwardODESol_iff.mp hx).2.2 t ht).continuousWithinAt

private lemma tube_pos_of_compact_Icc {T tstar : ℝ} (hT : 0 ≤ T) (htstar : 0 ≤ tstar)
    {F : ℝ → ℝ → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Ici 0))
    (hF_pos : ∀ θ ∈ Icc 0 T, 0 < F θ tstar) :
    ∃ δ > 0, ∀ θ ∈ Icc 0 T, ∀ t ∈ Icc tstar (tstar + δ), 0 < F θ t := by
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hloc : ∀ θ : Icc (0 : ℝ) T, ∃ r > 0,
      ∀ θ' ∈ ball θ r, ∀ t ∈ ball tstar r ∩ Ici 0, 0 < F θ'.1 t := fun θ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hF_cont (θ.1, tstar) ⟨θ.2, htstar⟩) (F θ.1 tstar / 2) (half_pos (hF_pos θ.1 θ.2))
    refine ⟨r, hr, fun θ' hθ' t ht ↦ ?_⟩
    have hdist : dist (θ'.1, t) (θ.1, tstar) < r := max_lt hθ' ht.1
    have hval := hball ⟨θ'.2, ht.2⟩ hdist
    simp only [Function.uncurry_apply_pair, Real.dist_eq] at hval
    linarith [(abs_lt.mp hval).1, hF_pos θ.1 θ.2]
  choose r hr_pos hr_ball using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun θ : Icc (0 : ℝ) T ↦ ball θ (r θ))
    (fun _ ↦ isOpen_ball) (fun θ _ ↦ mem_iUnion.mpr ⟨θ, mem_ball_self (hr_pos θ)⟩)
  have hs_ne : s.Nonempty := by
    by_contra hsempty; rw [Finset.not_nonempty_iff_eq_empty.mp hsempty] at hs
    simpa using hs (mem_univ (⟨0, ⟨le_rfl, hT⟩⟩ : Icc (0 : ℝ) T))
  let δ : ℝ := s.inf' hs_ne (fun θ ↦ r θ / 2)
  refine ⟨δ, (Finset.lt_inf'_iff hs_ne).mpr fun θ _ ↦ half_pos (hr_pos θ), fun θ hθ t ht ↦ ?_⟩
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_s, hball_θ⟩ := by simpa using hs (mem_univ (⟨θ, hθ⟩ : Icc (0 : ℝ) T))
  have hδ_le : δ ≤ r ⟨θ₀, hθ₀_Icc⟩ / 2 := Finset.inf'_le (fun θ ↦ r θ / 2) hθ₀_s
  refine hr_ball ⟨θ₀, hθ₀_Icc⟩ ⟨θ, hθ⟩ hball_θ t ⟨?_, htstar.trans ht.1⟩
  rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2, hδ_le, hr_pos ⟨θ₀, hθ₀_Icc⟩]

private lemma right_pos_of_continuousOn {tstar : ℝ} (htstar : 0 ≤ tstar)
    {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Ici 0)) (hG_pos : 0 < G tstar) :
    ∃ δ > 0, ∀ t ∈ Icc tstar (tstar + δ), 0 < G t := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hG_cont tstar htstar)
    (G tstar / 2) (half_pos hG_pos)
  refine ⟨r / 2, half_pos hr, fun t ht ↦ ?_⟩
  have hdist : dist t tstar < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, hr]
  have hval := hball (htstar.trans ht.1) hdist; rw [Real.dist_eq] at hval
  linarith [(abs_lt.mp hval).1]

private lemma fderiv_comp_surjective_ne_zero
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → F} {h : F → G} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x))
    (hsurj : Function.Surjective (fderiv ℝ g x)) (hh_ne : fderiv ℝ h (g x) ≠ 0) :
    fderiv ℝ (fun y ↦ h (g y)) x ≠ 0 := fun hcomp ↦ by
  rw [show (fun y ↦ h (g y)) = h ∘ g from rfl, fderiv_comp x hh hg] at hcomp
  apply hh_ne; ext v; obtain ⟨w, rfl⟩ := hsurj v; simpa using DFunLike.congr_fun hcomp w

private lemma barrier_nonneg_of_step_ineq {B B' : ℝ → ℝ} {b gamma : ℝ}
    (hB : ContinuousOn B (Icc 0 b)) (hBd : ∀ s ∈ Ico 0 b, HasDerivWithinAt B (B' s) (Ici s) s)
    (hB0 : 0 ≤ B 0) (hle : ∀ s ∈ Ico 0 b, -(gamma * B s) ≤ B' s) :
    ∀ t ∈ Icc 0 b, 0 ≤ B t := fun t ht ↦ by
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -B s)
    (V' := fun s ↦ -B' s) (a := 0) (b := b) (lam := gamma) hB.neg
    (fun s hs ↦ (hBd s hs).neg) (fun s hs ↦ by linarith [hle s hs]) ht
  have h0 : -B 0 * Real.exp (-(gamma * (t - 0))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB0) (Real.exp_pos _).le
  linarith

private lemma hasDerivWithinAt_exp_barrier
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {P' : EuclideanSpace ℝ (Fin n)} {c c₀ lam t : ℝ}
    (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 φ) (hx : HasDerivWithinAt x P' (Ici t) t) :
    HasDerivWithinAt (fun s ↦ h (φ (x s)) - c * Real.exp (-lam * s) + c₀)
      (fderiv ℝ (fun y ↦ h (φ y)) (x t) P' + lam * c * Real.exp (-lam * t)) (Ici t) t := by
  have h1 : HasDerivWithinAt (fun s ↦ h (φ (x s)))
      (fderiv ℝ (fun y ↦ h (φ y)) (x t) P') (Ici t) t :=
    HasFDerivAt.comp_hasDerivWithinAt (f := x) (l := fun y ↦ h (φ y)) t
      ((hh.comp hφ).differentiable one_ne_zero).differentiableAt.hasFDerivAt hx
  have hexp : HasDerivAt (fun s ↦ c * Real.exp (-lam * s))
      (-(lam * c * Real.exp (-lam * t))) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact (hmul.exp.const_mul c).congr_deriv (by ring)
  exact ((h1.sub hexp.hasDerivWithinAt).add_const c₀).congr_deriv (by ring)

end Helpers

section SectionIII

variable {N M n m : ℕ}

/-- **Reduced-order state dynamics** (Section III, eq. `(eq:disturbedsystem)`):
along a global forward solution $X(t)$ of the closed-loop full-order system
$\dot{X} = F(X) + G(X) K(X, k(P(X)))$, the projected state $x(t) = P(X(t))$ satisfies
$\dot{x} = f(x) + g(x) k(x) + d$. -/
theorem hasDerivWithinAt_reducedState
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ}
    {K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (Fin N)} {X : ℝ → EuclideanSpace ℝ (Fin N)}
    (hX : ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) univ X₀ X)
    {t : ℝ} (ht : 0 ≤ t) (hP : DifferentiableAt ℝ P (X t)) :
    HasDerivWithinAt (fun s ↦ P (X s))
      (controlAffineRhs f g (P (X t)) (k (P (X t))) +
        romDiscrepancy F G f g P K (X t) (k (P (X t)))) (Ici 0) t := by
  have hXt : HasDerivWithinAt X (fosClosedLoopField F G K k P (X t)) (Ici 0) t :=
    (ODE.isGlobalForwardODESol_iff.mp hX).2.2 t ht
  refine (hP.hasFDerivAt.comp_hasDerivWithinAt t hXt).congr_deriv ?_
  rw [fosClosedLoopField_apply, romDiscrepancy_apply, add_sub_cancel]

private lemma barrier_pair_invariant_of_strict_interior
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x P' : ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M_h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {M_hb : EuclideanSpace ℝ (Fin n) → ℝ}
    {T lam gamma gamma_b c c_b c₀ c_b₀ : ℝ}
    (hT : 0 ≤ T) (hh : ContDiff ℝ 1 h) (hh_b : ContDiff ℝ 1 h_b)
    (hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun y ↦ φ_b θ y))
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt x (P' s) (Ici s) s)
    (hMh_cont : ContinuousOn (Function.uncurry fun θ t ↦ M_h θ (x t)) (Icc 0 T ×ˢ Ici 0))
    (hMhb_cont : ContinuousOn (fun t ↦ M_hb (x t)) (Ici 0))
    (hM_mem : ∀ y, (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ M_h θ y) → 0 ≤ M_hb y → y ∈ S)
    (h_sub : ∀ y t,
      (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ y) - c * Real.exp (-lam * t) + c₀) →
      0 ≤ h_b (φ_b T y) - c_b * Real.exp (-lam * t) + c_b₀ → y ∈ S)
    (h_strict : ∀ y t,
      (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ y) - c * Real.exp (-lam * t) + c₀) →
      0 ≤ h_b (φ_b T y) - c_b * Real.exp (-lam * t) + c_b₀ →
      (∀ θ ∈ Icc (0 : ℝ) T, 0 < M_h θ y) ∧ 0 < M_hb y)
    (h0 : (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ (x 0)) - c * Real.exp (-lam * 0) + c₀) ∧
      0 ≤ h_b (φ_b T (x 0)) - c_b * Real.exp (-lam * 0) + c_b₀)
    (hstep : ∀ s ≥ (0 : ℝ), x s ∈ S →
      (∀ θ ∈ Icc (0 : ℝ) T,
        -(gamma * (h (φ_b θ (x s)) - c * Real.exp (-lam * s) + c₀)) ≤
          fderiv ℝ (fun y ↦ h (φ_b θ y)) (x s) (P' s) + lam * c * Real.exp (-lam * s)) ∧
      -(gamma_b * (h_b (φ_b T (x s)) - c_b * Real.exp (-lam * s) + c_b₀)) ≤
        fderiv ℝ (fun y ↦ h_b (φ_b T y)) (x s) (P' s) + lam * c_b * Real.exp (-lam * s)) :
    ∀ t ≥ (0 : ℝ),
      (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ (x t)) - c * Real.exp (-lam * t) + c₀) ∧
      0 ≤ h_b (φ_b T (x t)) - c_b * Real.exp (-lam * t) + c_b₀ := by
  let H : ℝ → ℝ → ℝ := fun θ s ↦ h (φ_b θ (x s)) - c * Real.exp (-lam * s) + c₀
  let Hb : ℝ → ℝ := fun s ↦ h_b (φ_b T (x s)) - c_b * Real.exp (-lam * s) + c_b₀
  intro t_target ht_target; let T₀ : ℝ := t_target + 1
  suffices hall : ∀ t ∈ Icc 0 T₀, (∀ θ ∈ Icc 0 T, 0 ≤ H θ t) ∧ 0 ≤ Hb t from
    hall t_target ⟨ht_target, by linarith⟩
  by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad, hbad_prop⟩ := hnot
  let Bad : Set ℝ := {t ∈ Icc 0 T₀ | ¬((∀ θ ∈ Icc 0 T, 0 ≤ H θ t) ∧ 0 ≤ Hb t)}
  have hBad_ne : Bad.Nonempty := ⟨t_bad, ht_bad, fun ⟨h1, h2⟩ ↦ (hbad_prop h1).not_ge h2⟩
  have hBad_bdd : BddBelow Bad := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tstar : ℝ := sInf Bad
  have htstar_nonneg : 0 ≤ tstar := le_csInf hBad_ne fun _ hs ↦ hs.1.1
  have htstar_le : tstar ≤ T₀ := by
    obtain ⟨s, hs⟩ := hBad_ne; exact (csInf_le hBad_bdd hs).trans hs.1.2
  have hbefore : ∀ s ∈ Ico 0 tstar, (∀ θ ∈ Icc 0 T, 0 ≤ H θ s) ∧ 0 ≤ Hb s := fun s hs ↦ by
    by_contra hs_bad
    exact not_lt_of_ge (csInf_le hBad_bdd ⟨⟨hs.1, hs.2.le.trans htstar_le⟩, hs_bad⟩) hs.2
  have hH_cont : ∀ θ ∈ Icc 0 T, ContinuousOn (H θ) (Ici 0) := fun θ hθ ↦
    (((hh.continuous.comp (hφ_smooth θ hθ).continuous).comp_continuousOn
      hx_cont).sub (by fun_prop)).add continuousOn_const
  have hHb_cont : ContinuousOn Hb (Ici 0) :=
    (((hh_b.continuous.comp (hφ_smooth T ⟨hT, le_rfl⟩).continuous).comp_continuousOn
      hx_cont).sub (by fun_prop)).add continuousOn_const
  have hXtstar : (∀ θ ∈ Icc 0 T, 0 ≤ H θ tstar) ∧ 0 ≤ Hb tstar := by
    rcases eq_or_lt_of_le htstar_nonneg with ht0 | ht_pos
    · rw [← ht0]; simpa [H, Hb] using h0
    · have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
      exact ⟨fun θ hθ ↦ ge_of_tendsto
          ((hH_cont θ hθ tstar htstar_nonneg).mono Ico_subset_Ici_self)
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).1 θ hθ),
        ge_of_tendsto ((hHb_cont tstar htstar_nonneg).mono Ico_subset_Ici_self)
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).2)⟩
  have htstar_lt : tstar < T₀ := lt_of_le_of_ne htstar_le fun heq ↦ by
    obtain ⟨s, hs⟩ := hBad_ne
    rcases eq_or_lt_of_le hs.1.2 with rfl | hlt
    · exact hs.2 (heq ▸ hXtstar)
    · exact hs.2 (hbefore s ⟨hs.1.1, heq ▸ hlt⟩)
  obtain ⟨hM_pos, hMb_pos⟩ := h_strict (x tstar) tstar hXtstar.1 hXtstar.2
  obtain ⟨δ₁, hδ₁, htube₁⟩ := tube_pos_of_compact_Icc hT htstar_nonneg hMh_cont hM_pos
  obtain ⟨δ₂, hδ₂, htube₂⟩ := right_pos_of_continuousOn htstar_nonneg hMhb_cont hMb_pos
  let δ : ℝ := min (min δ₁ δ₂) ((T₀ - tstar) / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos (sub_pos.mpr htstar_lt))
  have hS_ext : ∀ t ∈ Icc 0 (tstar + δ), x t ∈ S := fun t ht ↦ by
    rcases lt_or_ge t tstar with hlt | hge
    · exact h_sub (x t) t (hbefore t ⟨ht.1, hlt⟩).1 (hbefore t ⟨ht.1, hlt⟩).2
    · exact hM_mem (x t)
        (fun θ hθ ↦ (htube₁ θ hθ t ⟨hge, ht.2.trans (add_le_add_right
          ((min_le_left _ _).trans (min_le_left δ₁ δ₂)) tstar)⟩).le)
        (htube₂ t ⟨hge, ht.2.trans (add_le_add_right
          ((min_le_left _ _).trans (min_le_right δ₁ δ₂)) tstar)⟩).le
  have hbar_ext : ∀ t ∈ Icc 0 (tstar + δ), (∀ θ ∈ Icc 0 T, 0 ≤ H θ t) ∧ 0 ≤ Hb t := fun t ht ↦
    ⟨fun θ hθ ↦ barrier_nonneg_of_step_ineq ((hH_cont θ hθ).mono fun _ hs ↦ hs.1)
      (fun s hs ↦ hasDerivWithinAt_exp_barrier hh (hφ_smooth θ hθ) (hx_deriv s hs.1))
      (by simpa [H] using h0.1 θ hθ)
      (fun s hs ↦ (hstep s hs.1 (hS_ext s (Ico_subset_Icc_self hs))).1 θ hθ) t ht,
    barrier_nonneg_of_step_ineq (hHb_cont.mono fun _ hs ↦ hs.1)
      (fun s hs ↦ hasDerivWithinAt_exp_barrier hh_b (hφ_smooth T ⟨hT, le_rfl⟩) (hx_deriv s hs.1))
      (by simpa [Hb] using h0.2)
      (fun s hs ↦ (hstep s hs.1 (hS_ext s (Ico_subset_Icc_self hs))).2) t ht⟩
  have hle_tstar : tstar + δ ≤ tstar := le_csInf hBad_ne fun s hs ↦ by
    by_contra hlt; exact hs.2 (hbar_ext s ⟨hs.1.1, (not_le.mp hlt).le⟩)
  linarith

/-- Equivalence $X \in \mathcal{C}_{\rm I} \iff P(X) \in \mathcal{S}_{\rm I}$ between the lifted
full-order backup set and the reduced-order enlarged invariant set (Section III). -/
theorem mem_fosBackupSet_iff_mem_backupEnlargedSet {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X : EuclideanSpace ℝ (Fin N)} :
    X ∈ fosBackupSet h h_b φ_b P T ↔ P X ∈ backupEnlargedSet h h_b φ_b T := Iff.rfl

/-- Inclusion $\mathcal{C}_{\rm d}(t) \subseteq \mathcal{C}_{\rm I}$ under ideal exponential
tracking when $\gamma, \gamma_{\rm b} < \lambda$ (Section III-A). -/
theorem idealTrackingSafeSet_subset_fosBackupSet {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {T D D_b A lam gamma gamma_b t : ℝ}
    (hD : 0 ≤ D) (hDb : 0 ≤ D_b) (hA : 0 ≤ A) (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam) :
    idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t ⊆
      fosBackupSet h h_b φ_b P T := fun X hX ↦ by
  rw [mem_idealTrackingSafeSet_iff] at hX; rw [mem_fosBackupSet_iff]
  have h_lt := sub_pos.mpr hγ_lt; have hb_lt := sub_pos.mpr hγb_lt
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · have h1 := hX.1 θ hθ; rw [idealTrackingBarrier_apply] at h1
    have : 0 ≤ D * A * Real.exp (-lam * t) / (lam - gamma) := by positivity
    linarith
  · have h2 := hX.2; rw [idealTrackingBarrier_apply] at h2
    have : 0 ≤ D_b * A * Real.exp (-lam * t) / (lam - gamma_b) := by positivity
    linarith

/-- Inclusion $\mathcal{C}_{\rm d}(t) \subseteq \mathcal{C}$ in the full-order safe set
(Section III-A). -/
theorem idealTrackingSafeSet_subset_fosSafeSet
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {T D D_b A lam gamma gamma_b t : ℝ} (hT : 0 ≤ T) (hφ₀ : ∀ x, φ_b 0 x = x)
    (hD : 0 ≤ D) (hDb : 0 ≤ D_b) (hA : 0 ≤ A) (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam) :
    idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t ⊆ fosSafeSet h P := by
  intro X hX
  rw [mem_fosSafeSet_iff, ← hφ₀ (P X)]
  exact (mem_fosBackupSet_iff.mp
    (idealTrackingSafeSet_subset_fosBackupSet hD hDb hA hγ_lt hγb_lt hX)).1 0 ⟨le_rfl, hT⟩

/-- **Safety with Ideal Tracking**: if the ROM tracking discrepancy decays exponentially
$\|d(t)\| \le A \mathrm{e}^{-\lambda t}$ with $\gamma, \gamma_{\rm b} < \lambda$, the ROM
controller $k$ is locally Lipschitz and satisfies the backup CBF inequalities
`(eq:backup_condition)` with linear comparison functions $\alpha(r) = \gamma r$ and
$\alpha_{\rm b}(r) = \gamma_{\rm b} r$ on $\mathcal{S}_{\rm I}$ (together with
`HasInwardBackupDirection` when $A = 0$, joint gradient continuity when $A = 0$, and Jacobian
surjectivity when $A > 0$ with $D = 0$ or $D_{\rm b} = 0$), then any full-order closed-loop
trajectory starting in $\mathcal{C}_{\rm d}(0)$ remains in
$\mathcal{C}_{\rm d}(t) \subseteq \mathcal{C}$ for all $t \ge 0$. -/
theorem ideal_tracking_safety
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ}
    {K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (Fin N)} {X : ℝ → EuclideanSpace ℝ (Fin N)}
    {T D D_b A lam gamma gamma_b : ℝ}
    (hT : 0 ≤ T) (hγ : 0 < gamma) (hγb : 0 < gamma_b)
    (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam)
    (hreg : IsRegularZeroLevel h) (hreg_b : IsRegularZeroLevel h_b)
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hk : LocallyLipschitz k)
    (hφ₀ : ∀ x, φ_b 0 x = x)
    (hφ_cont : ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x))
    (hfd_h_cont : A = 0 → ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_surj : 0 < A → (D = 0 ∨ D_b = 0) →
      ∀ θ ∈ Icc (0 : ℝ) T, ∀ x, Function.Surjective (fderiv ℝ (fun y ↦ φ_b θ y) x))
    (hk_backup : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T, -(gamma * h (φ_b θ x)) ≤ composedHDot h f g φ_b θ x (k x)) ∧
      -(gamma_b * h_b (φ_b T x)) ≤ composedHDot h_b f g φ_b T x (k x))
    (hD : 0 ≤ D) (hDb : 0 ≤ D_b)
    (hgrad : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T, ‖fderiv ℝ (fun y ↦ h (φ_b θ y)) x‖ ≤ D) ∧
      ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ≤ D_b)
    (hP : ContDiff ℝ 1 P)
    (hX : ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) univ X₀ X)
    (hd : IdealTrackingBound A lam
      (fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))))
    (hX₀ : X₀ ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b 0)
    (hinw : A = 0 → HasInwardBackupDirection h h_b φ_b T) :
    ∀ t ≥ (0 : ℝ),
      X t ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t ∧
      X t ∈ fosSafeSet h P := by
  obtain ⟨hA_nonneg, _, hd_bound⟩ := hd
  let d (t : ℝ) : EuclideanSpace ℝ (Fin n) := romDiscrepancy F G f g P K (X t) (k (P (X t)))
  have hmem_safe : ∀ t ≥ (0 : ℝ),
      X t ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t := by
    rcases eq_or_lt_of_le hA_nonneg with rfl | hA_pos
    · have hd0 (t : ℝ) (ht : 0 ≤ t) : d t = 0 :=
        norm_le_zero_iff.mp (by simpa [d] using hd_bound t ht)
      have hPX_sol : ODE.IsGlobalForwardODESol (closedLoopField f g k) univ (P X₀)
          (fun s ↦ P (X s)) :=
        ODE.isGlobalForwardODESol_iff.mpr ⟨by rw [(ODE.isGlobalForwardODESol_iff.mp hX).1],
          fun _ _ ↦ mem_univ _, fun t ht ↦ by
            have hderiv := hasDerivWithinAt_reducedState (f := f) (g := g) hX ht
              (hP.differentiable one_ne_zero).differentiableAt
            rwa [show romDiscrepancy F G f g P K (X t) (k (P (X t))) = d t from rfl,
              hd0 t ht, add_zero] at hderiv⟩
      have hPX₀ : P X₀ ∈ backupEnlargedSet h h_b φ_b T :=
        mem_fosBackupSet_iff_mem_backupEnlargedSet.mp
          (idealTrackingSafeSet_subset_fosBackupSet hD hDb le_rfl hγ_lt hγb_lt hX₀)
      have hinv := backup_controller_forward_invariant_of_flow hT hreg.1 hreg_b.1 hf hg hk
        hφ_cont hφ_smooth (hfd_h_cont rfl) (hinw rfl)
        (ODE.isClassKInf_mul_left hγ) (ODE.isClassKInf_mul_left hγb) hk_backup
      intro t ht; have hPXt := hinv (P X₀) hPX₀ (fun s ↦ P (X s)) hPX_sol t ht
      rw [mem_backupEnlargedSet_iff] at hPXt; rw [mem_idealTrackingSafeSet_iff]
      refine ⟨fun θ hθ ↦ ?_, ?_⟩
      · rw [idealTrackingBarrier_apply]; simpa using hPXt.1 θ hθ
      · rw [idealTrackingBarrier_apply]; simpa using hPXt.2
    · have hPX_cont := hP.continuous.comp_continuousOn (continuousOn_of_isGlobalForwardODESol hX)
      have h_lt := sub_pos.mpr hγ_lt; have hb_lt := sub_pos.mpr hγb_lt
      have hstrict_one {h₀ : EuclideanSpace ℝ (Fin n) → ℝ}
          {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
          {y : EuclideanSpace ℝ (Fin n)} {D₀ γ₀ t : ℝ} (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < lam)
          (hD₀ : 0 ≤ D₀) (hreg₀ : IsRegularZeroLevel h₀) (hφs : ContDiff ℝ 1 φ)
          (hφs_surj : D₀ = 0 → Function.Surjective (fderiv ℝ φ y)) (hback : 0 ≤ h₀ (φ y))
          (hmem : 0 ≤ h₀ (φ y) - D₀ * A / (lam - γ₀) * Real.exp (-lam * t))
          (hgr : ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖ ≤ D₀) : 0 < h₀ (φ y) := by
        rcases eq_or_lt_of_le hD₀ with rfl | hD₀_pos
        · exact lt_of_le_of_ne hback fun heq ↦ fderiv_comp_surjective_ne_zero
            (hφs.differentiable one_ne_zero).differentiableAt
            (hreg₀.1.differentiable one_ne_zero).differentiableAt (hφs_surj rfl)
            (hreg₀.2 _ heq.symm) (norm_le_zero_iff.mp hgr)
        · have : 0 < lam - γ₀ := sub_pos.mpr hγ₀_lt
          have hbuf : 0 < D₀ * A / (lam - γ₀) * Real.exp (-lam * t) := by positivity
          linarith
      have hstep_one {h₀ : EuclideanSpace ℝ (Fin n) → ℝ}
          {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
          {y d_s : EuclideanSpace ℝ (Fin n)} {D₀ γ₀ s : ℝ} (hD₀ : 0 ≤ D₀) (hγ₀_lt : γ₀ < lam)
          (hcb : -(γ₀ * h₀ (φ y)) ≤ fderiv ℝ (fun z ↦ h₀ (φ z)) y (controlAffineRhs f g y (k y)))
          (hgr : ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖ ≤ D₀) (hds : ‖d_s‖ ≤ A * Real.exp (-lam * s)) :
          -(γ₀ * (h₀ (φ y) - D₀ * A / (lam - γ₀) * Real.exp (-lam * s))) ≤
            fderiv ℝ (fun z ↦ h₀ (φ z)) y (controlAffineRhs f g y (k y) + d_s) +
              lam * (D₀ * A / (lam - γ₀)) * Real.exp (-lam * s) := by
        have hcs := neg_opNorm_mul_norm_le (fderiv ℝ (fun z ↦ h₀ (φ z)) y) d_s
        have hbound := mul_le_mul hgr hds (norm_nonneg _) hD₀
        have halg : -(D₀ * (A * Real.exp (-lam * s))) +
            lam * (D₀ * A / (lam - γ₀)) * Real.exp (-lam * s) =
            γ₀ * (D₀ * A / (lam - γ₀) * Real.exp (-lam * s)) := by
          field_simp [(sub_pos.mpr hγ₀_lt).ne']; ring
        rw [map_add]; linarith
      have hsub_y (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
          (h1 : ∀ θ ∈ Icc (0 : ℝ) T,
            0 ≤ h (φ_b θ y) - D * A / (lam - gamma) * Real.exp (-lam * t) + 0)
          (h2 : 0 ≤ h_b (φ_b T y) - D_b * A / (lam - gamma_b) * Real.exp (-lam * t) + 0) :
          y ∈ backupEnlargedSet h h_b φ_b T := mem_backupEnlargedSet_iff.mpr ⟨fun θ hθ ↦
        (by positivity : 0 ≤ D * A / (lam - gamma) * Real.exp (-lam * t)).trans
          (sub_nonneg.mp (by simpa only [add_zero] using h1 θ hθ)),
        (by positivity : 0 ≤ D_b * A / (lam - gamma_b) * Real.exp (-lam * t)).trans
          (sub_nonneg.mp (by simpa only [add_zero] using h2))⟩
      have hinv := barrier_pair_invariant_of_strict_interior (x := fun s ↦ P (X s))
        (P' := fun s ↦ controlAffineRhs f g (P (X s)) (k (P (X s))) + d s)
        (S := backupEnlargedSet h h_b φ_b T) (M_h := fun θ y ↦ h (φ_b θ y))
        (M_hb := fun y ↦ h_b (φ_b T y)) (lam := lam) (gamma := gamma) (gamma_b := gamma_b)
        (c := D * A / (lam - gamma)) (c_b := D_b * A / (lam - gamma_b)) (c₀ := 0) (c_b₀ := 0)
        hT hreg.1 hreg_b.1 hφ_smooth hPX_cont
        (fun s hs ↦ (hasDerivWithinAt_reducedState (f := f) (g := g) hX hs
          (hP.differentiable one_ne_zero).differentiableAt).mono (Ici_subset_Ici.mpr hs))
        (hreg.1.continuous.comp_continuousOn (hφ_cont.comp
          (continuousOn_fst.prodMk (hPX_cont.comp continuousOn_snd
            (fun (_ : ℝ × ℝ) (hp : _ ∈ Icc 0 T ×ˢ Ici 0) ↦ hp.2)))
          (fun p hp ↦ ⟨hp.1, mem_univ _⟩)))
        ((hreg_b.1.continuous.comp
          (hφ_smooth T ⟨hT, le_rfl⟩).continuous).comp_continuousOn hPX_cont)
        (fun _ h1 h2 ↦ mem_backupEnlargedSet_iff.mpr ⟨h1, h2⟩) hsub_y
        (fun y t h1 h2 ↦ have hy := hsub_y y t h1 h2; ⟨fun θ hθ ↦ hstrict_one hγ hγ_lt hD hreg
          (hφ_smooth θ hθ) (fun hD0 ↦ hφ_surj hA_pos (Or.inl hD0) θ hθ y)
          ((mem_backupEnlargedSet_iff.mp hy).1 θ hθ)
          (by simpa using h1 θ hθ) ((hgrad y hy).1 θ hθ), hstrict_one hγb hγb_lt hDb hreg_b
          (hφ_smooth T ⟨hT, le_rfl⟩)
          (fun hDb0 ↦ hφ_surj hA_pos (Or.inr hDb0) T ⟨hT, le_rfl⟩ y)
          (mem_backupEnlargedSet_iff.mp hy).2 (by simpa using h2) (hgrad y hy).2⟩)
        ⟨fun θ hθ ↦ by
          simpa [idealTrackingBarrier_apply, mul_div_assoc,
            (ODE.isGlobalForwardODESol_iff.mp hX).1] using
            (mem_idealTrackingSafeSet_iff.mp hX₀).1 θ hθ,
         by
          simpa [idealTrackingBarrier_apply, mul_div_assoc,
            (ODE.isGlobalForwardODESol_iff.mp hX).1] using
            (mem_idealTrackingSafeSet_iff.mp hX₀).2⟩
        (fun s hs hPXs ↦ ⟨fun θ hθ ↦ by
          simpa only [add_zero] using hstep_one hD hγ_lt ((hk_backup (P (X s)) hPXs).1 θ hθ)
            ((hgrad (P (X s)) hPXs).1 θ hθ) (hd_bound s hs), by
          simpa only [add_zero] using hstep_one hDb hγb_lt (hk_backup (P (X s)) hPXs).2
            (hgrad (P (X s)) hPXs).2 (hd_bound s hs)⟩)
      intro t ht; rw [mem_idealTrackingSafeSet_iff]
      refine ⟨fun θ hθ ↦ ?_, ?_⟩
      · rw [idealTrackingBarrier_apply, ← div_mul_eq_mul_div]; simpa using (hinv t ht).1 θ hθ
      · rw [idealTrackingBarrier_apply, ← div_mul_eq_mul_div]; simpa using (hinv t ht).2
  exact fun t ht ↦ ⟨hmem_safe t ht,
    idealTrackingSafeSet_subset_fosSafeSet hT hφ₀ hD hDb hA_nonneg hγ_lt hγb_lt (hmem_safe t ht)⟩

/-- **Safety with Ideal Tracking (Theorem 3, $C^1$ backup flow form)**: under `IsBackupData`
and $C^1$ regularity of the closed-loop backup vector field $f + g k_{\rm b}$, all backup-flow
continuity, differentiability, sensitivity-continuity, and Jacobian-bijectivity hypotheses are
discharged automatically via `FlowRegularity`, yielding forward invariance of
$\mathcal{C}_{\rm d}(t) \subseteq \mathcal{C}$. -/
theorem ideal_tracking_safety_of_contDiffFlow
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ}
    {K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {k k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (Fin N)} {X : ℝ → EuclideanSpace ℝ (Fin N)}
    {T D D_b A lam gamma gamma_b : ℝ}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    (hT : 0 ≤ T) (hγ : 0 < gamma) (hγb : 0 < gamma_b)
    (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam)
    (hk : LocallyLipschitz k)
    (hk_backup : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T, -(gamma * h (φ_b θ x)) ≤ composedHDot h f g φ_b θ x (k x)) ∧
      -(gamma_b * h_b (φ_b T x)) ≤ composedHDot h_b f g φ_b T x (k x))
    (hD : 0 ≤ D) (hDb : 0 ≤ D_b)
    (hgrad : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T, ‖fderiv ℝ (fun y ↦ h (φ_b θ y)) x‖ ≤ D) ∧
      ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ≤ D_b)
    (hP : ContDiff ℝ 1 P)
    (hX : ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) univ X₀ X)
    (hd : IdealTrackingBound A lam
      (fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))))
    (hX₀ : X₀ ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b 0)
    (hinw : A = 0 → HasInwardBackupDirection h h_b φ_b T) :
    ∀ t ≥ (0 : ℝ),
      X t ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t ∧
      X t ∈ fosSafeSet h P :=
  ideal_tracking_safety hT hγ hγb hγ_lt hγb_lt hback.reg_h hback.reg_hb
    hback.lip_f hback.lip_g hk (fun x ↦ (hback.flow_sol x).apply_zero)
    (continuousOn_flow_of_contDiff hfb_c1 hback.flow_sol hT)
    (fun _ hθ ↦ contDiff_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ.1)
    (fun _ ↦ continuousOn_fderiv_comp_flow_of_isGlobalForwardODESol
      hfb_c1 hback.flow_sol hT hback.reg_h.1)
    (fun _ _ _ hθ x ↦
      (bijective_fderiv_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ.1 x).2)
    hk_backup hD hDb hgrad hP hX hd hX₀ hinw

/-- **ISSf quadratic completion-of-squares bound** (`(eq:ISSf_proof)`):
for $\sigma > 0$ and $\|d\|^2 \le A \mathrm{e}^{-\lambda t} + B$,
$\sigma g_{\mathrm{norm}}^2 - g_{\mathrm{norm}} \|d\| \ge
-\frac{A \mathrm{e}^{-\lambda t} + B}{4 \sigma}$. -/
theorem issf_quadratic_bound {d : EuclideanSpace ℝ (Fin n)} {A B lam sigma gNorm t : ℝ}
    (hσ : 0 < sigma) (hd : ‖d‖ ^ 2 ≤ A * Real.exp (-lam * t) + B) :
    -(A * Real.exp (-lam * t) + B) / (4 * sigma) ≤ sigma * gNorm ^ 2 - gNorm * ‖d‖ := by
  rw [div_le_iff₀ (by positivity : 0 < 4 * sigma)]
  nlinarith [sq_nonneg (2 * sigma * gNorm - ‖d‖)]

private lemma issf_inward_pos_of_eq_zero {h₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w y : EuclideanSpace ℝ (Fin n)} {B σ γ : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ) (hγ : 0 < γ)
    (hreg₀ : IsRegularZeroLevel h₀) (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_surj : B = 0 → Function.Surjective (fderiv ℝ φ y))
    (hcb : -(γ * h₀ (φ y)) + σ * ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖ ^ 2 ≤
      fderiv ℝ (fun z ↦ h₀ (φ z)) y w)
    (hy0 : h₀ (φ y) + B / (4 * σ * γ) = 0) : 0 < fderiv ℝ (fun z ↦ h₀ (φ z)) y w := by
  have hy_val : h₀ (φ y) = -(B / (4 * σ * γ)) := by linarith
  have hlin : -(γ * h₀ (φ y)) = B / (4 * σ) := by rw [hy_val]; field_simp [hγ.ne']
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hne := fderiv_comp_surjective_ne_zero
      (hφ_smooth.differentiable one_ne_zero).differentiableAt
      (hreg₀.1.differentiable one_ne_zero).differentiableAt (hφ_surj rfl)
      (hreg₀.2 _ (by simpa using hy_val))
    have hnorm_pos : 0 < σ * ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖ ^ 2 :=
      mul_pos hσ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
    rw [hlin, zero_div, zero_add] at hcb; exact lt_of_lt_of_le hnorm_pos hcb
  · have hB_div : 0 < B / (4 * σ) := by positivity
    have hnorm_nn : 0 ≤ σ * ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖ ^ 2 := by positivity
    linarith

private lemma issf_fderiv_add_step {h₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y v d_s : EuclideanSpace ℝ (Fin n)} {A B lam σ γ s : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hγ_lt : γ < lam)
    (hcb : -(γ * h₀ (φ y)) + σ * ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖ ^ 2 ≤
      fderiv ℝ (fun z ↦ h₀ (φ z)) y v)
    (hds : ‖d_s‖ ^ 2 ≤ A * Real.exp (-lam * s) + B) :
    -(γ * (h₀ (φ y) - A / (4 * σ * (lam - γ)) * Real.exp (-lam * s) + B / (4 * σ * γ))) ≤
      fderiv ℝ (fun z ↦ h₀ (φ z)) y (v + d_s) +
        lam * (A / (4 * σ * (lam - γ))) * Real.exp (-lam * s) := by
  have hcs := neg_opNorm_mul_norm_le (fderiv ℝ (fun z ↦ h₀ (φ z)) y) d_s
  have hquad := issf_quadratic_bound (gNorm := ‖fderiv ℝ (fun z ↦ h₀ (φ z)) y‖) hσ hds
  rw [neg_div] at hquad
  have hstep : -(γ * h₀ (φ y)) - (A * Real.exp (-lam * s) + B) / (4 * σ) ≤
      fderiv ℝ (fun z ↦ h₀ (φ z)) y (v + d_s) := by rw [map_add]; linarith
  have halg : -(γ * (h₀ (φ y) - A / (4 * σ * (lam - γ)) * Real.exp (-lam * s) +
      B / (4 * σ * γ))) = -(γ * h₀ (φ y)) - (A * Real.exp (-lam * s) + B) / (4 * σ) +
        lam * (A / (4 * σ * (lam - γ))) * Real.exp (-lam * s) := by
    field_simp [(sub_pos.mpr hγ_lt).ne', hσ.ne', hγ.ne']; ring
  exact (le_of_eq halg).trans (add_le_add_left hstep _)

/-- Projection of the ISSf time-varying safe set into the relaxed backup neighborhood:
$X \in \mathcal{C}_{\rm d}(t) \implies P(X) \in \mathcal{S}_{\rm d}$. -/
theorem issfTrackingSafeSet_subset_preimage_robustBackupNeighborhood
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {T A B lam sigma sigma_b gamma gamma_b t : ℝ} (hA : 0 ≤ A) (hσ : 0 < sigma)
    (hσb : 0 < sigma_b) (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam) :
    issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t ⊆
      P ⁻¹' robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b := by
  intro X hX; rw [mem_issfTrackingSafeSet_iff] at hX
  rw [mem_preimage, mem_robustBackupNeighborhood_iff]
  have h_lt := sub_pos.mpr hγ_lt; have hb_lt := sub_pos.mpr hγb_lt
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · have h1 := hX.1 θ hθ; rw [issfTrackingBarrier_apply] at h1
    have hpos : 0 ≤ A * Real.exp (-lam * t) / (4 * sigma * (lam - gamma)) := by positivity
    linarith
  · have h2 := hX.2; rw [issfTrackingBarrier_apply] at h2
    have hpos : 0 ≤ A * Real.exp (-lam * t) / (4 * sigma_b * (lam - gamma_b)) := by positivity
    linarith

/-- **Input-to-State Safe Backup Set Invariance**: under the relaxed tracking bound
$\|d(t)\|^2 \le A \mathrm{e}^{-\lambda t} + B$ with $A, B \ge 0$,
$\gamma, \gamma_{\rm b} < \lambda$, and $\sigma, \sigma_{\rm b} > 0$, if $k$ is locally
Lipschitz and satisfies the robustified backup CBF conditions `(eq:backup_condition_robust)` on
$\mathcal{S}_{\rm d}$ (with joint gradient continuity when $A = 0$ and Jacobian surjectivity when
$A = 0$ and $B = 0$), then any full-order closed-loop trajectory starting in
$\mathcal{C}_{\rm d}(0)$ remains in $\mathcal{C}_{\rm d}(t)$ for all $t \ge 0$. -/
theorem issf_backup_safety
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ}
    {K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (Fin N)} {X : ℝ → EuclideanSpace ℝ (Fin N)}
    {T A B lam sigma sigma_b gamma gamma_b : ℝ}
    (hT : 0 ≤ T) (hσ : 0 < sigma) (hσb : 0 < sigma_b)
    (hγ : 0 < gamma) (hγb : 0 < gamma_b)
    (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam)
    (hreg : IsRegularZeroLevel h) (hreg_b : IsRegularZeroLevel h_b)
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hk : LocallyLipschitz k)
    (hφ_cont : ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x))
    (hfd_h_cont : A = 0 → ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_surj : A = 0 → B = 0 →
      ∀ θ ∈ Icc (0 : ℝ) T, ∀ x, Function.Surjective (fderiv ℝ (fun y ↦ φ_b θ y) x))
    (hk_robust : ∀ x ∈ robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b,
      (∀ θ ∈ Icc (0 : ℝ) T,
        -(gamma * h (φ_b θ x)) + sigma * ‖fderiv ℝ (fun y ↦ h (φ_b θ y)) x‖ ^ 2 ≤
          composedHDot h f g φ_b θ x (k x)) ∧
      -(gamma_b * h_b (φ_b T x)) + sigma_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 ≤
        composedHDot h_b f g φ_b T x (k x))
    (hP : ContDiff ℝ 1 P)
    (hX : ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) univ X₀ X)
    (hd : ISSTrackingBound A B lam
      (fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))))
    (hX₀ : X₀ ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b 0) :
    ∀ t ≥ (0 : ℝ),
      X t ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t := by
  obtain ⟨hA_nonneg, hB_nonneg, _, hd_bound⟩ := hd
  let d : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))
  have hPX_cont : ContinuousOn (fun s ↦ P (X s)) (Ici 0) :=
    hP.continuous.comp_continuousOn (continuousOn_of_isGlobalForwardODESol hX)
  have hPX_deriv : ∀ s ≥ (0 : ℝ),
      HasDerivWithinAt (fun t ↦ P (X t))
        (controlAffineRhs f g (P (X s)) (k (P (X s))) + d s) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_reducedState (f := f) (g := g) hX hs
      ((hP.differentiable one_ne_zero).differentiableAt)).mono (Ici_subset_Ici.mpr hs)
  rcases eq_or_lt_of_le hA_nonneg with rfl | hA_pos
  · let c₀ := B / (4 * sigma * gamma); let c_b₀ := B / (4 * sigma_b * gamma_b)
    let h_shift (y : EuclideanSpace ℝ (Fin n)) := h y + c₀
    let hb_shift (y : EuclideanSpace ℝ (Fin n)) := h_b y + c_b₀
    have hh_shift := hreg.1.add (contDiff_const (c := c₀))
    have hhb_shift := hreg_b.1.add (contDiff_const (c := c_b₀))
    have hS_eq : backupEnlargedSet h_shift hb_shift φ_b T =
        robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b := by
      ext y; simp only [mem_backupEnlargedSet_iff, mem_superlevelSet_iff,
        mem_robustBackupNeighborhood_iff, h_shift, hb_shift, c₀, c_b₀, neg_le_iff_add_nonneg]
    have hiff (t : ℝ) (X' : EuclideanSpace ℝ (Fin N)) :
        X' ∈ issfTrackingSafeSet h h_b φ_b P T 0 B lam sigma sigma_b gamma gamma_b t ↔
          P X' ∈ backupEnlargedSet h_shift hb_shift φ_b T := by
      simp only [mem_issfTrackingSafeSet_iff, issfTrackingBarrier_apply,
        mem_backupEnlargedSet_iff, mem_superlevelSet_iff, h_shift, hb_shift, c₀, c_b₀,
        zero_mul, zero_div, sub_zero]
    have hinw_shift : HasInwardBackupDirection h_shift hb_shift φ_b T := fun y hy ↦ by
      have hy_rob := hS_eq ▸ hy
      refine ⟨closedLoopField f g k y, fun θ hθ hy0 ↦ ?_, fun hyb0 ↦ ?_⟩
      · rw [fderiv_add_const c₀]; exact issf_inward_pos_of_eq_zero hB_nonneg hσ hγ hreg
          (hφ_smooth θ hθ) (fun hB0 ↦ hφ_surj rfl hB0 θ hθ y) ((hk_robust y hy_rob).1 θ hθ) hy0
      · rw [fderiv_add_const c_b₀]; exact issf_inward_pos_of_eq_zero hB_nonneg hσb hγb hreg_b
          (hφ_smooth T ⟨hT, le_rfl⟩) (fun hB0 ↦ hφ_surj rfl hB0 T ⟨hT, le_rfl⟩ y)
          (hk_robust y hy_rob).2 hyb0
    have htan_shift : ∀ y ∈ backupEnlargedSet h_shift hb_shift φ_b T, ∀ t ≥ (0 : ℝ),
        closedLoopField f g k y + d t ∈
          tangentConeAt ℝ≥0 (backupEnlargedSet h_shift hb_shift φ_b T) y := fun y hy t ht ↦ by
      have hy_rob := hS_eq ▸ hy
      refine mem_tangentConeAt_backupEnlargedSet hT hh_shift hhb_shift hφ_cont hφ_smooth
        ((hfd_h_cont rfl).congr fun p _ ↦ fderiv_add_const c₀) hinw_shift hy
        (fun θ hθ hy0 ↦ ?_) (fun hyb0 ↦ ?_)
      · rw [fderiv_add_const c₀]
        simpa only [h_shift, c₀, hy0, d, closedLoopField_apply, zero_div, zero_mul, sub_zero,
          mul_zero, neg_zero, add_zero] using
          issf_fderiv_add_step hσ hγ hγ_lt ((hk_robust y hy_rob).1 θ hθ) (hd_bound t ht)
      · rw [fderiv_add_const c_b₀]
        simpa only [hb_shift, c_b₀, hyb0, d, closedLoopField_apply, zero_div, zero_mul, sub_zero,
          mul_zero, neg_zero, add_zero] using
          issf_fderiv_add_step hσb hγb hγb_lt (hk_robust y hy_rob).2 (hd_bound t ht)
    have hviab := disturbed_nagumo_viability (isClosed_backupEnlargedSet hT hh_shift.continuous
        hhb_shift.continuous (fun θ hθ ↦ (hφ_smooth θ hθ).continuous))
      (locallyLipschitz_closedLoopField hf hg hk) hPX_cont
      (by rw [(ODE.isGlobalForwardODESol_iff.mp hX).1]; exact (hiff 0 X₀).mp hX₀)
      hPX_deriv htan_shift
    exact fun t ht ↦ (hiff t (X t)).mpr (hviab t ht)
  · have h_lt := sub_pos.mpr hγ_lt; have hb_lt := sub_pos.mpr hγb_lt
    have hinv := barrier_pair_invariant_of_strict_interior (x := fun s ↦ P (X s))
      (P' := fun s ↦ controlAffineRhs f g (P (X s)) (k (P (X s))) + d s)
      (S := robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b)
      (M_h := fun θ y ↦ h (φ_b θ y) + B / (4 * sigma * gamma))
      (M_hb := fun y ↦ h_b (φ_b T y) + B / (4 * sigma_b * gamma_b))
      (lam := lam) (gamma := gamma) (gamma_b := gamma_b)
      (c := A / (4 * sigma * (lam - gamma))) (c_b := A / (4 * sigma_b * (lam - gamma_b)))
      (c₀ := B / (4 * sigma * gamma)) (c_b₀ := B / (4 * sigma_b * gamma_b))
      hT (hh := hreg.1) (hh_b := hreg_b.1) hφ_smooth hPX_cont hPX_deriv
      ((hreg.1.continuous.comp_continuousOn (hφ_cont.comp
        (continuousOn_fst.prodMk (hPX_cont.comp continuousOn_snd
          (fun (_ : ℝ × ℝ) (hp : _ ∈ Icc 0 T ×ˢ Ici 0) ↦ hp.2)))
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩))).add
        continuousOn_const)
      (((hreg_b.1.continuous.comp
        (hφ_smooth T ⟨hT, le_rfl⟩).continuous).comp_continuousOn hPX_cont).add continuousOn_const)
      (fun _ h1 h2 ↦ mem_robustBackupNeighborhood_iff.mpr
        ⟨fun θ hθ ↦ by linarith [h1 θ hθ], by linarith⟩)
      (fun y t h1 h2 ↦ mem_robustBackupNeighborhood_iff.mpr ⟨fun θ hθ ↦ by
        have : 0 ≤ A / (4 * sigma * (lam - gamma)) * Real.exp (-lam * t) := by positivity
        linarith [h1 θ hθ], by
        have : 0 ≤ A / (4 * sigma_b * (lam - gamma_b)) * Real.exp (-lam * t) := by positivity
        linarith [h2]⟩)
      (fun y t h1 h2 ↦ ⟨fun θ hθ ↦ by
        have : 0 < A / (4 * sigma * (lam - gamma)) * Real.exp (-lam * t) := by positivity
        linarith [h1 θ hθ], by
        have : 0 < A / (4 * sigma_b * (lam - gamma_b)) * Real.exp (-lam * t) := by positivity
        linarith [h2]⟩)
      ⟨fun θ hθ ↦ by simpa [issfTrackingBarrier_apply, mul_div_assoc,
          (ODE.isGlobalForwardODESol_iff.mp hX).1] using
          (mem_issfTrackingSafeSet_iff.mp hX₀).1 θ hθ,
       by simpa [issfTrackingBarrier_apply, mul_div_assoc,
          (ODE.isGlobalForwardODESol_iff.mp hX).1] using (mem_issfTrackingSafeSet_iff.mp hX₀).2⟩
      (fun s hs hPXs ↦ ⟨fun θ hθ ↦
        issf_fderiv_add_step hσ hγ hγ_lt ((hk_robust (P (X s)) hPXs).1 θ hθ) (hd_bound s hs),
        issf_fderiv_add_step hσb hγb hγb_lt (hk_robust (P (X s)) hPXs).2 (hd_bound s hs)⟩)
    exact fun t ht ↦ mem_issfTrackingSafeSet_iff.mpr ⟨fun θ hθ ↦ by
      rw [issfTrackingBarrier_apply, ← div_mul_eq_mul_div]; exact (hinv t ht).1 θ hθ, by
      rw [issfTrackingBarrier_apply, ← div_mul_eq_mul_div]; exact (hinv t ht).2⟩

/-- **Input-to-State Safe Backup Set Invariance (Theorem 4, $C^1$ backup flow form)**: under
`IsBackupData` and $C^1$ regularity of the closed-loop backup vector field $f + g k_{\rm b}$,
all backup-flow continuity, differentiability, sensitivity-continuity, and Jacobian-bijectivity
hypotheses are discharged automatically via `FlowRegularity`, yielding forward invariance of
$\mathcal{C}_{\rm d}(t)$ for all $t \ge 0$. -/
theorem issf_backup_safety_of_contDiffFlow
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ}
    {K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {k k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (Fin N)} {X : ℝ → EuclideanSpace ℝ (Fin N)}
    {T A B lam sigma sigma_b gamma gamma_b : ℝ}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    (hT : 0 ≤ T) (hσ : 0 < sigma) (hσb : 0 < sigma_b)
    (hγ : 0 < gamma) (hγb : 0 < gamma_b)
    (hγ_lt : gamma < lam) (hγb_lt : gamma_b < lam)
    (hk : LocallyLipschitz k)
    (hk_robust : ∀ x ∈ robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b,
      (∀ θ ∈ Icc (0 : ℝ) T,
        -(gamma * h (φ_b θ x)) + sigma * ‖fderiv ℝ (fun y ↦ h (φ_b θ y)) x‖ ^ 2 ≤
          composedHDot h f g φ_b θ x (k x)) ∧
      -(gamma_b * h_b (φ_b T x)) + sigma_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 ≤
        composedHDot h_b f g φ_b T x (k x))
    (hP : ContDiff ℝ 1 P)
    (hX : ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) univ X₀ X)
    (hd : ISSTrackingBound A B lam
      (fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))))
    (hX₀ : X₀ ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b 0) :
    ∀ t ≥ (0 : ℝ),
      X t ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t :=
  issf_backup_safety hT hσ hσb hγ hγb hγ_lt hγb_lt hback.reg_h hback.reg_hb
    hback.lip_f hback.lip_g hk
    (continuousOn_flow_of_contDiff hfb_c1 hback.flow_sol hT)
    (fun _ hθ ↦ contDiff_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ.1)
    (fun _ ↦ continuousOn_fderiv_comp_flow_of_isGlobalForwardODESol
      hfb_c1 hback.flow_sol hT hback.reg_h.1)
    (fun _ _ _ hθ x ↦
      (bijective_fderiv_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ.1 x).2)
    hk_robust hP hX hd hX₀

/-- **ISSf safe-set margin bound** (Section III-B, Remark 2, eq.
`(eq:timevarying_extension_robust)`): any state $X \in \mathcal{C}_{\rm d}(t)$ satisfies
$h(P(X)) \ge -\frac{B}{4 \sigma \gamma}$, formalizing that $\mathcal{C}_{\rm d}(t)$ remains
within an $O(B / \sigma)$-margin of the safe set $\mathcal{C}$ as $\sigma$ increases. -/
theorem mem_issfTrackingSafeSet_safe_margin
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {T A B lam sigma sigma_b gamma gamma_b t : ℝ}
    (hT : 0 ≤ T) (hφ₀ : ∀ x, φ_b 0 x = x)
    (hA : 0 ≤ A) (hσ : 0 < sigma) (hγ : 0 < gamma) (hγ_lt : gamma < lam)
    {X : EuclideanSpace ℝ (Fin N)}
    (hX : X ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t) :
    -(B / (4 * sigma * gamma)) ≤ h (P X) := by
  have h0 := (mem_issfTrackingSafeSet_iff.mp hX).1 0 ⟨le_rfl, hT⟩
  rw [issfTrackingBarrier_apply, hφ₀] at h0
  have h_lt : 0 < lam - gamma := sub_pos.mpr hγ_lt
  have hpos : 0 ≤ A * Real.exp (-lam * t) / (4 * sigma * (lam - gamma)) := by positivity
  have hden : 0 < 4 * sigma * gamma := by positivity
  rw [← neg_div, div_le_iff₀ hden]
  have hmul := mul_nonneg (show 0 ≤ h (P X) + B / (4 * sigma * gamma) by linarith) hden.le
  rw [add_mul, div_mul_cancel₀ _ hden.ne'] at hmul
  linarith

end SectionIII

section NonDegenerateWitness
noncomputable section
private def witP (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![X 0, X 1]
private def witPCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := witP
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [witP]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [witP] }
private def witF (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2 * (X 2 - 1) / 10, -2 * (X 2 - 1) / 10, -2 * (X 2 - 1)]
private def witU : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, u i ∈ Icc (-5 : ℝ) 5}
private def witCtrl (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-5) (min 5 (-2 * x 0)), max (-5) (min 5 (-2 * x 1))]
private def witFlow (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-θ) • x
private def witTraj (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(1 / 10 : ℝ) * Real.exp (-2 * t), (1 / 10 : ℝ) * Real.exp (-2 * t), 1 + Real.exp (-2 * t)]

private lemma witCtrl_locallyLipschitz : LocallyLipschitz witCtrl := by
  have hs (a b : ℝ) :
      |max (-5 : ℝ) (min 5 (-2 * a)) - max (-5 : ℝ) (min 5 (-2 * b))| ≤ 2 * |a - b| := by
    have h1 := ((LipschitzWith.id.const_max (-5 : ℝ)).comp
      (LipschitzWith.id.const_min (5 : ℝ))).dist_le_mul (-2 * a) (-2 * b)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, NNReal.coe_one, one_mul, one_mul,
      show (-2 * a) - (-2 * b) = (-2 : ℝ) * (a - b) by ring, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; exact h1
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).locallyLipschitz
  have hc (i : Fin 2) : (witCtrl x i - witCtrl y i) ^ 2 ≤ 4 * (x i - y i) ^ 2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hs (x i) (y i)) 2
    rw [mul_pow, sq_abs, sq_abs] at hp; norm_num at hp; fin_cases i <;> simpa [witCtrl] using hp
  have hsq : ‖witCtrl x - witCtrl y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith [hc 0, hc 1]
  simpa [dist_eq_norm] using show ‖witCtrl x - witCtrl y‖ ≤ 2 * ‖x - y‖ from by
    nlinarith [norm_nonneg (witCtrl x - witCtrl y), norm_nonneg (x - y)]

private lemma witCtrl_eq_neg_two_smul {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 1) :
    witCtrl x = (-2 : ℝ) • x := by
  have hi (i : Fin 2) := abs_le.mp ((Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hx)
  have hm {a : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) : max (-5 : ℝ) (min 5 (-(2 * a))) = -(2 * a) := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ext i; fin_cases i
  · simp [witCtrl, hm (hi 0)]
  · simp [witCtrl, hm (hi 1)]

private lemma hasFDerivAt_witQuad (c θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖witFlow θ y‖ ^ 2)
      ((-(2 * Real.exp (-θ) ^ 2)) • innerSL ℝ x) x := by
  rw [show (fun y ↦ c - ‖witFlow θ y‖ ^ 2) = fun y ↦ c - Real.exp (-θ) ^ 2 * ‖y‖ ^ 2 from by
    ext y; simp [witFlow, norm_smul, Real.norm_eq_abs, mul_pow]]
  refine ((hasFDerivAt_const c x).sub
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (Real.exp (-θ) ^ 2))).congr_fderiv ?_
  ext v; simp [innerSL_apply_apply]; ring

private lemma witTraj_sol :
    ODE.IsGlobalForwardODESol (fosClosedLoopField witF (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) witCtrl witP) univ (witTraj 0) witTraj := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 10, 1 / 10, 1]
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  refine ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
    ((Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))).congr_deriv
      (by ring)
  refine ((hexp.smul_const v₀).add_const c₀ |>.congr_of_eventuallyEq (Eventually.of_forall
    fun s ↦ by ext i; fin_cases i <;> simp [witTraj, v₀, c₀] <;> ring) |>.congr_deriv ?_
    ).hasDerivWithinAt
  ext i; fin_cases i <;> simp [v₀, witF, witTraj] <;> ring

/-- Non-degenerate bounded-input joint-hypothesis witness for Theorem 3 (,
`ideal_tracking_safety`): a 3D-to-2D FOS-ROM system on $\mathcal{U} = [-5, 5]^2 \ne \mathbb{R}^2$
with $T = 1$, $D = 2$, $D_{\rm b} = 2/7$, $A = 1/5$, $\lambda = 2$, $\gamma = \gamma_{\rm b} = 1$,
and trajectory $X(t) = (\frac{1}{10}\mathrm{e}^{-2t}, \frac{1}{10}\mathrm{e}^{-2t},
1 + \mathrm{e}^{-2t})$ satisfying all hypotheses of `ideal_tracking_safety`, non-constant
$P(X(t)) \ne 0$, nonzero discrepancy $d(t) \ne 0$, and $X(t) \in \mathcal{C}_{\rm d}(t) \cap
\mathcal{C}$ for all $t \ge 0$. -/
theorem ideal_tracking_safety_nontrivial_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (k f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 2)))
      (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (h h_b : EuclideanSpace ℝ (Fin 2) → ℝ)
      (φ_b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (X : ℝ → EuclideanSpace ℝ (Fin 3)) (T D D_b A lam gamma gamma_b : ℝ),
      0 ≤ T ∧ 0 < gamma ∧ 0 < gamma_b ∧ gamma < lam ∧ gamma_b < lam ∧ 0 < D ∧ 0 < D_b ∧ 0 < A ∧
      Convex ℝ U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧ U ≠ Set.univ ∧
      IsBackupData f g U h h_b (fun _ ↦ 0) φ_b ∧ IsRegularZeroLevel h ∧ IsRegularZeroLevel h_b ∧
      LocallyLipschitz f ∧ LocallyLipschitz g ∧ LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧
      (∀ x, φ_b 0 x = x) ∧ ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ θ ∈ Icc (0 : ℝ) T, ∀ x, Function.Bijective (fderiv ℝ (fun y ↦ φ_b θ y) x)) ∧
      (∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T, -(gamma * h (φ_b θ x)) ≤ composedHDot h f g φ_b θ x (k x)) ∧
        -(gamma_b * h_b (φ_b T x)) ≤ composedHDot h_b f g φ_b T x (k x)) ∧
      (∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T, ‖fderiv ℝ (fun y ↦ h (φ_b θ y)) x‖ ≤ D) ∧
        ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ≤ D_b) ∧
      ContDiff ℝ 1 P ∧
      ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) univ (X 0) X ∧
      IdealTrackingBound A lam (fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))) ∧
      X 0 ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b 0 ∧
      (A = 0 → HasInwardBackupDirection h h_b φ_b T) ∧ P (X 0) ≠ P (X 1) ∧
      ∀ t ≥ (0 : ℝ), X t ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t ∧
        X t ∈ fosSafeSet h P ∧ X t ≠ 0 ∧ P (X t) ≠ 0 ∧
        romDiscrepancy F G f g P K (X t) (k (P (X t))) ≠ 0 := by
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let h_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) - ‖x‖ ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ ↦ 0
  refine ⟨witF, G, K, witCtrl, f, g, witU, witP, h, h_b, witFlow, witTraj,
    1, 2, 2 / 7, 1 / 5, 2, 1, 1, ?_⟩
  have hreg_fn {c : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hc : 0 < c) (hx : c - ‖x‖ ^ 2 = 0) :
      fderiv ℝ (fun y ↦ c - ‖y‖ ^ 2) x ≠ 0 := fun h0 ↦ by
    rw [show fderiv ℝ (fun y ↦ c - ‖y‖ ^ 2) x = (-(2 * Real.exp (-0) ^ 2)) • innerSL ℝ x from
      by simpa [witFlow] using (hasFDerivAt_witQuad c 0 x).fderiv] at h0
    have h1 : (-(2 * Real.exp (-0) ^ 2)) * inner ℝ x x = 0 := by
      simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul, zero_apply] using
        DFunLike.congr_fun h0 x
    rw [real_inner_self_eq_norm_sq, neg_zero, Real.exp_zero, one_pow, mul_one] at h1
    nlinarith
  have hreg : IsRegularZeroLevel h :=
    ⟨contDiff_const.sub (contDiff_norm_sq ℝ), fun _ hx ↦ hreg_fn zero_lt_one hx⟩
  have hreg_b : IsRegularZeroLevel h_b :=
    ⟨contDiff_const.sub (contDiff_norm_sq ℝ), fun _ hx ↦ hreg_fn (by norm_num) hx⟩
  have hback : IsBackupData f g witU h h_b (fun _ ↦ 0) witFlow :=
    ⟨hreg, hreg_b, fun x hx ↦ by simp only [mem_superlevelSet_iff, h_b, h] at hx ⊢; linarith,
      LipschitzWith.id.neg.locallyLipschitz, (LipschitzWith.const _).locallyLipschitz,
      (LipschitzWith.const 0).locallyLipschitz, fun _ _ i ↦ by simp,
      fun x₀ ↦ ⟨by simp [witFlow], fun _ _ ↦ trivial, fun t _ ↦ by
        have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        refine ((he.smul_const x₀).congr_deriv ?_).hasDerivWithinAt
        simp [closedLoopField_apply, controlAffineRhs_apply, f, witFlow, neg_smul]⟩,
      fun x hx θ hθ ↦ by
        simp only [mem_superlevelSet_iff, h_b, witFlow, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs] at hx ⊢
        have he2 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [sq_nonneg ‖x‖, Real.exp_nonneg (-θ)]⟩
  have hU_conv : Convex ℝ witU := (show witU = ⋂ i : Fin 2, {u : EuclideanSpace ℝ (Fin 2) |
      (EuclideanSpace.proj i).toLinearMap u ∈ Icc (-5 : ℝ) 5} from by ext u; simp [witU]) ▸
    convex_iInter fun i ↦ (convex_Icc (-5 : ℝ) 5).linear_preimage _
  have hU_bdd : Bornology.IsBounded witU := isBounded_iff_forall_norm_le.mpr ⟨10, fun u hu ↦ by
    have hsq : ‖u‖ ^ 2 ≤ 10 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2]
    nlinarith [norm_nonneg u]⟩
  have hfd_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun y ↦ h (witFlow p.1 y)) p.2) (Icc 0 1 ×ˢ univ) := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun y ↦ h (witFlow p.1 y)) p.2) =
        fun p ↦ (-(2 * Real.exp (-p.1) ^ 2)) • innerSL ℝ p.2 from by
      ext p v; simpa [h] using DFunLike.congr_fun (hasFDerivAt_witQuad 1 p.1 p.2).fderiv v]
    exact ((((Real.continuous_exp.comp continuous_neg).pow 2).const_mul 2).neg.comp
      continuous_fst |>.smul ((innerSL ℝ).continuous.comp continuous_snd)).continuousOn
  have hφ_bij : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x,
      Function.Bijective (fderiv ℝ (fun y ↦ witFlow θ y) x) := fun θ _ x ↦ by
    let L := Real.exp (-θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    rw [show (fun y ↦ witFlow θ y) = L from rfl, L.hasFDerivAt.fderiv]
    exact ⟨fun _ _ hy ↦ by
        simpa [L, smul_smul, ← Real.exp_add] using congr_arg (Real.exp θ • ·) hy,
      fun z ↦ ⟨Real.exp θ • z, by simp [L, smul_smul, ← Real.exp_add]⟩⟩
  have hx_le1 : ∀ {x}, x ∈ backupEnlargedSet h h_b witFlow 1 → ‖x‖ ≤ 1 := fun {x} hx ↦ by
    have h0 := (mem_backupEnlargedSet_iff.mp hx).1 0 ⟨le_rfl, zero_le_one⟩
    simp only [mem_superlevelSet_iff, witFlow, neg_zero, Real.exp_zero, one_smul, h] at h0
    nlinarith [norm_nonneg x]
  have hk_backup : ∀ x ∈ backupEnlargedSet h h_b witFlow 1,
      (∀ θ ∈ Icc (0 : ℝ) 1, -(1 * h (witFlow θ x)) ≤ composedHDot h f g witFlow θ x (witCtrl x)) ∧
      -(1 * h_b (witFlow 1 x)) ≤ composedHDot h_b f g witFlow 1 x (witCtrl x) := fun x hx ↦ by
    have hrhs : controlAffineRhs f g x (witCtrl x) = (-3 : ℝ) • x := by
      rw [witCtrl_eq_neg_two_smul (hx_le1 hx)]; ext i; fin_cases i <;> simp [f, g] <;> ring
    have hineq (c θ : ℝ) (hc : 0 ≤ c) : -(1 * (c - ‖witFlow θ x‖ ^ 2)) ≤
        fderiv ℝ (fun y ↦ c - ‖witFlow θ y‖ ^ 2) x (controlAffineRhs f g x (witCtrl x)) := by
      rw [(hasFDerivAt_witQuad c θ x).fderiv, hrhs]
      simp [innerSL_apply_apply, inner_smul_right, witFlow, norm_smul, mul_pow]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg (Real.exp (-θ))]
    exact ⟨fun θ _ ↦ by simpa [h, composedHDot_apply] using hineq 1 θ zero_le_one,
      by simpa [h_b, composedHDot_apply] using hineq (1 / 4) 1 (by norm_num)⟩
  have hgrad : ∀ x ∈ backupEnlargedSet h h_b witFlow 1,
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fun y ↦ h (witFlow θ y)) x‖ ≤ 2) ∧
      ‖fderiv ℝ (fun y ↦ h_b (witFlow 1 y)) x‖ ≤ 2 / 7 := fun x hx ↦ by
    have hfd (c θ : ℝ) : ‖fderiv ℝ (fun y ↦ c - ‖witFlow θ y‖ ^ 2) x‖ ≤
        2 * Real.exp (-θ) ^ 2 * ‖x‖ := by
      rw [(hasFDerivAt_witQuad c θ x).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hp : (0 : ℝ) < 2 * Real.exp (-θ) ^ 2 := by positivity
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) hp.le).trans_eq (by ring)
    have hexp2 : Real.exp (-1) ^ 2 ≤ 1 / 7 := by
      have he1 : (7 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [lt_trans (by norm_num : (2.7 : ℝ) < _) Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -1 = -2 by norm_num, Real.exp_neg, one_div]
      exact (inv_strictAnti₀ (by norm_num) he1).le
    refine ⟨fun θ hθ ↦ (hfd 1 θ).trans ?_, (hfd (1 / 4) 1).trans ?_⟩
    · have he1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hθ.1])
      nlinarith [hx_le1 hx, Real.exp_nonneg (-θ), sq_nonneg (Real.exp (-θ))]
    · nlinarith [hx_le1 hx]
  have hd_eq : ∀ t ≥ (0 : ℝ), romDiscrepancy witF G f g witP K (witTraj t)
      (witCtrl (witP (witTraj t))) =
      WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.exp (-2 * t), (1 / 10 : ℝ) * Real.exp (-2 * t)] := by
    intro t ht; have he2t : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hPx : ‖witP (witTraj t)‖ ≤ 1 := by
      have hsq : ‖witP (witTraj t)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [witP, witTraj]
        nlinarith [he2t, Real.exp_nonneg (-(2 * t))]
      nlinarith [norm_nonneg (witP (witTraj t))]
    rw [romDiscrepancy_apply,
      show fderiv ℝ witP (witTraj t) = witPCLM from witPCLM.hasFDerivAt.fderiv,
      witCtrl_eq_neg_two_smul hPx]
    ext i; fin_cases i <;> simp [witPCLM, witP, witF, f, g, G, K, witTraj] <;> ring
  have hd_bnd : IdealTrackingBound (1 / 5) 2
      (fun t ↦ romDiscrepancy witF G f g witP K (witTraj t) (witCtrl (witP (witTraj t)))) :=
    ⟨by norm_num, by norm_num, fun t ht ↦ by
      have hsq : ‖romDiscrepancy witF G f g witP K (witTraj t)
          (witCtrl (witP (witTraj t)))‖ ^ 2 ≤ ((1 / 5 : ℝ) * Real.exp (-2 * t)) ^ 2 := by
        rw [hd_eq t ht, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; nlinarith
      nlinarith [norm_nonneg (romDiscrepancy witF G f g witP K (witTraj t)
        (witCtrl (witP (witTraj t)))), Real.exp_nonneg (-2 * t)]⟩
  have hX0 : witTraj 0 ∈ idealTrackingSafeSet h h_b witFlow witP 1 2 (2 / 7) (1 / 5) 2 1 1 0 := by
    have hsq (θ : ℝ) (hθ : 0 ≤ θ) : ‖witFlow θ (witP (witTraj 0))‖ ^ 2 ≤ 1 / 50 := by
      have heθ : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [witFlow, witP, witTraj]
      nlinarith [Real.exp_nonneg (-θ), sq_nonneg (Real.exp (-θ))]
    refine mem_idealTrackingSafeSet_iff.mpr ⟨fun θ hθ ↦ ?_, ?_⟩
    · simp [idealTrackingBarrier_apply, h]; linarith [hsq θ hθ.1]
    · simp [idealTrackingBarrier_apply, h_b]; linarith [hsq 1 zero_le_one]
  have hmain := ideal_tracking_safety (P := witP) (φ_b := witFlow) zero_le_one zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) hreg hreg_b hback.lip_f hback.lip_g
    witCtrl_locallyLipschitz (fun x ↦ by simp [witFlow])
    ((Real.continuous_exp.comp continuous_neg).fst'.smul continuous_snd).continuousOn
    (fun θ _ ↦ contDiff_id.const_smul (Real.exp (-θ))) (fun _ ↦ hfd_cont)
    (fun _ _ θ hθ x ↦ (hφ_bij θ hθ x).2) hk_backup (by norm_num)
    (by norm_num) hgrad witPCLM.contDiff witTraj_sol hd_bnd hX0 (fun ha ↦ by norm_num at ha)
  have hne0 {k₀ : ℕ} (z : EuclideanSpace ℝ (Fin k₀)) (i : Fin k₀) (hi : z i ≠ 0) : z ≠ 0 :=
    fun hz ↦ hi (by rw [hz]; simp)
  refine ⟨zero_le_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hU_conv, hU_bdd, ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
    fun heq ↦ by
      have h0 := (heq ▸ mem_univ (WithLp.toLp 2 ![6, 0])) 0; simp at h0; norm_num at h0,
    hback, hreg, hreg_b, hback.lip_f, hback.lip_g, witCtrl_locallyLipschitz,
    fun x i ↦ by fin_cases i <;> simp [witCtrl],
    fun _ ↦ by simp [witFlow],
    ((Real.continuous_exp.comp continuous_neg).fst'.smul continuous_snd).continuousOn,
    fun θ _ ↦ contDiff_id.const_smul (Real.exp (-θ)), hfd_cont, hφ_bij, hk_backup, hgrad,
    witPCLM.contDiff, witTraj_sol, hd_bnd, hX0, fun ha ↦ by norm_num at ha, fun heq ↦ by
      have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0; simp [witP, witTraj] at h0,
    fun t ht ↦ ⟨(hmain t ht).1, (hmain t ht).2,
      hne0 _ 2 (by simp [witTraj]; linarith [Real.exp_pos (-(2 * t))]),
      hne0 _ 0 (by simp [witP, witTraj]), hne0 _ 0 (by rw [hd_eq t ht]; simp)⟩⟩
end
end NonDegenerateWitness
end Papers.arxiv_2303_03247
