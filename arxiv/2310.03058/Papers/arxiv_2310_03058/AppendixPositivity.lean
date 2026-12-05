module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_03058.AppendixODE
public import Papers.arxiv_2310_03058.AppendixFamilyODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Appendix Quasi-Positivity and Triangular Global Existence (`lem:qp`, `lem:class2`)

This module formalizes Section 7 (Appendix) Lemmas `lem:qp` and `lem:class2` of
`arXiv:2310.03058v2` under standard Lean axioms.

## Main declarations

* `appendix_quasi_positivity`: Lemma `lem:qp` (positivity invariance for quasi-positive $C^1$
  systems).
* `appendix_triangular_global_existence`: Lemma `lem:class2` (Case-1 repair restoring standing
  quasi-positivity for single initial vectors $X_0 \in \mathbb{R}_+^m$).
* `appendix_triangular_family_global_existence`: Lemma `lem:class2` (Case-1 repair for
  $L^\infty(\Omega, \mathbb{R}_+^m)$ initial families).
* `appendix_triangular_global_existence_needs_quasipositivity`: concrete counterexample showing
  that literal `lem:class2` without `IsQuasiPositive f` fails via finite-time tangent blow-up
  even under polynomial growth.
* `appendix_triangular_global_existence_nonvacuity`: unconditional joint non-vacuity witness for the
  repaired `lem:class2` statements.

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Section 7 (Appendix):
  Lemma `lem:qp` (`sn-article.tex:990-995`) and Lemma `lem:class2` (`sn-article.tex:997-1000`).
-/

public section

open Filter Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2310_03058

/-! ### Quasi-Positivity Invariance (`lem:qp`) -/

/-- **Lemma `lem:qp`** (`sn-article.tex:990-995`): if $f : \mathbb{R}^m \to \mathbb{R}^m$ is $C^1$
and quasi-positive, then any classical solution $X$ of (`eq:class1`) on $[0, T)$ starting from
$X_0 \ge 0$ satisfies $X(t) \ge 0$ componentwise for all $t \in [0, T)$. -/
theorem appendix_quasi_positivity {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ContDiff ℝ 1 f) (hqp : IsQuasiPositive f)
    {X0 : Fin m → ℝ} (hX0 : ∀ i : Fin m, 0 ≤ X0 i)
    {X : ℝ → Fin m → ℝ} {T : ℝ} (hsol : IsSystemSol f X0 X T) :
    ∀ t ∈ Ico 0 T, ∀ i : Fin m, 0 ≤ X t i := by
  obtain ⟨_, hX_init, hX_cont, hX_deriv⟩ := (isSystemSol_def f X0 X T).mp hsol
  intro t₁ ht₁ i_target
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
  · rw [hX_init]
    exact hX0 i_target
  · have hc_Icc : ContinuousOn X (Icc 0 t₁) := hX_cont.mono (Icc_subset_Ico_right ht₁.2)
    obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hc_Icc).isBounded.exists_norm_le
    let R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right _ _
    have hX_bdd : ∀ t ∈ Icc 0 t₁, ‖X t‖ ≤ R := fun t ht ↦
      (hR₀ (X t) ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    let B : Set (Fin m → ℝ) := closedBall 0 (R + 1)
    have hB_conv : Convex ℝ B := convex_closedBall 0 (R + 1)
    have hB_comp : IsCompact B := isCompact_closedBall 0 (R + 1)
    have hcont_fd : Continuous (fun z : Fin m → ℝ ↦ ‖fderiv ℝ f z‖₊) :=
      (hf.continuous_fderiv one_ne_zero).nnNorm
    obtain ⟨zmax, _, hzmax⟩ := hB_comp.exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩
      hcont_fd.continuousOn
    let K : ℝ≥0 := ‖fderiv ℝ f zmax‖₊
    have hlip : LipschitzOnWith K f B :=
      hB_conv.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ hf.contDiffAt.differentiableAt one_ne_zero)
        (fun z hz ↦ hzmax hz)
    suffices h_eps : ∀ ε : ℝ, 0 < ε →
        gronwallBound ε (K : ℝ) ε t₁ ≤ 1 / 2 → -gronwallBound ε (K : ℝ) ε t₁ ≤ X t₁ i_target by
      by_contra hneg
      push Not at hneg
      let D : ℝ := Real.exp ((K : ℝ) * t₁) * (1 + t₁) + 1
      have hD : 0 < D := by
        have h1 : 0 < Real.exp ((K : ℝ) * t₁) := Real.exp_pos _
        have h2 : 0 ≤ 1 + t₁ := by linarith
        positivity
      let ε : ℝ := min (1 / (2 * D)) ((-X t₁ i_target) / (2 * D))
      have hε : 0 < ε := lt_min (div_pos zero_lt_one (by positivity))
        (div_pos (neg_pos.mpr hneg) (by positivity))
      have hgb_le : gronwallBound ε (K : ℝ) ε t₁ ≤ ε * D := by
        by_cases hK0 : (K : ℝ) = 0
        · rw [hK0, gronwallBound_K0]
          dsimp only
          have hD_ge : 1 + t₁ ≤ D := by
            dsimp only [D]
            rw [hK0, zero_mul, Real.exp_zero, one_mul]
            linarith
          nlinarith
        · rw [gronwallBound_of_K_ne_0 hK0]
          dsimp only
          have hexp_le : (Real.exp ((K : ℝ) * t₁) - 1) / (K : ℝ) ≤
              Real.exp ((K : ℝ) * t₁) * t₁ := by
            have h1 : Real.exp ((K : ℝ) * t₁) - 1 ≤ (K : ℝ) * t₁ * Real.exp ((K : ℝ) * t₁) := by
              have hsub := Real.one_sub_inv_le_log_of_pos (Real.exp_pos ((K : ℝ) * t₁))
              rw [Real.log_exp] at hsub
              have hexp_pos : 0 < Real.exp ((K : ℝ) * t₁) := Real.exp_pos _
              have hmul : (1 - (Real.exp ((K : ℝ) * t₁))⁻¹) * Real.exp ((K : ℝ) * t₁) ≤
                  ((K : ℝ) * t₁) * Real.exp ((K : ℝ) * t₁) :=
                mul_le_mul_of_nonneg_right hsub (le_of_lt hexp_pos)
              have hinv : (Real.exp ((K : ℝ) * t₁))⁻¹ * Real.exp ((K : ℝ) * t₁) = 1 :=
                inv_mul_cancel₀ (ne_of_gt hexp_pos)
              linarith
            have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
            rw [div_le_iff₀ hKpos]
            linarith
          have hD_ge : Real.exp ((K : ℝ) * t₁) * (1 + t₁) ≤ D := by
            dsimp only [D]
            linarith
          calc ε * Real.exp ((K : ℝ) * t₁) + ε / (K : ℝ) * (Real.exp ((K : ℝ) * t₁) - 1)
              = ε * Real.exp ((K : ℝ) * t₁) + ε * ((Real.exp ((K : ℝ) * t₁) - 1) / (K : ℝ)) := by
                ring
            _ ≤ ε * Real.exp ((K : ℝ) * t₁) + ε * (Real.exp ((K : ℝ) * t₁) * t₁) := by
                gcongr
            _ = ε * (Real.exp ((K : ℝ) * t₁) * (1 + t₁)) := by ring
            _ ≤ ε * D := by gcongr
      have hgb_half : gronwallBound ε (K : ℝ) ε t₁ ≤ 1 / 2 := by
        calc gronwallBound ε (K : ℝ) ε t₁ ≤ ε * D := hgb_le
          _ ≤ (1 / (2 * D)) * D := by
              gcongr
              exact min_le_left _ _
          _ = 1 / 2 := by field_simp [ne_of_gt hD]
      have hgb_target : gronwallBound ε (K : ℝ) ε t₁ < -X t₁ i_target := by
        calc gronwallBound ε (K : ℝ) ε t₁ ≤ ε * D := hgb_le
          _ ≤ ((-X t₁ i_target) / (2 * D)) * D := by
              gcongr
              exact min_le_right _ _
          _ = (-X t₁ i_target) / 2 := by field_simp [ne_of_gt hD]
          _ < -X t₁ i_target := by linarith
      linarith [h_eps ε hε hgb_half]
    intro ε hε hgb_half
    let f_eps : (Fin m → ℝ) → (Fin m → ℝ) := fun z i ↦ f z i + ε
    let X0_eps : Fin m → ℝ := fun i ↦ X0 i + ε
    have hf_eps : ContDiff ℝ 1 f_eps :=
      hf.add contDiff_const
    have hX0_eps_dist : dist X0_eps X0 ≤ ε := by
      rw [dist_pi_le_iff (le_of_lt hε)]
      intro i
      simp [X0_eps, abs_of_pos hε]
    have hgronwall_on : ∀ s ∈ Icc 0 t₁, ∀ Y : ℝ → Fin m → ℝ, ∀ TY : ℝ,
        IsSystemSol f_eps X0_eps Y TY → s < TY →
        (∀ t ∈ Ico 0 s, Y t ∈ B) →
        ∀ t ∈ Icc 0 s, dist (Y t) (X t) ≤ gronwallBound ε (K : ℝ) ε t := by
      intro s hs Y TY hY hsTY hYB
      obtain ⟨_, hY0, hYc, hYd⟩ := (isSystemSol_def f_eps X0_eps Y TY).mp hY
      simpa only [add_zero, sub_zero] using dist_le_of_approx_trajectories_ODE_of_mem
        (v := fun _ ↦ f) (s := fun _ ↦ B) (K := K) (f := Y) (g := X)
        (f' := fun t ↦ f_eps (Y t)) (g' := fun t ↦ f (X t)) (a := 0) (b := s)
        (εf := ε) (εg := 0) (δ := ε)
        (fun _ _ ↦ hlip)
        (hYc.mono (Icc_subset_Ico_right hsTY))
        (fun t ht ↦ (hYd t ⟨ht.1, lt_trans ht.2 hsTY⟩).mono (Ici_subset_Ici.mpr ht.1))
        (fun t _ ↦ by
          rw [dist_pi_le_iff (le_of_lt hε)]
          intro i
          simp [f_eps, abs_of_pos hε])
        hYB
        (hc_Icc.mono (Icc_subset_Icc_right hs.2))
        (fun t ht ↦ (hX_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans hs.2 (le_of_lt ht₁.2))⟩).mono
          (Ici_subset_Ici.mpr ht.1))
        (fun _ _ ↦ by simp)
        (fun t ht ↦ by
          rw [mem_closedBall, dist_zero_right]
          linarith [hX_bdd t ⟨ht.1, le_trans (le_of_lt ht.2) hs.2⟩])
        (by rw [hY0, hX_init]; exact hX0_eps_dist)
    have h_stay_B : ∀ Y : ℝ → Fin m → ℝ, ∀ TY : ℝ,
        IsSystemSol f_eps X0_eps Y TY → ∀ t ∈ Ico 0 (min t₁ TY), Y t ∈ B := by
      intro Y TY hY
      obtain ⟨_, _, hYc, _⟩ := (isSystemSol_def f_eps X0_eps Y TY).mp hY
      by_contra! hex_out
      obtain ⟨t_out, ht_out_mem, ht_out_not⟩ := hex_out
      rw [mem_closedBall, dist_zero_right, not_le] at ht_out_not
      have ht_out_le_t₁ : t_out ≤ t₁ := le_of_lt (lt_of_lt_of_le ht_out_mem.2 (min_le_left _ _))
      have ht_out_lt_TY : t_out < TY := lt_of_lt_of_le ht_out_mem.2 (min_le_right _ _)
      let S_out : Set ℝ := {s ∈ Icc 0 t_out | R + 1 ≤ ‖Y s‖}
      have hS_closed : IsClosed S_out :=
        ((hYc.mono (Icc_subset_Ico_right ht_out_lt_TY)).norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hS_ne : S_out.Nonempty :=
        ⟨t_out, ⟨⟨ht_out_mem.1, le_rfl⟩, le_of_lt ht_out_not⟩⟩
      have hS_bdd : BddBelow S_out := ⟨0, by rintro s ⟨⟨hs0, _⟩, _⟩; exact hs0⟩
      let τ : ℝ := sInf S_out
      have hτ_mem : τ ∈ S_out := hS_closed.csInf_mem hS_ne hS_bdd
      have hτ_le_t₁ : τ ≤ t₁ := le_trans hτ_mem.1.2 ht_out_le_t₁
      have hτ_lt_TY : τ < TY := lt_of_le_of_lt hτ_mem.1.2 ht_out_lt_TY
      have h_before : ∀ s ∈ Ico 0 τ, Y s ∈ B := by
        intro s hs
        by_contra hnot
        rw [mem_closedBall, dist_zero_right, not_le] at hnot
        have hs_out : s ∈ S_out :=
          ⟨⟨hs.1, le_trans (le_of_lt hs.2) hτ_mem.1.2⟩, le_of_lt hnot⟩
        exact not_lt_of_ge (csInf_le hS_bdd hs_out) hs.2
      have hdist_τ := hgronwall_on τ ⟨hτ_mem.1.1, hτ_le_t₁⟩ Y TY hY hτ_lt_TY h_before
        τ (right_mem_Icc.mpr hτ_mem.1.1)
      have hgb_mono : gronwallBound ε (K : ℝ) ε τ ≤ gronwallBound ε (K : ℝ) ε t₁ :=
        gronwallBound_mono (le_of_lt hε) (le_of_lt hε) K.2 hτ_le_t₁
      have hYτ_norm : ‖Y τ‖ ≤ R + 1 / 2 := by
        calc ‖Y τ‖ ≤ ‖Y τ - X τ‖ + ‖X τ‖ := norm_le_norm_sub_add _ _
          _ = dist (Y τ) (X τ) + ‖X τ‖ := by rw [dist_eq_norm]
          _ ≤ gronwallBound ε (K : ℝ) ε τ + R :=
              add_le_add hdist_τ (hX_bdd τ ⟨hτ_mem.1.1, hτ_le_t₁⟩)
          _ ≤ 1 / 2 + R := add_le_add (hgb_mono.trans hgb_half) le_rfl
          _ = R + 1 / 2 := add_comm _ _
      linarith [hτ_mem.2]
    have hex_on_Icc : ∃ Y : ℝ → Fin m → ℝ, ∃ TY : ℝ, IsSystemSol f_eps X0_eps Y TY ∧ t₁ < TY ∧
        ∀ t ∈ Icc 0 t₁, dist (Y t) (X t) ≤ gronwallBound ε (K : ℝ) ε t₁ := by
      rcases (appendix_local_existence_and_blowup_alternative hf_eps X0_eps).2.2.1 with
        ⟨Y, hY⟩ | ⟨Tstar, hTstar, Y, hmax, hunb⟩
      · have hY_sol : IsSystemSol f_eps X0_eps Y (t₁ + 1) :=
          (isSystemSol_iff_isODESolOn f_eps X0_eps Y (t₁ + 1)).mpr
            (hY.toIsODESolOn (by linarith))
        have hmin : min t₁ (t₁ + 1) = t₁ := min_eq_left (by linarith)
        have hYB : ∀ t ∈ Ico 0 t₁, Y t ∈ B := by
          rw [← hmin]
          exact h_stay_B Y (t₁ + 1) hY_sol
        refine ⟨Y, t₁ + 1, hY_sol, by linarith, fun t ht ↦ ?_⟩
        exact (hgronwall_on t₁ (right_mem_Icc.mpr (le_of_lt ht₁_pos)) Y (t₁ + 1) hY_sol
          (by linarith) hYB t ht).trans
          (gronwallBound_mono (le_of_lt hε) (le_of_lt hε) K.2 ht.2)
      · obtain ⟨hY_sol, _⟩ := (isMaximalSystemSol_def f_eps X0_eps Y Tstar).mp hmax
        have ht₁_lt_Tstar : t₁ < Tstar := by
          by_contra hle
          push Not at hle
          have hmin : min t₁ Tstar = Tstar := min_eq_right hle
          have hYB := h_stay_B Y Tstar hY_sol
          rw [hmin] at hYB
          refine hunb ⟨R + 1, ?_⟩
          rintro _ ⟨⟨t, ht⟩, rfl⟩
          have hmem := hYB t ht
          rw [mem_closedBall, dist_zero_right] at hmem
          exact hmem
        have hmin : min t₁ Tstar = t₁ := min_eq_left (le_of_lt ht₁_lt_Tstar)
        have hYB : ∀ t ∈ Ico 0 t₁, Y t ∈ B := by
          rw [← hmin]
          exact h_stay_B Y Tstar hY_sol
        refine ⟨Y, Tstar, hY_sol, ht₁_lt_Tstar, fun t ht ↦ ?_⟩
        exact (hgronwall_on t₁ (right_mem_Icc.mpr (le_of_lt ht₁_pos)) Y Tstar hY_sol
          ht₁_lt_Tstar hYB t ht).trans
          (gronwallBound_mono (le_of_lt hε) (le_of_lt hε) K.2 ht.2)
    obtain ⟨Y, TY, hY, ht₁_lt_TY, hdist_Y⟩ := hex_on_Icc
    obtain ⟨_, hY0, hYc, hYd⟩ := (isSystemSol_def f_eps X0_eps Y TY).mp hY
    have hY_pos : ∀ t ∈ Icc 0 t₁, ∀ i : Fin m, 0 < Y t i := by
      by_contra! hex_nonpos
      obtain ⟨t_bad, ht_bad_mem, i_bad, hi_bad⟩ := hex_nonpos
      let E_bad : Set ℝ := {t ∈ Icc 0 t₁ | ∃ i : Fin m, Y t i ≤ 0}
      have hE_eq : E_bad = ⋃ i : Fin m, {t ∈ Icc 0 t₁ | Y t i ≤ 0} := by
        ext t
        simp [E_bad]
      have hE_closed : IsClosed E_bad := by
        rw [hE_eq]
        refine isClosed_iUnion_of_finite fun i ↦ ?_
        have hci : ContinuousOn (fun t ↦ Y t i) (Icc 0 t₁) :=
          (continuous_apply i).comp_continuousOn (hYc.mono (Icc_subset_Ico_right ht₁_lt_TY))
        exact hci.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hE_ne : E_bad.Nonempty := ⟨t_bad, ⟨ht_bad_mem, i_bad, hi_bad⟩⟩
      have hE_bdd : BddBelow E_bad := ⟨0, by rintro s ⟨⟨hs0, _⟩, _⟩; exact hs0⟩
      let τ : ℝ := sInf E_bad
      have hτ_mem : τ ∈ E_bad := hE_closed.csInf_mem hE_ne hE_bdd
      obtain ⟨i₀, hi₀_le⟩ := hτ_mem.2
      have hτ_ne0 : τ ≠ 0 := by
        intro h0
        have hi₀_0 : Y 0 i₀ ≤ 0 := h0 ▸ hi₀_le
        rw [hY0] at hi₀_0
        have : 0 < X0_eps i₀ := add_pos_of_nonneg_of_pos (hX0 i₀) hε
        linarith
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 (Ne.symm hτ_ne0)
      have h_before_pos : ∀ t ∈ Ico 0 τ, ∀ j : Fin m, 0 < Y t j := by
        intro t ht j
        by_contra hnot
        push Not at hnot
        have ht_bad : t ∈ E_bad :=
          ⟨⟨ht.1, le_trans (le_of_lt ht.2) hτ_mem.1.2⟩, j, hnot⟩
        exact not_lt_of_ge (csInf_le hE_bdd ht_bad) ht.2
      have h_at_τ_nonneg : ∀ j : Fin m, 0 ≤ Y τ j := by
        intro j
        have hcj : ContinuousWithinAt (fun t ↦ Y t j) (Ico 0 τ) τ :=
          (((continuous_apply j).comp_continuousOn
            (hYc.mono (Icc_subset_Ico_right ht₁_lt_TY))).continuousWithinAt hτ_mem.1).mono
            (fun u hu ↦ ⟨hu.1, le_trans (le_of_lt hu.2) hτ_mem.1.2⟩)
        have : (nhdsWithin τ (Ico 0 τ)).NeBot := right_nhdsWithin_Ico_neBot hτ_pos
        refine ge_of_tendsto hcj ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact le_of_lt (h_before_pos u hu j)
      have hi₀_eq : Y τ i₀ = 0 := le_antisymm hi₀_le (h_at_τ_nonneg i₀)
      have hf_qp : 0 ≤ f (Y τ) i₀ :=
        (isQuasiPositive_def f).mp hqp i₀ (Y τ) h_at_τ_nonneg hi₀_eq
      have hfeps_pos : 0 < f_eps (Y τ) i₀ := add_pos_of_nonneg_of_pos hf_qp hε
      have hder_τ : HasDerivAt (fun t ↦ Y t i₀) (f_eps (Y τ) i₀) τ := by
        have hvec := (hYd τ ⟨le_of_lt hτ_pos, lt_of_le_of_lt hτ_mem.1.2 ht₁_lt_TY⟩).hasDerivAt
          (Ici_mem_nhds hτ_pos)
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
          i₀).hasFDerivAt.comp_hasDerivAt τ hvec
      have hlim_slope := hder_τ.tendsto_slope_zero
      have hev_pos : ∀ᶠ t in nhdsWithin 0 ({0}ᶜ), 0 < t⁻¹ • (Y (τ + t) i₀ - Y τ i₀) :=
        (tendsto_order.mp hlim_slope).1 0 hfeps_pos
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
      obtain ⟨δ', hδ', hslope⟩ := hev_pos
      let h : ℝ := -(min (τ / 2) (δ' / 2))
      have hh_neg : h < 0 := by
        dsimp only [h]
        linarith [lt_min (half_pos hτ_pos) (half_pos hδ')]
      have hh_ne : h ≠ 0 := ne_of_lt hh_neg
      have hh_dist : dist h 0 < δ' := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg]
        dsimp only [h]
        linarith [min_le_right (τ / 2) (δ' / 2), half_lt_self hδ']
      have hpos_slope := hslope hh_dist hh_ne
      rw [smul_eq_mul, hi₀_eq, sub_zero] at hpos_slope
      have hneg_val : Y (τ + h) i₀ < 0 := by
        by_contra hnonneg
        push Not at hnonneg
        have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
        have : h⁻¹ * Y (τ + h) i₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hinv_neg) hnonneg
        linarith
      have hτh_mem : τ + h ∈ Ico 0 τ := by
        refine ⟨?_, by linarith⟩
        dsimp only [h]
        linarith [min_le_left (τ / 2) (δ' / 2)]
      linarith [h_before_pos (τ + h) hτh_mem i₀]
    have hdiff_bound : |Y t₁ i_target - X t₁ i_target| ≤ gronwallBound ε (K : ℝ) ε t₁ := by
      calc |Y t₁ i_target - X t₁ i_target| ≤ dist (Y t₁) (X t₁) :=
            dist_le_pi_dist (Y t₁) (X t₁) i_target
        _ ≤ gronwallBound ε (K : ℝ) ε t₁ := hdist_Y t₁ (right_mem_Icc.mpr (le_of_lt ht₁_pos))
    have hYt₁_pos : 0 < Y t₁ i_target := hY_pos t₁ (right_mem_Icc.mpr (le_of_lt ht₁_pos)) i_target
    have hsub_le : Y t₁ i_target - X t₁ i_target ≤ gronwallBound ε (K : ℝ) ε t₁ :=
      (le_abs_self _).trans hdiff_bound
    linarith

/-! ### Lower-Triangular Sublinear Growth and Global Existence (`lem:class2`) -/

/-- **Lemma `lem:class2`** (`sn-article.tex:997-1000`): if $f : \mathbb{R}^m \to \mathbb{R}^m$ is
$C^1$ and quasi-positive, and there exist $\mathbf{b} \in \mathbb{R}^m$ and a lower-triangular
invertible matrix $P \in \mathbb{R}^{m \times m}$ with non-negative entries such that
$P f(r) \le (1 + \sum_{j=1}^m r_j)\mathbf{b}$ for all $r \in [0, \infty)^m$, then for every
$X_0 \in [0, \infty)^m$ the ODE system (`eq:class1`) admits a global forward solution on
$[0, \infty)$ (and hence a classical solution on $[0, T)$ for every $T > 0$). -/
theorem appendix_triangular_global_existence {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ContDiff ℝ 1 f) (hqp : IsQuasiPositive f)
    (b : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP_tri : ∀ i j : Fin m, i < j → P i j = 0)
    (hP_det : IsUnit P.det)
    (hP_nonneg : ∀ i j : Fin m, 0 ≤ P i j)
    (hgrowth : ∀ r : Fin m → ℝ, (∀ i : Fin m, 0 ≤ r i) →
      ∀ i : Fin m, (P.mulVec (f r)) i ≤ (1 + ∑ j : Fin m, r j) * b i)
    {X0 : Fin m → ℝ} (hX0 : ∀ i : Fin m, 0 ≤ X0 i) :
    (∃ X : ℝ → Fin m → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 X0 X) ∧
      ∀ T > 0, ∃ X : ℝ → Fin m → ℝ, IsSystemSol f X0 X T := by
  have hP_det_eq : P.det = ∏ i : Fin m, P i i :=
    Matrix.det_of_isLowerTriangular P (fun i j hij ↦ hP_tri i j hij)
  have hP_prod_ne : (∏ i : Fin m, P i i) ≠ 0 := by
    rw [← hP_det_eq]
    exact hP_det.ne_zero
  have hP_diag_pos : ∀ i : Fin m, 0 < P i i := by
    intro i
    have hne : P i i ≠ 0 := Finset.prod_ne_zero_iff.mp hP_prod_ne i (Finset.mem_univ i)
    exact lt_of_le_of_ne (hP_nonneg i i) (Ne.symm hne)
  let C : ℝ := ∑ i : Fin m, (P i i)⁻¹
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (le_of_lt (hP_diag_pos i))
  have hcoord_bound : ∀ r : Fin m → ℝ, (∀ j : Fin m, 0 ≤ r j) →
      ∀ i : Fin m, 0 ≤ (P.mulVec r) i ∧ r i ≤ (P.mulVec r) i / P i i := by
    intro r hr i
    simp only [Matrix.mulVec, dotProduct]
    have hmul_nonneg : 0 ≤ ∑ j : Fin m, P i j * r j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_nonneg i j) (hr j)
    have hdiag_le : P i i * r i ≤ ∑ j : Fin m, P i j * r j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP_nonneg i j) (hr j)) (Finset.mem_univ i)
    refine ⟨hmul_nonneg, ?_⟩
    rw [le_div_iff₀ (hP_diag_pos i)]
    linarith
  have hsum_bound : ∀ r : Fin m → ℝ, (∀ j : Fin m, 0 ≤ r j) →
      ∑ i : Fin m, r i ≤ C * ∑ k : Fin m, (P.mulVec r) k := by
    intro r hr
    calc ∑ i : Fin m, r i ≤ ∑ i : Fin m, (P.mulVec r) i / P i i :=
          Finset.sum_le_sum fun i _ ↦ (hcoord_bound r hr i).2
      _ = ∑ i : Fin m, (P.mulVec r) i * (P i i)⁻¹ := by
          simp_rw [div_eq_mul_inv]
      _ ≤ ∑ i : Fin m, (∑ k : Fin m, (P.mulVec r) k) * (P i i)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt (hP_diag_pos i)))
          exact Finset.single_le_sum (fun k _ ↦ (hcoord_bound r hr k).1) (Finset.mem_univ i)
      _ = C * ∑ k : Fin m, (P.mulVec r) k := by
          dsimp only [C]
          rw [← Finset.mul_sum, mul_comm]
  have hglob : ∃ X : ℝ → Fin m → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 X0 X := by
    rcases (appendix_local_existence_and_blowup_alternative hf X0).2.2.1 with
      hglob | ⟨Tstar, hTstar, X, hmax, hunb⟩
    · exact hglob
    · exfalso
      obtain ⟨hsys, _⟩ := (isMaximalSystemSol_def f X0 X Tstar).mp hmax
      obtain ⟨_, _, hXc, hXd⟩ := (isSystemSol_def f X0 X Tstar).mp hsys
      have hX_nonneg : ∀ t ∈ Ico 0 Tstar, ∀ i : Fin m, 0 ≤ X t i :=
        appendix_quasi_positivity hf hqp hX0 hsys
      let w : ℝ → ℝ := fun t ↦ ∑ i : Fin m, (P.mulVec (X t)) i
      have hw_nonneg : ∀ t ∈ Ico 0 Tstar, 0 ≤ w t := fun t ht ↦
        Finset.sum_nonneg fun i _ ↦ (hcoord_bound (X t) (hX_nonneg t ht) i).1
      have hw_cont : ContinuousOn w (Ico 0 Tstar) := by
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
        change ContinuousOn (fun t ↦ ∑ j : Fin m, P i j * X t j) (Ico 0 Tstar)
        refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
        exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn hXc)
      have hw_deriv : ∀ t ∈ Ico 0 Tstar,
          HasDerivWithinAt w (∑ i : Fin m, (P.mulVec (f (X t))) i) (Ici 0) t := by
        intro t ht
        refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
        simpa only [Matrix.mulVec, dotProduct, Function.comp_apply,
          ContinuousLinearMap.proj_apply] using
          HasDerivWithinAt.fun_sum fun j _ ↦
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
              j).hasFDerivAt.comp_hasDerivWithinAt t (hXd t ht)).const_mul (P i j)
      let B_sum : ℝ := ∑ i : Fin m, |b i|
      have hB_nonneg : 0 ≤ B_sum := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      let K₀ : ℝ := C * B_sum
      have hK₀_nonneg : 0 ≤ K₀ := mul_nonneg hC_nonneg hB_nonneg
      let K₁ : ℝ := K₀ + 1
      have hK₁_pos : 0 < K₁ := by positivity
      have hw_ineq : ∀ t ∈ Ico 0 Tstar,
          ∑ i : Fin m, (P.mulVec (f (X t))) i ≤ K₀ * w t + B_sum := by
        intro t ht
        have hsum_pos : 0 ≤ 1 + ∑ j : Fin m, X t j := by
          have := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hX_nonneg t ht j
          linarith
        calc ∑ i : Fin m, (P.mulVec (f (X t))) i
            ≤ ∑ i : Fin m, (1 + ∑ j : Fin m, X t j) * b i :=
              Finset.sum_le_sum fun i _ ↦ hgrowth (X t) (hX_nonneg t ht) i
          _ ≤ ∑ i : Fin m, (1 + ∑ j : Fin m, X t j) * |b i| :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) hsum_pos
          _ = (1 + ∑ j : Fin m, X t j) * B_sum := by rw [← Finset.mul_sum]
          _ ≤ (1 + C * w t) * B_sum := by
              gcongr
              exact hsum_bound (X t) (hX_nonneg t ht)
          _ = K₀ * w t + B_sum := by
              dsimp only [K₀]
              ring
      let u : ℝ → ℝ := fun t ↦ (w t + B_sum / K₁) * Real.exp (-K₁ * t)
      have hu_cont : ContinuousOn u (Ico 0 Tstar) :=
        (hw_cont.add continuousOn_const).mul
          ((continuous_const.mul continuous_id).rexp.continuousOn)
      have hu_deriv : ∀ t ∈ Ico 0 Tstar,
          HasDerivWithinAt u
            (((∑ i : Fin m, (P.mulVec (f (X t))) i) - K₁ * (w t + B_sum / K₁)) *
              Real.exp (-K₁ * t)) (Ici 0) t := by
        intro t ht
        have hlin : HasDerivWithinAt (fun s ↦ w s + B_sum / K₁)
            (∑ i : Fin m, (P.mulVec (f (X t))) i) (Ici 0) t :=
          (hw_deriv t ht).add_const _
        have hexp : HasDerivAt (fun s ↦ Real.exp (-K₁ * s)) (-K₁ * Real.exp (-K₁ * t)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ -K₁ * s) (-K₁) t :=
            ((hasDerivAt_const t (-K₁)).mul (hasDerivAt_id' t)).congr_deriv (by ring)
          exact h1.exp.congr_deriv (mul_comm _ _)
        have hprod := hlin.mul hexp.hasDerivWithinAt
        convert hprod using 1
        ring
      have hu_deriv_nonpos : ∀ t ∈ Ico 0 Tstar,
          ((∑ i : Fin m, (P.mulVec (f (X t))) i) - K₁ * (w t + B_sum / K₁)) *
            Real.exp (-K₁ * t) ≤ 0 := by
        intro t ht
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (Real.exp_pos _))
        have hcancel : K₁ * (w t + B_sum / K₁) = K₀ * w t + w t + B_sum := by
          dsimp only [K₁]
          field_simp [ne_of_gt hK₁_pos]
        linarith [hw_ineq t ht, hw_nonneg t ht]
      let Wmax : ℝ := (w 0 + B_sum / K₁) * Real.exp (K₁ * Tstar)
      have hWmax_nonneg : 0 ≤ Wmax := by
        have hw0 : 0 ≤ w 0 := hw_nonneg 0 ⟨le_rfl, hTstar⟩
        positivity
      have hw_bdd : ∀ t₁ ∈ Ico 0 Tstar, w t₁ ≤ Wmax := by
        intro t₁ ht₁
        have hant : AntitoneOn u (Icc 0 t₁) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
            (hu_cont.mono (Icc_subset_Ico_right ht₁.2))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (hu_deriv t ⟨le_of_lt ht.1, lt_trans ht.2 ht₁.2⟩).mono
                (by rw [interior_Icc]; exact fun s hs ↦ le_of_lt hs.1))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact hu_deriv_nonpos t ⟨le_of_lt ht.1, lt_trans ht.2 ht₁.2⟩)
        have hu_le : u t₁ ≤ u 0 := hant (left_mem_Icc.mpr ht₁.1) (right_mem_Icc.mpr ht₁.1) ht₁.1
        simp only [u, mul_zero, Real.exp_zero, mul_one] at hu_le
        have hexp_pos : 0 < Real.exp (K₁ * t₁) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right hu_le (le_of_lt hexp_pos)
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
        have hw_le1 : w t₁ ≤ (w 0 + B_sum / K₁) * Real.exp (K₁ * t₁) := by
          have : 0 ≤ B_sum / K₁ := by positivity
          linarith
        have hw0_pos : 0 ≤ w 0 + B_sum / K₁ := by
          have hw0 : 0 ≤ w 0 := hw_nonneg 0 ⟨le_rfl, hTstar⟩
          positivity
        calc w t₁ ≤ (w 0 + B_sum / K₁) * Real.exp (K₁ * t₁) := hw_le1
          _ ≤ Wmax := by
              dsimp only [Wmax]
              refine mul_le_mul_of_nonneg_left ?_ hw0_pos
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (le_of_lt ht₁.2) (le_of_lt hK₁_pos))
      refine hunb ⟨Wmax * C, ?_⟩
      rintro _ ⟨⟨t, ht⟩, rfl⟩
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hWmax_nonneg hC_nonneg)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_nonneg t ht i)]
      calc X t i ≤ (P.mulVec (X t)) i / P i i := (hcoord_bound (X t) (hX_nonneg t ht) i).2
        _ = (P.mulVec (X t)) i * (P i i)⁻¹ := div_eq_mul_inv _ _
        _ ≤ w t * (P i i)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt (hP_diag_pos i)))
            exact Finset.single_le_sum (fun k _ ↦ (hcoord_bound (X t) (hX_nonneg t ht) k).1)
              (Finset.mem_univ i)
        _ ≤ Wmax * C := by
            refine mul_le_mul (hw_bdd t ht) ?_ (inv_nonneg.mpr (le_of_lt (hP_diag_pos i)))
              hWmax_nonneg
            exact Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (le_of_lt (hP_diag_pos k)))
              (Finset.mem_univ i)
  refine ⟨hglob, fun T hT ↦ ?_⟩
  obtain ⟨X, hX⟩ := hglob
  exact ⟨X, (isSystemSol_iff_isODESolOn f X0 X T).mpr (hX.toIsODESolOn hT)⟩

/-- **Lemma `lem:class2` ($L^\infty(\Omega, \mathbb{R}_+^m)$ family form)**
(`sn-article.tex:997-1000`): under the Case-1 repair restoring standing quasi-positivity
`IsQuasiPositive f`, for every bounded non-negative initial family
$X_0 \in L^\infty(\Omega, \mathbb{R}_+^m)$, the ODE system (`eq:class1`) admits a global
$L^\infty(\Omega)$ classical solution family on $[0, T) \times \Omega$ for every $T > 0$
(and a global forward solution on $[0, \infty)$ for each $\omega \in \Omega$). -/
theorem appendix_triangular_family_global_existence {m : ℕ} {Ω : Type*} [Nonempty Ω]
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ContDiff ℝ 1 f) (hqp : IsQuasiPositive f)
    (b : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP_tri : ∀ i j : Fin m, i < j → P i j = 0)
    (hP_det : IsUnit P.det)
    (hP_nonneg : ∀ i j : Fin m, 0 ≤ P i j)
    (hgrowth : ∀ r : Fin m → ℝ, (∀ i : Fin m, 0 ≤ r i) →
      ∀ i : Fin m, (P.mulVec (f r)) i ≤ (1 + ∑ j : Fin m, r j) * b i)
    {X0 : Ω → Fin m → ℝ}
    (hX0_bdd : BddAbove (Set.range fun ω : Ω ↦ ‖X0 ω‖))
    (hX0_nonneg : ∀ ω : Ω, ∀ i : Fin m, 0 ≤ X0 ω i) :
    (∀ T > 0, ∃ X : ℝ → Ω → Fin m → ℝ, IsFamilySystemSol f X0 X T) ∧
      ∀ ω : Ω, ∃ Xω : ℝ → Fin m → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 (X0 ω) Xω := by
  classical
  have hpt : ∀ ω : Ω, ∃ Xω : ℝ → Fin m → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 (X0 ω) Xω := fun ω ↦
    (appendix_triangular_global_existence hf hqp b P hP_tri hP_det hP_nonneg
      hgrowth (hX0_nonneg ω)).1
  refine ⟨fun T hT ↦ ?_, hpt⟩
  rcases (appendix_classical_existence_blowup_limit hf hX0_bdd).2.2.1 with hglob | ⟨Tmax, _, X,
    hmax⟩
  · exact hglob T hT
  · exfalso
    have hunb := (appendix_classical_existence_blowup_limit hf hX0_bdd).2.2.2 Tmax X hmax
    have hP_det_eq : P.det = ∏ i : Fin m, P i i :=
      Matrix.det_of_isLowerTriangular P (fun i j hij ↦ hP_tri i j hij)
    have hP_prod_ne : (∏ i : Fin m, P i i) ≠ 0 := by
      rw [← hP_det_eq]
      exact hP_det.ne_zero
    have hP_diag_pos : ∀ i : Fin m, 0 < P i i := by
      intro i
      have hne : P i i ≠ 0 := Finset.prod_ne_zero_iff.mp hP_prod_ne i (Finset.mem_univ i)
      exact lt_of_le_of_ne (hP_nonneg i i) (Ne.symm hne)
    let C : ℝ := ∑ i : Fin m, (P i i)⁻¹
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (le_of_lt (hP_diag_pos i))
    have hcoord_bound : ∀ r : Fin m → ℝ, (∀ j : Fin m, 0 ≤ r j) →
        ∀ i : Fin m, 0 ≤ (P.mulVec r) i ∧ r i ≤ (P.mulVec r) i / P i i := by
      intro r hr i
      simp only [Matrix.mulVec, dotProduct]
      have hmul_nonneg : 0 ≤ ∑ j : Fin m, P i j * r j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_nonneg i j) (hr j)
      have hdiag_le : P i i * r i ≤ ∑ j : Fin m, P i j * r j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP_nonneg i j) (hr j)) (Finset.mem_univ i)
      refine ⟨hmul_nonneg, ?_⟩
      rw [le_div_iff₀ (hP_diag_pos i)]
      linarith
    have hsum_bound : ∀ r : Fin m → ℝ, (∀ j : Fin m, 0 ≤ r j) →
        ∑ i : Fin m, r i ≤ C * ∑ k : Fin m, (P.mulVec r) k := by
      intro r hr
      calc ∑ i : Fin m, r i ≤ ∑ i : Fin m, (P.mulVec r) i / P i i :=
            Finset.sum_le_sum fun i _ ↦ (hcoord_bound r hr i).2
        _ = ∑ i : Fin m, (P.mulVec r) i * (P i i)⁻¹ := by simp_rw [div_eq_mul_inv]
        _ ≤ ∑ i : Fin m, (∑ k : Fin m, (P.mulVec r) k) * (P i i)⁻¹ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt (hP_diag_pos i)))
            exact Finset.single_le_sum (fun k _ ↦ (hcoord_bound r hr k).1) (Finset.mem_univ i)
        _ = C * ∑ k : Fin m, (P.mulVec r) k := by
            dsimp only [C]
            rw [← Finset.mul_sum, mul_comm]
    obtain ⟨hX_fam, _⟩ := (isMaximalFamilySystemSol_def f X0 X Tmax).mp hmax
    obtain ⟨hTmax, hX_sol, _⟩ := (isFamilySystemSol_def f X0 X Tmax).mp hX_fam
    let B_sum : ℝ := ∑ i : Fin m, |b i|
    have hB_nonneg : 0 ≤ B_sum := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    let K₀ : ℝ := C * B_sum
    let K₁ : ℝ := K₀ + 1
    have hK₁_pos : 0 < K₁ := by positivity
    obtain ⟨M₀, hM₀⟩ := hX0_bdd
    let M : ℝ := max M₀ 0
    have hM : 0 ≤ M := le_max_right _ _
    let P_sum : ℝ := ∑ i : Fin m, ∑ j : Fin m, P i j
    have hP_sum_nonneg : 0 ≤ P_sum :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP_nonneg i j
    let W₀_ub : ℝ := P_sum * M
    have hW₀_nonneg : 0 ≤ W₀_ub := mul_nonneg hP_sum_nonneg hM
    let Wmax : ℝ := (W₀_ub + B_sum / K₁) * Real.exp (K₁ * Tmax)
    have hWmax_nonneg : 0 ≤ Wmax := by positivity
    let Xmax : ℝ := Wmax * C
    have hXmax_nonneg : 0 ≤ Xmax := mul_nonneg hWmax_nonneg hC_nonneg
    have hpt_bound : ∀ t ∈ Ico 0 Tmax, ∀ ω : Ω, ∀ i : Fin m,
        0 ≤ X t ω i ∧ X t ω i ≤ Xmax := by
      intro t ht ω i
      have hsysω := hX_sol ω
      have hX_nonneg := appendix_quasi_positivity hf hqp (hX0_nonneg ω) hsysω
      obtain ⟨_, _, hXc, hXd⟩ := (isSystemSol_def f (X0 ω) (fun s ↦ X s ω) Tmax).mp hsysω
      let w : ℝ → ℝ := fun s ↦ ∑ k : Fin m, (P.mulVec (X s ω)) k
      have hw_nonneg : ∀ s ∈ Ico 0 Tmax, 0 ≤ w s := fun s hs ↦
        Finset.sum_nonneg fun k _ ↦ (hcoord_bound (X s ω) (hX_nonneg s hs) k).1
      have hw_cont : ContinuousOn w (Ico 0 Tmax) := by
        refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
        change ContinuousOn (fun s ↦ ∑ j : Fin m, P k j * X s ω j) (Ico 0 Tmax)
        refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
        exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn hXc)
      have hw_deriv : ∀ s ∈ Ico 0 Tmax,
          HasDerivWithinAt w (∑ k : Fin m, (P.mulVec (f (X s ω))) k) (Ici 0) s := by
        intro s hs
        refine HasDerivWithinAt.fun_sum fun k _ ↦ ?_
        simpa only [Matrix.mulVec, dotProduct, Function.comp_apply,
          ContinuousLinearMap.proj_apply] using
          HasDerivWithinAt.fun_sum fun j _ ↦
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
              j).hasFDerivAt.comp_hasDerivWithinAt s (hXd s hs)).const_mul (P k j)
      have hw_ineq : ∀ s ∈ Ico 0 Tmax,
          ∑ k : Fin m, (P.mulVec (f (X s ω))) k ≤ K₀ * w s + B_sum := by
        intro s hs
        have hsum_pos : 0 ≤ 1 + ∑ j : Fin m, X s ω j := by
          have := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hX_nonneg s hs j
          linarith
        calc ∑ k : Fin m, (P.mulVec (f (X s ω))) k
            ≤ ∑ k : Fin m, (1 + ∑ j : Fin m, X s ω j) * b k :=
              Finset.sum_le_sum fun k _ ↦ hgrowth (X s ω) (hX_nonneg s hs) k
          _ ≤ ∑ k : Fin m, (1 + ∑ j : Fin m, X s ω j) * |b k| :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) hsum_pos
          _ = (1 + ∑ j : Fin m, X s ω j) * B_sum := by rw [← Finset.mul_sum]
          _ ≤ (1 + C * w s) * B_sum := by
              gcongr
              exact hsum_bound (X s ω) (hX_nonneg s hs)
          _ = K₀ * w s + B_sum := by
              dsimp only [K₀]
              ring
      let u : ℝ → ℝ := fun s ↦ (w s + B_sum / K₁) * Real.exp (-K₁ * s)
      have hu_cont : ContinuousOn u (Ico 0 Tmax) :=
        (hw_cont.add continuousOn_const).mul
          ((continuous_const.mul continuous_id).rexp.continuousOn)
      have hu_deriv : ∀ s ∈ Ico 0 Tmax,
          HasDerivWithinAt u
            (((∑ k : Fin m, (P.mulVec (f (X s ω))) k) - K₁ * (w s + B_sum / K₁)) *
              Real.exp (-K₁ * s)) (Ici 0) s := by
        intro s hs
        have hlin : HasDerivWithinAt (fun v ↦ w v + B_sum / K₁)
            (∑ k : Fin m, (P.mulVec (f (X s ω))) k) (Ici 0) s :=
          (hw_deriv s hs).add_const _
        have hexp : HasDerivAt (fun v ↦ Real.exp (-K₁ * v)) (-K₁ * Real.exp (-K₁ * s)) s := by
          have h1 : HasDerivAt (fun v : ℝ ↦ -K₁ * v) (-K₁) s :=
            ((hasDerivAt_const s (-K₁)).mul (hasDerivAt_id' s)).congr_deriv (by ring)
          exact h1.exp.congr_deriv (mul_comm _ _)
        have hprod := hlin.mul hexp.hasDerivWithinAt
        convert hprod using 1
        ring
      have hu_deriv_nonpos : ∀ s ∈ Ico 0 Tmax,
          ((∑ k : Fin m, (P.mulVec (f (X s ω))) k) - K₁ * (w s + B_sum / K₁)) *
            Real.exp (-K₁ * s) ≤ 0 := by
        intro s hs
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (Real.exp_pos _))
        have hcancel : K₁ * (w s + B_sum / K₁) = K₀ * w s + w s + B_sum := by
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hK₁_pos)]
          dsimp only [K₁]
          ring
        linarith [hw_ineq s hs, hw_nonneg s hs]
      have hant : AntitoneOn u (Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (hu_cont.mono (Icc_subset_Ico_right ht.2))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hu_deriv s ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩).mono
              (by rw [interior_Icc]; exact fun v hv ↦ le_of_lt hv.1))
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact hu_deriv_nonpos s ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩)
      have hu_le : u t ≤ u 0 := hant (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
      simp only [u, mul_zero, Real.exp_zero, mul_one] at hu_le
      have hmul := mul_le_mul_of_nonneg_right hu_le (le_of_lt (Real.exp_pos (K₁ * t)))
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      have hw_le1 : w t ≤ (w 0 + B_sum / K₁) * Real.exp (K₁ * t) := by
        have : 0 ≤ B_sum / K₁ := by positivity
        linarith
      have hw0_le : w 0 ≤ W₀_ub := by
        have hX0_norm : ∀ j : Fin m, X 0 ω j ≤ M := by
          intro j
          have h0eq : X 0 ω = X0 ω :=
            ((isSystemSol_def f (X0 ω) (fun s ↦ X s ω) Tmax).mp hsysω).2.1
          rw [h0eq]
          calc X0 ω j ≤ |X0 ω j| := le_abs_self _
            _ ≤ ‖X0 ω‖ := norm_le_pi_norm (X0 ω) j
            _ ≤ M₀ := hM₀ (mem_range_self ω)
            _ ≤ M := le_max_left _ _
        calc w 0 = ∑ k : Fin m, ∑ j : Fin m, P k j * X 0 ω j := by
              simp only [w, Matrix.mulVec, dotProduct]
          _ ≤ ∑ k : Fin m, ∑ j : Fin m, P k j * M :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hX0_norm j) (hP_nonneg k j)
          _ = P_sum * M := by
              dsimp only [P_sum]
              simp only [Finset.sum_mul]
      have hw0_pos : 0 ≤ w 0 + B_sum / K₁ := by
        have hw0 : 0 ≤ w 0 := hw_nonneg 0 ⟨le_rfl, hTmax⟩
        positivity
      have hw_le : w t ≤ Wmax :=
        calc w t ≤ (w 0 + B_sum / K₁) * Real.exp (K₁ * t) := hw_le1
          _ ≤ (W₀_ub + B_sum / K₁) * Real.exp (K₁ * Tmax) := by
              refine mul_le_mul (by linarith) ?_ (le_of_lt (Real.exp_pos _)) (by positivity)
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt hK₁_pos))
      refine ⟨hX_nonneg t ht i, ?_⟩
      calc X t ω i ≤ (P.mulVec (X t ω)) i / P i i :=
            (hcoord_bound (X t ω) (hX_nonneg t ht) i).2
        _ = (P.mulVec (X t ω)) i * (P i i)⁻¹ := div_eq_mul_inv _ _
        _ ≤ w t * (P i i)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt (hP_diag_pos i)))
            exact Finset.single_le_sum
              (fun k _ ↦ (hcoord_bound (X t ω) (hX_nonneg t ht) k).1) (Finset.mem_univ i)
        _ ≤ Wmax * C := by
            refine mul_le_mul hw_le ?_ (inv_nonneg.mpr (le_of_lt (hP_diag_pos i))) hWmax_nonneg
            exact Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (le_of_lt (hP_diag_pos k)))
              (Finset.mem_univ i)
    have hev_le : ∀ᶠ t in nhdsWithin Tmax (Iio Tmax),
        (∑ i : Fin m, ⨆ ω : Ω, |X t ω i|) ≤ (m : ℝ) * Xmax := by
      filter_upwards [Ico_mem_nhdsLT hTmax] with t ht
      calc (∑ i : Fin m, ⨆ ω : Ω, |X t ω i|)
          ≤ ∑ _i : Fin m, Xmax := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine ciSup_le fun ω ↦ ?_
            have hmem := hpt_bound t ht ω i
            rw [abs_of_nonneg hmem.1]
            exact hmem.2
        _ = (m : ℝ) * Xmax := by simp
    have hnot_tend : ¬ Tendsto (fun t ↦ ∑ i : Fin m, ⨆ ω : Ω, |X t ω i|)
        (nhdsWithin Tmax (Iio Tmax)) atTop := by
      intro htend
      obtain ⟨t, hle, hgt⟩ :=
        (hev_le.and ((Filter.tendsto_atTop.mp htend) ((m : ℝ) * Xmax + 1))).exists
      linarith
    exact hnot_tend hunb

/-- **Necessity of quasi-positivity in `lem:class2`** (`sn-article.tex:997-1000`): without standing
quasi-positivity (`IsQuasiPositive f`), the literal statement of `lem:class2` is false even
when $f : \mathbb{R}^1 \to \mathbb{R}^1$ is $C^\infty$ with polynomial growth ($f(r) = -r^2 - 1$),
$P = (1)$, $\mathbf{b} = (0)$, and $X_0 = (0) \ge 0$, since the unique maximal solution
$X(t) = (-\tan t)$ blows up in finite time at $T^* = \pi / 2$. -/
theorem appendix_triangular_global_existence_needs_quasipositivity :
    ∃ (m : ℕ) (f : (Fin m → ℝ) → (Fin m → ℝ)),
      ContDiff ℝ 1 f ∧
      ¬ IsQuasiPositive f ∧
      (∃ C : ℝ, ∀ r : Fin m → ℝ, ‖f r‖ ≤ C * (1 + ‖r‖) ^ 2) ∧
      (∃ (b : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ),
        (∀ i j : Fin m, i < j → P i j = 0) ∧
        IsUnit P.det ∧
        (∀ i j : Fin m, 0 ≤ P i j) ∧
        (∀ r : Fin m → ℝ, (∀ i : Fin m, 0 ≤ r i) →
          ∀ i : Fin m, (P.mulVec (f r)) i ≤ (1 + ∑ j : Fin m, r j) * b i)) ∧
      (∃ X0 : Fin m → ℝ, (∀ i : Fin m, 0 ≤ X0 i) ∧
        ¬ (∃ X : ℝ → Fin m → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 X0 X)) := by
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun r _ ↦ -((r 0) ^ 2 + 1)
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro _
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.pow 2).add
      contDiff_const).neg
  have hnqp : ¬ IsQuasiPositive f := by
    rw [isQuasiPositive_def]
    intro hqp
    have h0 := hqp 0 0 (fun _ ↦ le_rfl) rfl
    dsimp only [f] at h0
    norm_num at h0
  have hpoly : ∃ C : ℝ, ∀ r : Fin 1 → ℝ, ‖f r‖ ≤ C * (1 + ‖r‖) ^ 2 := by
    refine ⟨1, fun r ↦ ?_⟩
    rw [one_mul, pi_norm_le_iff_of_nonneg (sq_nonneg _)]
    intro i
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hr0 : |r 0| ≤ ‖r‖ := norm_le_pi_norm r 0
    have hsq : (r 0) ^ 2 ≤ ‖r‖ ^ 2 := by
      rw [← sq_abs (r 0)]
      gcongr
    have hnorm : 0 ≤ ‖r‖ := norm_nonneg r
    nlinarith
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hP_tri : ∀ i j : Fin 1, i < j → P i j = 0 := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact False.elim (lt_irrefl 0 hij)
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hP_nonneg : ∀ i j : Fin 1, 0 ≤ P i j := fun i j ↦ by
    fin_cases i; fin_cases j; simp [P]
  have hgrowth : ∀ r : Fin 1 → ℝ, (∀ i : Fin 1, 0 ≤ r i) →
      ∀ i : Fin 1, (P.mulVec (f r)) i ≤ (1 + ∑ j : Fin 1, r j) * b i := by
    intro r _ i
    simp only [P, Matrix.one_mulVec, b, mul_zero, f]
    nlinarith
  let X0 : Fin 1 → ℝ := fun _ ↦ 0
  have hX0 : ∀ i : Fin 1, 0 ≤ X0 i := fun _ ↦ le_rfl
  refine ⟨1, f, hf, hnqp, hpoly, ⟨b, P, hP_tri, hP_det, hP_nonneg, hgrowth⟩, X0, hX0, ?_⟩
  rintro ⟨X, hX⟩
  let T : ℝ := Real.pi / 2
  have hT_pos : 0 < T := Real.pi_div_two_pos
  have hsol_X : IsSystemSol f X0 X T :=
    (isSystemSol_iff_isODESolOn f X0 X T).mpr (hX.toIsODESolOn hT_pos)
  let Y : ℝ → Fin 1 → ℝ := fun t _ ↦ -Real.tan t
  have hY_deriv : ∀ t ∈ Ico 0 T, HasDerivAt (fun s ↦ -Real.tan s) (f (Y t) 0) t := by
    intro t ht
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1, ht.2⟩
    have htan := (Real.hasDerivAt_tan hcos_pos.ne').neg
    have htrig : -(1 / Real.cos t ^ 2) = f (Y t) 0 := by
      dsimp only [f, Y]
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_pos.ne']
      linarith
    exact htrig ▸ htan
  have hsol_Y : IsSystemSol f X0 Y T := by
    rw [isSystemSol_def]
    refine ⟨hT_pos, ?_, ?_, ?_⟩
    · ext i
      simp [Y, X0]
    · intro t ht
      rw [continuousWithinAt_pi]
      intro _
      exact (hY_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ : Fin 1 ↦ 1
      have hL : HasDerivWithinAt (fun s ↦ L (-Real.tan s)) (L (f (Y t) 0)) (Ici 0) t :=
        L.hasFDerivAt.comp_hasDerivWithinAt t (hY_deriv t ht).hasDerivWithinAt
      exact hL.congr (fun s _ ↦ rfl) rfl
  have hXY_eq : ∀ t ∈ Ico 0 T, X t = Y t :=
    (appendix_local_existence_and_blowup_alternative hf X0).2.1 T X Y hsol_X hsol_Y
  have hsol_X1 : IsSystemSol f X0 X (T + 1) :=
    (isSystemSol_iff_isODESolOn f X0 X (T + 1)).mpr (hX.toIsODESolOn (by linarith))
  have hX_cont : ContinuousOn X (Ico 0 (T + 1)) :=
    ((isSystemSol_def f X0 X (T + 1)).mp hsol_X1).2.2.1
  have hmem : T ∈ Ico 0 (T + 1) := ⟨le_of_lt hT_pos, by linarith⟩
  have hX0_tend : Tendsto (fun t ↦ X t 0) (nhdsWithin T (Iio T)) (𝓝 (X T 0)) := by
    have hc := ((continuous_apply (0 : Fin 1)).comp_continuousOn hX_cont T hmem).tendsto
    refine hc.mono_left (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ?_))
    refine ⟨Ioi 0, isOpen_Ioi, hT_pos, fun s hs ↦ ?_⟩
    exact ⟨le_of_lt hs.1, by linarith [show s < T from hs.2]⟩
  have hcos_tend : Tendsto Real.cos (nhdsWithin T (Iio T)) (𝓝 0) := by
    have hc := (Real.continuous_cos.continuousAt (x := T)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio T))
    simpa [T, Real.cos_pi_div_two] using hc
  have hsin_tend : Tendsto Real.sin (nhdsWithin T (Iio T)) (𝓝 1) := by
    have hs := (Real.continuous_sin.continuousAt (x := T)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio T))
    simpa [T, Real.sin_pi_div_two] using hs
  have hcos_pos_ev : ∀ᶠ t in nhdsWithin T (Iio T), 0 < Real.cos t := by
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    exact Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1.le, ht.2⟩
  have heq_ev : ∀ᶠ t in nhdsWithin T (Iio T), X t 0 * Real.cos t = -Real.sin t := by
    filter_upwards [Ico_mem_nhdsLT hT_pos, hcos_pos_ev] with t ht hcos_pos
    rw [hXY_eq t ht]
    dsimp only [Y]
    rw [Real.tan_eq_sin_div_cos, neg_mul, div_mul_cancel₀ _ hcos_pos.ne']
  have hprod_tend : Tendsto (fun t ↦ X t 0 * Real.cos t) (nhdsWithin T (Iio T)) (𝓝 0) := by
    simpa using hX0_tend.mul hcos_tend
  have hneg_sin_tend : Tendsto (fun t ↦ -Real.sin t) (nhdsWithin T (Iio T)) (𝓝 (-1)) :=
    hsin_tend.neg
  have hprod_tend' : Tendsto (fun t ↦ X t 0 * Real.cos t) (nhdsWithin T (Iio T)) (𝓝 (-1)) :=
    hneg_sin_tend.congr' (heq_ev.mono fun _ h ↦ h.symm)
  have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique hprod_tend hprod_tend'
  norm_num at h01

/-- Unconditional joint non-vacuity witness for the repaired Lemma `lem:class2`
(`appendix_triangular_global_existence` and `appendix_triangular_family_global_existence`),
instantiated on a non-degenerate $2 \times 2$ non-diagonal lower-triangular matrix $P$ and a
nonlinear quasi-positive vector field $f$ starting from $X_0 = (1, 2) > 0$ (and a bounded
non-constant $\mathbb{R}$-family $X_0(\omega)$). -/
theorem appendix_triangular_global_existence_nonvacuity :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (b : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (X0 : Fin 2 → ℝ) (X0_fam : ℝ → Fin 2 → ℝ),
      ContDiff ℝ 1 f ∧
      IsQuasiPositive f ∧
      (∀ i j : Fin 2, i < j → P i j = 0) ∧
      IsUnit P.det ∧
      (∀ i j : Fin 2, 0 ≤ P i j) ∧
      (∀ r : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ r i) →
        ∀ i : Fin 2, (P.mulVec (f r)) i ≤ (1 + ∑ j : Fin 2, r j) * b i) ∧
      (∀ i : Fin 2, 0 ≤ X0 i) ∧
      BddAbove (Set.range fun ω : ℝ ↦ ‖X0_fam ω‖) ∧
      (∀ ω : ℝ, ∀ i : Fin 2, 0 ≤ X0_fam ω i) ∧
      ((∃ X : ℝ → Fin 2 → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 X0 X) ∧
        ∀ T > 0, ∃ X : ℝ → Fin 2 → ℝ, IsSystemSol f X0 X T) ∧
      ((∀ T > 0, ∃ X : ℝ → ℝ → Fin 2 → ℝ, IsFamilySystemSol f X0_fam X T) ∧
        ∀ ω : ℝ, ∃ Xω : ℝ → Fin 2 → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 (X0_fam ω) Xω) := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun r ↦ ![r 1, -(r 0) * r 1 + r 0]
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.neg).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hqp : IsQuasiPositive f := by
    rw [isQuasiPositive_def]
    intro i z hz hzi
    fin_cases i
    · have hz0 : 0 ≤ z 1 := hz 1
      simpa [f] using hz0
    · have hz1 : z 1 = 0 := hzi
      have hz0 : 0 ≤ z 0 := hz 0
      simpa [f, hz1] using hz0
  let b : Fin 2 → ℝ := ![1, 2]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  have hP_tri : ∀ i j : Fin 2, i < j → P i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]
  have hP_det : IsUnit P.det := by
    have hdet : P.det = 1 := by
      simp [P, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  have hP_nonneg : ∀ i j : Fin 2, 0 ≤ P i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hgrowth : ∀ r : Fin 2 → ℝ, (∀ i : Fin 2, 0 ≤ r i) →
      ∀ i : Fin 2, (P.mulVec (f r)) i ≤ (1 + ∑ j : Fin 2, r j) * b i := by
    intro r hr i
    have hr0 : 0 ≤ r 0 := hr 0
    have hr1 : 0 ≤ r 1 := hr 1
    fin_cases i
    · simp only [P, Matrix.mulVec, dotProduct, f, b, Fin.sum_univ_two, Matrix.of_apply]
      change 1 * r 1 + 0 * (-r 0 * r 1 + r 0) ≤ (1 + (r 0 + r 1)) * 1
      linarith
    · simp only [P, Matrix.mulVec, dotProduct, f, b, Fin.sum_univ_two, Matrix.of_apply]
      change 1 * r 1 + 1 * (-r 0 * r 1 + r 0) ≤ (1 + (r 0 + r 1)) * 2
      nlinarith
  let X0 : Fin 2 → ℝ := ![1, 2]
  have hX0 : ∀ i : Fin 2, 0 ≤ X0 i := by
    intro i
    fin_cases i <;> norm_num [X0]
  let X0_fam : ℝ → Fin 2 → ℝ := fun ω ↦ ![1 + Real.sin ω, 2 + Real.cos ω]
  have hX0_fam_nonneg : ∀ ω : ℝ, ∀ i : Fin 2, 0 ≤ X0_fam ω i := by
    intro ω i
    fin_cases i
    · change 0 ≤ 1 + Real.sin ω
      linarith [Real.neg_one_le_sin ω]
    · change 0 ≤ 2 + Real.cos ω
      linarith [Real.neg_one_le_cos ω]
  have hX0_fam_bdd : BddAbove (Set.range fun ω : ℝ ↦ ‖X0_fam ω‖) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨ω, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · rw [Real.norm_eq_abs]
      change |1 + Real.sin ω| ≤ 3
      exact abs_le.mpr ⟨by linarith [Real.neg_one_le_sin ω], by linarith [Real.sin_le_one ω]⟩
    · rw [Real.norm_eq_abs]
      change |2 + Real.cos ω| ≤ 3
      exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos ω], by linarith [Real.cos_le_one ω]⟩
  exact ⟨f, b, P, X0, X0_fam, hf, hqp, hP_tri, hP_det, hP_nonneg, hgrowth, hX0,
    hX0_fam_bdd, hX0_fam_nonneg,
    appendix_triangular_global_existence hf hqp b P hP_tri hP_det hP_nonneg hgrowth hX0,
    appendix_triangular_family_global_existence hf hqp b P hP_tri hP_det hP_nonneg hgrowth
      hX0_fam_bdd hX0_fam_nonneg⟩

end Papers.arxiv_2310_03058
