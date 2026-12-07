module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v2),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12903.Defs
public import Papers.arxiv_2312_12903.CandidateFlows
public import Papers.arxiv_2312_12903.OdeSplitting
public import Papers.arxiv_2312_12903.DiffeoFlowApprox
public import Papers.arxiv_2312_12903.LieBracketFlows
public import Papers.arxiv_2312_12903.LieBracketApprox

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Universal Approximation for Lie Bracket-Generating Control Families

Formalization of Corollary 1 from Yifei Duan and Yongqiang Cai,
*A Minimal Control Family of Dynamical Systems for Universal Approximation* (`arXiv:2312.12903v2`,
`root.tex`, lines 885–894): by structural induction over iterated
Lie brackets (`LieBracketClosure`) using the 4-flow commutator approximation
(`commutator_flow_approx`), every cutoff flow in $\mathrm{Lie}(\mathcal{F})$ is uniformly
approximated on compact balls by $\mathcal{H}(\mathcal{F})$, yielding the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$ whenever $\mathrm{Lie}(\mathcal{F})$ is dense in
$C(\mathcal{K}, \mathbb{R}^d)$ on compact sets.

## Main declarations

* `hasCUAP_flowHypothesisSpace_of_dense_lie`: Corollary 1 (`root.tex:888-891`).

## Source correspondence

* `root.tex` (`arXiv:2312.12903v2`):
  - Corollary 1 (`root.tex:888-891`):
    `hasCUAP_flowHypothesisSpace_of_dense_lie`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903
/-! ### Corollary 1: Lie-Trotter Approximation and Dense Lie Bracket Families -/

private lemma flowMap_dist_le_exp_of_lip_on_ball {d : ℕ} {f : Vec d → Vec d}
    (hf : IsGloballyLipschitz f) {R L T : ℝ} (_hL : 0 ≤ L) (hT : 0 ≤ T)
    (hlip : ∀ y ∈ Metric.closedBall (0 : Vec d) R, ∀ z ∈ Metric.closedBall (0 : Vec d) R,
      ‖f y - f z‖ ≤ L * ‖y - z‖)
    {p₁ p₂ : Vec d}
    (hp₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, flowMap f hf s p₁ ∈ Metric.closedBall (0 : Vec d) R)
    (hp₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, flowMap f hf s p₂ ∈ Metric.closedBall (0 : Vec d) R) :
    ‖flowMap f hf T p₁ - flowMap f hf T p₂‖ ≤ Real.exp (L * T) * ‖p₁ - p₂‖ := by
  let d_s : ℝ → Vec d := fun s ↦ flowMap f hf s p₁ - flowMap f hf s p₂
  have hcont : ContinuousOn d_s (Set.Icc 0 T) :=
    ((continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_flowMap f hf p₁ s).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_flowMap f hf p₂ s).continuousAt)).continuousOn
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt d_s (f (flowMap f hf s p₁) - f (flowMap f hf s p₂)) (Set.Ici s) s :=
    fun s _ ↦ ((hasDerivAt_flowMap f hf p₁ s).sub (hasDerivAt_flowMap f hf p₂ s)).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) T,
      ‖f (flowMap f hf s p₁) - f (flowMap f hf s p₂)‖ ≤ L * ‖d_s s‖ + 0 := by
    intro s hs; rw [add_zero]; exact hlip _ (hp₁ s ⟨hs.1, hs.2.le⟩) _ (hp₂ s ⟨hs.1, hs.2.le⟩)
  have hd0 : ‖d_s 0‖ ≤ ‖p₁ - p₂‖ := by simp [d_s]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hd0 hbound T ⟨hT, le_refl T⟩
  rw [sub_zero, gronwallBound_ε0] at hgr; exact hgr.trans_eq (mul_comm _ _)

private lemma eulerIter_approx_step {d : ℕ}
    {w_tilde eulerStep : Vec d → Vec d} (hwt_lip : IsGloballyLipschitz w_tilde)
    {R_enl L_g1 M_g1 C_eul Δt τ : ℝ} (hLg1_pos : 0 < L_g1) (hMg1_pos : 0 < M_g1)
    (hΔt_pos : 0 < Δt) (hCeul : L_g1 * M_g1 * Real.exp (L_g1 * τ) +
      (C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ)) ≤ C_eul)
    (hwt_b : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖w_tilde y‖ ≤ M_g1)
    (hwt_lip_b : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖w_tilde y - w_tilde z‖ ≤ L_g1 * ‖y - z‖)
    (hexact : ∀ z ∈ Metric.closedBall (0 : Vec d) R_enl,
      ‖flowMap w_tilde hwt_lip Δt z - (z + Δt • w_tilde z)‖ ≤
        L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2)
    (heuler : ∀ z ∈ Metric.closedBall (0 : Vec d) R_enl,
      ‖eulerStep z - (z + Δt • w_tilde z)‖ ≤
        (C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ)) * Δt ^ 2)
    (hMg1_Δt : M_g1 * Δt ≤ 1 / 8)
    (heul_tol : Real.exp (L_g1 * τ) * C_eul * τ * Δt ≤ 1 / 8)
    {K' : Set (Vec d)} {R_k₀ : ℝ} (hRk₀_sub : K' ⊆ Metric.closedBall (0 : Vec d) R_k₀)
    (hRenl_ge : R_k₀ + 1 ≤ R_enl)
    (hwt_stay : ∀ x ∈ K', ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖flowMap w_tilde hwt_lip s x‖ ≤ R_enl - 1 / 2)
    {n : ℕ} (hnΔt : (n : ℝ) * Δt = τ)
    {x : Vec d} (hx : x ∈ K') :
    ∀ k ≤ n,
      ‖flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x - eulerStep^[k] x‖ ≤
        Real.exp ((k : ℝ) * L_g1 * Δt) * ((k : ℝ) * C_eul * Δt ^ 2) ∧
      ‖eulerStep^[k] x‖ ≤ R_enl - 1 / 4 := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, Function.iterate_zero,
      id_eq, flowMap_zero, sub_self, norm_zero, le_rfl, true_and]
    have hx_n : ‖x‖ ≤ R_k₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRk₀_sub hx
    linarith
  | succ k ih =>
    have hk_lt : k < n := hk
    obtain ⟨ih_err, ih_ball⟩ := ih hk_lt.le
    have hkΔt_le : (k : ℝ) * Δt ≤ τ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) hΔt_pos.le).trans_eq hnΔt
    have hk1Δt_le : ((k + 1 : ℕ) : ℝ) * Δt ≤ τ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le).trans_eq hnΔt
    have hfl1_n : ‖flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x‖ ≤ R_enl := by
      linarith [hwt_stay x hx ((k : ℝ) * Δt) ⟨by positivity, hkΔt_le⟩]
    have hek_n : ‖eulerStep^[k] x‖ ≤ R_enl := by linarith
    have hek_ball : eulerStep^[k] x ∈ Metric.closedBall (0 : Vec d) R_enl := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hek_n
    have hR_Δt_b : R_enl + M_g1 * |Δt| + 1 ≤ R_enl + 2 := by
      rw [abs_of_nonneg hΔt_pos.le]; linarith
    have hgr_step := flowMap_dist_le_exp_of_lip_on_ball hwt_lip hLg1_pos.le hΔt_pos.le
      hwt_lip_b
      (fun s hs ↦ norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_enl) (R := R_enl + 2)
        hwt_lip hMg1_pos.le hwt_b hfl1_n hR_Δt_b s (by rwa [Set.uIcc_of_le hΔt_pos.le]))
      (fun s hs ↦ norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_enl) (R := R_enl + 2)
        hwt_lip hMg1_pos.le hwt_b hek_n hR_Δt_b s (by rwa [Set.uIcc_of_le hΔt_pos.le]))
    have hfl_add : flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x =
        flowMap w_tilde hwt_lip Δt (flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x) := by
      have harg : (((k + 1 : ℕ) : ℝ) * Δt) = Δt + (k : ℝ) * Δt := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      rw [harg, flowMap_add]
    have hloc1 := hexact (eulerStep^[k] x) hek_ball
    have hloc2 := heuler (eulerStep^[k] x) hek_ball
    have hloc_comb : ‖flowMap w_tilde hwt_lip Δt (eulerStep^[k] x) -
        eulerStep (eulerStep^[k] x)‖ ≤ C_eul * Δt ^ 2 := by
      have hsub2 : ‖(eulerStep^[k] x + Δt • w_tilde (eulerStep^[k] x)) -
          eulerStep (eulerStep^[k] x)‖ ≤
          (C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ)) * Δt ^ 2 := by
        rw [norm_sub_rev]; exact hloc2
      rw [← sub_add_sub_cancel (flowMap w_tilde hwt_lip Δt (eulerStep^[k] x))
          (eulerStep^[k] x + Δt • w_tilde (eulerStep^[k] x)) (eulerStep (eulerStep^[k] x))]
      have htri := norm_add_le
        (flowMap w_tilde hwt_lip Δt (eulerStep^[k] x) -
          (eulerStep^[k] x + Δt • w_tilde (eulerStep^[k] x)))
        ((eulerStep^[k] x + Δt • w_tilde (eulerStep^[k] x)) - eulerStep (eulerStep^[k] x))
      have hce : (L_g1 * M_g1 * Real.exp (L_g1 * τ) +
          (C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ))) * Δt ^ 2 ≤ C_eul * Δt ^ 2 :=
        mul_le_mul_of_nonneg_right hCeul (sq_nonneg Δt)
      linarith
    have hexp_mul : Real.exp (L_g1 * Δt) * Real.exp ((k : ℝ) * L_g1 * Δt) =
        Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) := by
      rw [← Real.exp_add]; congr 1; simp only [Nat.cast_add, Nat.cast_one]; ring
    have hC_pos : 0 ≤ C_eul := by
      have h0 : 0 ≤ ‖flowMap w_tilde hwt_lip Δt (eulerStep^[k] x) - eulerStep (eulerStep^[k] x)‖ :=
        norm_nonneg _
      have hsq : 0 < Δt ^ 2 := sq_pos_of_pos hΔt_pos
      nlinarith
    have hstep_e : ‖flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x -
          eulerStep^[k + 1] x‖ ≤
        Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) *
          (((k + 1 : ℕ) : ℝ) * C_eul * Δt ^ 2) := by
      rw [Function.iterate_succ_apply', hfl_add,
        ← sub_add_sub_cancel
          (flowMap w_tilde hwt_lip Δt (flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x))
          (flowMap w_tilde hwt_lip Δt (eulerStep^[k] x)) (eulerStep (eulerStep^[k] x))]
      have htri := norm_add_le
        (flowMap w_tilde hwt_lip Δt (flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x) -
          flowMap w_tilde hwt_lip Δt (eulerStep^[k] x))
        (flowMap w_tilde hwt_lip Δt (eulerStep^[k] x) - eulerStep (eulerStep^[k] x))
      have hterm1 : Real.exp (L_g1 * Δt) *
          ‖flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x - eulerStep^[k] x‖ ≤
          Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) * ((k : ℝ) * C_eul * Δt ^ 2) := by
        rw [← hexp_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ih_err (Real.exp_pos _).le
      have hexp_ge1 : C_eul * Δt ^ 2 ≤
          Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) * (C_eul * Δt ^ 2) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
      have hsum_r : Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) * ((k : ℝ) * C_eul * Δt ^ 2) +
          Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) * (C_eul * Δt ^ 2) =
          Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) *
            (((k + 1 : ℕ) : ℝ) * C_eul * Δt ^ 2) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      linarith
    refine ⟨hstep_e, ?_⟩
    have herr_le : ‖flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x -
        eulerStep^[k + 1] x‖ ≤ 1 / 8 := by
      have hexp_le : Real.exp (((k + 1 : ℕ) : ℝ) * L_g1 * Δt) ≤ Real.exp (L_g1 * τ) :=
        Real.exp_le_exp.mpr (by
          rw [show ((k + 1 : ℕ) : ℝ) * L_g1 * Δt = L_g1 * (((k + 1 : ℕ) : ℝ) * Δt) by ring]
          exact mul_le_mul_of_nonneg_left hk1Δt_le hLg1_pos.le)
      have hkt_le : ((k + 1 : ℕ) : ℝ) * C_eul * Δt ^ 2 ≤ C_eul * τ * Δt := by
        have : ((k + 1 : ℕ) : ℝ) * Δt * (C_eul * Δt) ≤ τ * (C_eul * Δt) :=
          mul_le_mul_of_nonneg_right hk1Δt_le (by positivity)
        linarith [show ((k + 1 : ℕ) : ℝ) * C_eul * Δt ^ 2 =
          ((k + 1 : ℕ) : ℝ) * Δt * (C_eul * Δt) by ring,
          show C_eul * τ * Δt = τ * (C_eul * Δt) by ring]
      exact ((hstep_e.trans (mul_le_mul hexp_le hkt_le (by positivity)
        (Real.exp_pos _).le)).trans_eq (by ring)).trans heul_tol
    have hfl2_le := hwt_stay x hx (((k + 1 : ℕ) : ℝ) * Δt) ⟨by positivity, hk1Δt_le⟩
    have htri_n : ‖eulerStep^[k + 1] x‖ ≤
        ‖flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x‖ +
        ‖flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x - eulerStep^[k + 1] x‖ := by
      rw [norm_sub_rev (flowMap w_tilde hwt_lip _ x)]
      simpa using norm_add_le (flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x)
        (eulerStep^[k + 1] x - flowMap w_tilde hwt_lip (((k + 1 : ℕ) : ℝ) * Δt) x)
    linarith

private lemma trotterFold_approx_step {d m : ℕ}
    {f_vec g : Fin m → Vec d → Vec d} (hf_lip : ∀ i : Fin m, IsGloballyLipschitz (f_vec i))
    {a : Fin m → ℝ} (ha_nn : ∀ i : Fin m, 0 ≤ a i)
    {R_enl M_h1 M_g1 L_h1 L_g1 A_sum Δt τ : ℝ}
    (_hMh1_nn : 0 ≤ M_h1) (hMg1_pos : 0 < M_g1) (hLg1_pos : 0 < L_g1) (hAsum_nn : 0 ≤ A_sum)
    (hΔt_pos : 0 < Δt) (hLh1_le_Lg1 : L_h1 ≤ L_g1)
    (ha_le_A : ∀ i : Fin m, a i ≤ A_sum)
    (hMh1_le_Mg1_Δt : ∀ i : Fin m, M_h1 * (a i * Δt) ≤ M_g1 * Δt)
    (hm_Mg1_Δt : (m : ℝ) * M_g1 * Δt ≤ 1 / 8)
    (hf_lip_b : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
        ‖f_vec i y - f_vec i z‖ ≤ L_h1 * ‖y - z‖)
    (hg_b : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖g i y‖ ≤ M_g1)
    (hsub_stay : ∀ (i : Fin m) (z : Vec d), z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) →
      ∀ s₃ ∈ Set.uIcc 0 (a i * Δt),
        flowMap (f_vec i) (hf_lip i) s₃ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2))
    (hsub_bound : ∀ (i : Fin m) (z : Vec d), z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) →
      ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) z - z‖ ≤ M_h1 * (a i * Δt) ∧
      ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) z - (z + Δt • g i z)‖ ≤
        L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2)
    {y₁ y₂ : Vec d} (hy₁ : ‖y₁‖ ≤ R_enl) (hy₂ : ‖y₂‖ ≤ R_enl - 1 / 4) :
    ∀ (l : List (Fin m)), l.length ≤ m →
      ‖l.foldl (fun y i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt) y) y₁ - y₁‖ ≤
        (l.length : ℝ) * (M_g1 * Δt) ∧
      ‖l.foldl (fun y i ↦ y + Δt • g i y) y₂ - y₂‖ ≤ (l.length : ℝ) * (M_g1 * Δt) ∧
      ‖l.foldl (fun y i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt) y) y₁ -
        l.foldl (fun y i ↦ y + Δt • g i y) y₂‖ ≤
        Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) * ‖y₁ - y₂‖ +
          (l.length : ℝ) * Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) *
            (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih_l =>
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨ih_d1, ih_d2, ih_e⟩ := ih_l (Nat.le_of_succ_le hl)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one]
    set p₁ := l.foldl (fun y j ↦ flowMap (f_vec j) (hf_lip j) (a j * Δt) y) y₁
    set p₂ := l.foldl (fun y j ↦ y + Δt • g j y) y₂
    have hl_m : (l.length : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hl)
    have hl_disp : (l.length : ℝ) * (M_g1 * Δt) ≤ 1 / 8 := by
      have h1 : (l.length : ℝ) * (M_g1 * Δt) ≤ (m : ℝ) * M_g1 * Δt := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hl_m (mul_nonneg hMg1_pos.le hΔt_pos.le)
      exact h1.trans hm_Mg1_Δt
    have hp1_in : p₁ ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖p₁‖ ≤ ‖y₁‖ + ‖p₁ - y₁‖ := by simpa using norm_add_le y₁ (p₁ - y₁)
      linarith
    have hp2_in : p₂ ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖p₂‖ ≤ ‖y₂‖ + ‖p₂ - y₂‖ := by simpa using norm_add_le y₂ (p₂ - y₂)
      linarith
    have hai_nn : 0 ≤ a i * Δt := mul_nonneg (ha_nn i) hΔt_pos.le
    have hai_le := ha_le_A i
    refine ⟨?_, ?_, ?_⟩
    · rw [show flowMap (f_vec i) (hf_lip i) (a i * Δt) p₁ - y₁ =
          (flowMap (f_vec i) (hf_lip i) (a i * Δt) p₁ - p₁) + (p₁ - y₁) by abel]
      have hd1 := ((hsub_bound i p₁ hp1_in).1).trans (hMh1_le_Mg1_Δt i)
      exact ((norm_add_le _ _).trans (add_le_add hd1 ih_d1)).trans_eq (by ring)
    · rw [show p₂ + Δt • g i p₂ - y₂ = (p₂ - y₂) + Δt • g i p₂ by abel]
      have hgi : ‖Δt • g i p₂‖ ≤ M_g1 * Δt := by
        rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le]
        exact (mul_le_mul_of_nonneg_left
          (hg_b i p₂ (Metric.closedBall_subset_closedBall (by linarith) hp2_in))
          hΔt_pos.le).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add ih_d2 hgi)).trans_eq (by ring)
    · have hgr_i := flowMap_dist_le_exp_of_lip_on_ball (R := R_enl + 2) (hf_lip i)
        hLg1_pos.le hai_nn
        (fun y hy z hz ↦ (hf_lip_b i y hy z hz).trans
          (mul_le_mul_of_nonneg_right hLh1_le_Lg1 (norm_nonneg _)))
        (fun s hs ↦ hsub_stay i p₁ hp1_in s (by rwa [Set.uIcc_of_le hai_nn]))
        (fun s hs ↦ hsub_stay i p₂ hp2_in s (by rwa [Set.uIcc_of_le hai_nn]))
      have hexp_ai : Real.exp (L_g1 * (a i * Δt)) ≤ Real.exp (L_g1 * (A_sum * Δt)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hai_le hΔt_pos.le) hLg1_pos.le)
      have hgr_i' : ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) p₁ -
          flowMap (f_vec i) (hf_lip i) (a i * Δt) p₂‖ ≤
          Real.exp (L_g1 * (A_sum * Δt)) * ‖p₁ - p₂‖ :=
        hgr_i.trans (mul_le_mul_of_nonneg_right hexp_ai (norm_nonneg _))
      rw [← sub_add_sub_cancel (flowMap (f_vec i) (hf_lip i) (a i * Δt) p₁)
        (flowMap (f_vec i) (hf_lip i) (a i * Δt) p₂) (p₂ + Δt • g i p₂)]
      have htri := norm_add_le
        (flowMap (f_vec i) (hf_lip i) (a i * Δt) p₁ -
          flowMap (f_vec i) (hf_lip i) (a i * Δt) p₂)
        (flowMap (f_vec i) (hf_lip i) (a i * Δt) p₂ - (p₂ + Δt • g i p₂))
      have hexp_add : Real.exp (L_g1 * (A_sum * Δt)) *
          Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) =
          Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) := by
        rw [← Real.exp_add]; congr 1; ring
      have ht1 : Real.exp (L_g1 * (A_sum * Δt)) * ‖p₁ - p₂‖ ≤
          Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) * ‖y₁ - y₂‖ +
            (l.length : ℝ) * Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) *
              (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left ih_e (Real.exp_pos (L_g1 * (A_sum * Δt))).le
        have hmul' : Real.exp (L_g1 * (A_sum * Δt)) * ‖p₁ - p₂‖ ≤
            Real.exp (L_g1 * (A_sum * Δt)) *
              (Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) * ‖y₁ - y₂‖) +
            Real.exp (L_g1 * (A_sum * Δt)) *
              ((l.length : ℝ) * Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) *
                (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2)) := by
          simpa only [mul_add] using hmul
        calc Real.exp (L_g1 * (A_sum * Δt)) * ‖p₁ - p₂‖
            ≤ Real.exp (L_g1 * (A_sum * Δt)) *
                (Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) * ‖y₁ - y₂‖) +
              Real.exp (L_g1 * (A_sum * Δt)) *
                ((l.length : ℝ) * Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) *
                  (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2)) := hmul'
          _ = Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) * ‖y₁ - y₂‖ +
              (l.length : ℝ) * Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) *
                (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by
              rw [← mul_assoc (Real.exp _), hexp_add]
              have hrt : Real.exp (L_g1 * (A_sum * Δt)) *
                  ((l.length : ℝ) * Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) *
                    (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2)) =
                  (l.length : ℝ) * Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) *
                    (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by
                have hexp_eq : Real.exp (L_g1 * (A_sum * Δt)) *
                    Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) =
                    Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) := hexp_add
                calc Real.exp (L_g1 * (A_sum * Δt)) *
                      ((l.length : ℝ) * Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt)) *
                        (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2))
                    = (l.length : ℝ) *
                        (Real.exp (L_g1 * (A_sum * Δt)) *
                          Real.exp ((l.length : ℝ) * L_g1 * (A_sum * Δt))) *
                        (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by ring
                  _ = (l.length : ℝ) * Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) *
                        (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by rw [hexp_eq]
              rw [hrt]
      have ht2 : L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2 ≤
          Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) *
            (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) :=
        le_mul_of_one_le_left (by positivity)
          (Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) hLg1_pos.le)
            (mul_nonneg hAsum_nn hΔt_pos.le)))
      have hloc2 := (hsub_bound i p₂ hp2_in).2
      have hsum_r : (l.length : ℝ) * Real.exp (((l.length : ℝ) + 1) * L_g1 *
          (A_sum * Δt)) * (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) +
          Real.exp (((l.length : ℝ) + 1) * L_g1 * (A_sum * Δt)) *
            (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) =
          ((l.length : ℝ) + 1) * Real.exp (((l.length : ℝ) + 1) * L_g1 *
            (A_sum * Δt)) * (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) := by ring
      linarith

private lemma trotterIter_approx_step {d m : ℕ}
    {f_vec g : Fin m → Vec d → Vec d} (hf_lip : ∀ i : Fin m, IsGloballyLipschitz (f_vec i))
    {Ψ_round eulerStep : Vec d → Vec d}
    {a : Fin m → ℝ} (ha_nn : ∀ i : Fin m, 0 ≤ a i)
    {R_k₀ R_enl M_h1 M_g1 L_h1 L_g1 A_sum C_tr Δt τ : ℝ}
    (hMh1_nn : 0 ≤ M_h1) (hMg1_pos : 0 < M_g1) (hLg1_pos : 0 < L_g1) (hAsum_nn : 0 ≤ A_sum)
    (hΔt_pos : 0 < Δt) (hΔt_le_τ : Δt ≤ τ) (hLh1_le_Lg1 : L_h1 ≤ L_g1)
    (ha_le_A : ∀ i : Fin m, a i ≤ A_sum)
    (hMh1_le_Mg1_Δt : ∀ i : Fin m, M_h1 * (a i * Δt) ≤ M_g1 * Δt)
    (hm_Mg1_Δt : (m : ℝ) * M_g1 * Δt ≤ 1 / 8)
    (hCtr : (m : ℝ) * L_g1 * M_g1 * Real.exp (L_g1 * τ) *
      Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) ≤ C_tr)
    (htr_tol : Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ * Δt ≤ 1 / 8)
    (hΨ_round_eq : ∀ z : Vec d,
      Ψ_round z = (List.finRange m).foldl (fun y i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt) y) z)
    (heuler_eq : ∀ z : Vec d,
      eulerStep z = (List.finRange m).foldl (fun y i ↦ y + Δt • g i y) z)
    (hf_lip_b : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
        ‖f_vec i y - f_vec i z‖ ≤ L_h1 * ‖y - z‖)
    (hg_b : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖g i y‖ ≤ M_g1)
    (hsub_stay : ∀ (i : Fin m) (z : Vec d), z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) →
      ∀ s₃ ∈ Set.uIcc 0 (a i * Δt),
        flowMap (f_vec i) (hf_lip i) s₃ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2))
    (hsub_bound : ∀ (i : Fin m) (z : Vec d), z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) →
      ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) z - z‖ ≤ M_h1 * (a i * Δt) ∧
      ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) z - (z + Δt • g i z)‖ ≤
        L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2)
    {K' : Set (Vec d)} (hRk₀_sub : K' ⊆ Metric.closedBall (0 : Vec d) R_k₀)
    (hRenl_ge : R_k₀ + 1 ≤ R_enl)
    {n : ℕ} (hnΔt : (n : ℝ) * Δt = τ)
    {x : Vec d} (hx : x ∈ K')
    (heuler_ball : ∀ k ≤ n, ‖eulerStep^[k] x‖ ≤ R_enl - 1 / 4) :
    ∀ k ≤ n,
      ‖Ψ_round^[k] x - eulerStep^[k] x‖ ≤
        Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
          ((k : ℝ) * C_tr * Δt ^ 2) ∧
      ‖Ψ_round^[k] x‖ ≤ R_enl := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, Function.iterate_zero,
      id_eq, sub_self, norm_zero, le_rfl, true_and]
    have hx_n : ‖x‖ ≤ R_k₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRk₀_sub hx
    linarith
  | succ k ih =>
    have hk_lt : k < n := hk
    obtain ⟨ih_err, ih_ball⟩ := ih hk_lt.le
    have hk1Δt_le : ((k + 1 : ℕ) : ℝ) * Δt ≤ τ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le).trans_eq hnΔt
    have hek_ball := heuler_ball k hk_lt.le
    have hrf := (trotterFold_approx_step hf_lip ha_nn hMh1_nn hMg1_pos hLg1_pos hAsum_nn
      hΔt_pos hLh1_le_Lg1 ha_le_A hMh1_le_Mg1_Δt hm_Mg1_Δt hf_lip_b hg_b hsub_stay hsub_bound
      ih_ball hek_ball (List.finRange m) (by simp)).2.2
    simp only [List.length_finRange, ← hΨ_round_eq, ← heuler_eq] at hrf
    have hexp_m_le : Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) ≤
        Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hΔt_le_τ hAsum_nn)
        (mul_nonneg (Nat.cast_nonneg m) hLg1_pos.le))
    have hctr_le : (m : ℝ) * Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
        (L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2) ≤ C_tr * Δt ^ 2 := by
      have h1 : (m : ℝ) * Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
          (L_g1 * M_g1 * Real.exp (L_g1 * τ)) ≤ C_tr := by
        have h2 : (m : ℝ) * L_g1 * M_g1 * Real.exp (L_g1 * τ) *
            Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) ≤
            (m : ℝ) * L_g1 * M_g1 * Real.exp (L_g1 * τ) *
            Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) :=
          mul_le_mul_of_nonneg_left hexp_m_le (by positivity)
        linarith
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg Δt)).trans_eq' (by ring)
    have hexp_k : Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
        Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) =
        Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) := by
      rw [← Real.exp_add]; congr 1; simp only [Nat.cast_add, Nat.cast_one]; ring
    have hCtr_nn : 0 ≤ C_tr :=
      le_trans (by positivity) hCtr
    have hstep_t : ‖Ψ_round^[k + 1] x - eulerStep^[k + 1] x‖ ≤
        Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
          (((k + 1 : ℕ) : ℝ) * C_tr * Δt ^ 2) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have ht1 : Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
          ‖Ψ_round^[k] x - eulerStep^[k] x‖ ≤
          Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
            ((k : ℝ) * C_tr * Δt ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left ih_err
          (Real.exp_pos ((m : ℝ) * L_g1 * (A_sum * Δt))).le
        have hassoc : Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
            (Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
              ((k : ℝ) * C_tr * Δt ^ 2)) =
            (Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
              Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt)))) *
              ((k : ℝ) * C_tr * Δt ^ 2) := (mul_assoc _ _ _).symm
        calc Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) * ‖Ψ_round^[k] x - eulerStep^[k] x‖
            ≤ Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
                (Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
                  ((k : ℝ) * C_tr * Δt ^ 2)) := hm
          _ = (Real.exp ((m : ℝ) * L_g1 * (A_sum * Δt)) *
                Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt)))) *
                ((k : ℝ) * C_tr * Δt ^ 2) := hassoc
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
                ((k : ℝ) * C_tr * Δt ^ 2) := by rw [hexp_k]
      have hexp_k_ge1 : C_tr * Δt ^ 2 ≤
          Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) * (C_tr * Δt ^ 2) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
      have hsum_k : Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
            ((k : ℝ) * C_tr * Δt ^ 2) +
          Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) * (C_tr * Δt ^ 2) =
          Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
            (((k + 1 : ℕ) : ℝ) * C_tr * Δt ^ 2) := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      linarith
    refine ⟨hstep_t, ?_⟩
    have herr_t : ‖Ψ_round^[k + 1] x - eulerStep^[k + 1] x‖ ≤ 1 / 8 := by
      have hexp_le : Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) ≤
          Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show ((k + 1 : ℕ) : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt)) =
            (m : ℝ) * L_g1 * (A_sum * (((k + 1 : ℕ) : ℝ) * Δt)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1Δt_le hAsum_nn)
          (mul_nonneg (Nat.cast_nonneg m) hLg1_pos.le)
      have hkt_le : ((k + 1 : ℕ) : ℝ) * C_tr * Δt ^ 2 ≤ C_tr * τ * Δt := by
        have : ((k + 1 : ℕ) : ℝ) * Δt * (C_tr * Δt) ≤ τ * (C_tr * Δt) :=
          mul_le_mul_of_nonneg_right hk1Δt_le (by positivity)
        linarith [show ((k + 1 : ℕ) : ℝ) * C_tr * Δt ^ 2 =
          ((k + 1 : ℕ) : ℝ) * Δt * (C_tr * Δt) by ring,
          show C_tr * τ * Δt = τ * (C_tr * Δt) by ring]
      exact ((hstep_t.trans (mul_le_mul hexp_le hkt_le (by positivity)
        (Real.exp_pos _).le)).trans_eq (by ring)).trans htr_tol
    have hek1_le := heuler_ball (k + 1) hk
    have htri_r : ‖Ψ_round^[k + 1] x‖ ≤ ‖eulerStep^[k + 1] x‖ +
        ‖Ψ_round^[k + 1] x - eulerStep^[k + 1] x‖ := by
      have hadd := norm_add_le (eulerStep^[k + 1] x) (Ψ_round^[k + 1] x - eulerStep^[k + 1] x)
      simpa only [add_sub_cancel] using hadd
    linarith

private lemma heuler_bound_step {d m : ℕ}
    {g : Fin m → Vec d → Vec d} {w_tilde : Vec d → Vec d}
    {R_enl M_g1 L_g1 Δt : ℝ} (hMg1_pos : 0 < M_g1) (hLg1_pos : 0 < L_g1) (hΔt_pos : 0 < Δt)
    (hm_Mg1_Δt : (m : ℝ) * M_g1 * Δt ≤ 1 / 8)
    (hg_b : ∀ i : Fin m, ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖g i y‖ ≤ M_g1)
    (hg_lip : ∀ i : Fin m, ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖g i y - g i z‖ ≤ L_g1 * ‖y - z‖)
    (hsum_eq : ∀ z : Vec d, ((List.finRange m).map fun i ↦ Δt • g i z).sum = Δt • w_tilde z) :
    ∀ z ∈ Metric.closedBall (0 : Vec d) R_enl,
      ‖(List.finRange m).foldl (fun y i ↦ y + Δt • g i y) z - (z + Δt • w_tilde z)‖ ≤
        (m : ℝ) ^ 2 * L_g1 * M_g1 * Δt ^ 2 := by
  intro z hz
  have hfold : ∀ (l : List (Fin m)), l.length ≤ m →
      ‖l.foldl (fun y i ↦ y + Δt • g i y) z - z‖ ≤ (l.length : ℝ) * M_g1 * Δt ∧
      ‖l.foldl (fun y i ↦ y + Δt • g i y) z - (z + (l.map fun i ↦ Δt • g i z).sum)‖ ≤
        (l.length : ℝ) * ((m : ℝ) * L_g1 * M_g1 * Δt ^ 2) := by
    intro l hl; induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l i ih =>
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨ih_d, ih_e⟩ := ih (Nat.le_of_succ_le hl)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, Nat.cast_add, Nat.cast_one, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      set p := l.foldl (fun y j ↦ y + Δt • g j y) z
      have hl_m : (l.length : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hl)
      have hp_in : p ∈ Metric.closedBall (0 : Vec d) (R_enl + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        have htri : ‖p‖ ≤ ‖z‖ + ‖p - z‖ := by simpa using norm_add_le z (p - z)
        have hl_le : (l.length : ℝ) * M_g1 * Δt ≤ 1 := by
          have : (l.length : ℝ) * M_g1 * Δt ≤ (m : ℝ) * M_g1 * Δt := by gcongr
          linarith
        linarith
      have hp_in2 : p ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
        Metric.closedBall_subset_closedBall (by linarith) hp_in
      have hz2 : z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
        Metric.closedBall_subset_closedBall (by linarith) hz
      refine ⟨?_, ?_⟩
      · rw [show p + Δt • g i p - z = (p - z) + Δt • g i p by abel]
        have hgi : ‖Δt • g i p‖ ≤ M_g1 * Δt := by
          rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le]
          exact (mul_le_mul_of_nonneg_left (hg_b i p hp_in2) hΔt_pos.le).trans_eq (by ring)
        exact ((norm_add_le _ _).trans (add_le_add ih_d hgi)).trans_eq (by ring)
      · rw [show p + Δt • g i p - (z + ((l.map fun j ↦ Δt • g j z).sum + Δt • g i z)) =
            (p - (z + (l.map fun j ↦ Δt • g j z).sum)) + Δt • (g i p - g i z) by
          rw [smul_sub]; abel]
        have hdiff_i : ‖Δt • (g i p - g i z)‖ ≤ (m : ℝ) * L_g1 * M_g1 * Δt ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le]
          calc Δt * ‖g i p - g i z‖ ≤ Δt * (L_g1 * ‖p - z‖) :=
                mul_le_mul_of_nonneg_left (hg_lip i p hp_in2 z hz2) hΔt_pos.le
            _ ≤ Δt * (L_g1 * ((l.length : ℝ) * M_g1 * Δt)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ih_d hLg1_pos.le) hΔt_pos.le
            _ ≤ Δt * (L_g1 * ((m : ℝ) * M_g1 * Δt)) := by gcongr
            _ = (m : ℝ) * L_g1 * M_g1 * Δt ^ 2 := by ring
        exact ((norm_add_le _ _).trans (add_le_add ih_e hdiff_i)).trans_eq (by ring)
  have hres := (hfold (List.finRange m) (by simp)).2
  simp only [List.length_finRange, hsum_eq z] at hres
  exact hres.trans_eq (by ring)

private lemma hexact_step_bound {d : ℕ}
    {w_tilde : Vec d → Vec d} (hwt_lip : IsGloballyLipschitz w_tilde)
    {R_enl M_g1 L_g1 Δt τ : ℝ} (hMg1_pos : 0 < M_g1) (hLg1_pos : 0 < L_g1)
    (hΔt_pos : 0 < Δt) (hτ_pos : 0 < τ) (hMg1_Δt : M_g1 * Δt ≤ 1 / 8)
    (hwt_b : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖w_tilde y‖ ≤ M_g1)
    (hwt_lip_b : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖w_tilde y - w_tilde z‖ ≤ L_g1 * ‖y - z‖) :
    ∀ z ∈ Metric.closedBall (0 : Vec d) R_enl,
      ‖flowMap w_tilde hwt_lip Δt z - (z + Δt • w_tilde z)‖ ≤
        L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2 := by
  intro z hz
  have hz_n : ‖z‖ ≤ R_enl := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hR_Δt_b : R_enl + M_g1 * |Δt| + 1 ≤ R_enl + 2 := by
    rw [abs_of_nonneg hΔt_pos.le]; linarith
  have hstay_Δt : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      flowMap w_tilde hwt_lip s z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
    fun s hs ↦ norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_enl) (R := R_enl + 2)
      hwt_lip hMg1_pos.le hwt_b hz_n hR_Δt_b s (by rwa [Set.uIcc_of_le hΔt_pos.le])
  have hdisp_Δt : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      ‖flowMap w_tilde hwt_lip s z - z‖ ≤ M_g1 * s := by
    intro s hs
    rw [flowMap_eq_add_integral w_tilde hwt_lip z s, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_g1) fun u hu ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hs.1])
    rw [Set.uIoc_of_le hs.1] at hu
    exact hwt_b _ (hstay_Δt u ⟨hu.1.le, hu.2.trans hs.2⟩)
  have hint_wt : IntervalIntegrable
      (fun u : ℝ ↦ w_tilde (flowMap w_tilde hwt_lip u z)) volume 0 Δt :=
    ((hwt_lip.continuous).comp (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_flowMap w_tilde hwt_lip z u).continuousAt)).intervalIntegrable _ _
  rw [flowMap_eq_add_integral w_tilde hwt_lip z Δt, add_sub_add_left_eq_sub,
    show Δt • w_tilde z = ∫ _ in (0 : ℝ)..Δt, w_tilde z by simp,
    ← intervalIntegral.integral_sub hint_wt intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt) fun u hu ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hΔt_pos.le]; ring)
  rw [Set.uIoc_of_le hΔt_pos.le] at hu
  have hu_in : u ∈ Set.Icc (0 : ℝ) Δt := ⟨hu.1.le, hu.2⟩
  have hz2 : z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
    Metric.closedBall_subset_closedBall (by linarith) hz
  have hstay_u2 : flowMap w_tilde hwt_lip u z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
    hstay_Δt u hu_in
  exact ((hwt_lip_b _ hstay_u2 z hz2).trans
    (mul_le_mul_of_nonneg_left ((hdisp_Δt u hu_in).trans
      (mul_le_mul_of_nonneg_left hu.2 hMg1_pos.le)) hLg1_pos.le)).trans
    ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hLg1_pos.le hτ_pos.le))).trans_eq (by ring))

private lemma approx_nonneg_linComb_cutoff_flow {d : ℕ} {F : ControlFamily d}
    (hFSmooth : F.IsSmooth) {K' : Set (Vec d)} (hK' : IsCompact K')
    {R_k₀ R_enl R_big τ τ_lim δ : ℝ} (hτ_pos : 0 < τ) (hτlim_pos : 0 < τ_lim)
    (hδ : 0 < δ) (hRk₀_nn : 0 ≤ R_k₀)
    (hRk₀_sub : K' ⊆ Metric.closedBall (0 : Vec d) R_k₀)
    (hRenl_ge : R_k₀ + 1 ≤ R_enl) (hRbig_ge : R_enl + 2 ≤ R_big)
    {m : ℕ} (hm_pos : 0 < m)
    {h_vec : Fin m → Vec d → Vec d} {a : Fin m → ℝ}
    (hh_mem : ∀ i : Fin m, LieBracketClosure F (h_vec i)) (ha_nn : ∀ i : Fin m, 0 ≤ a i)
    (hRmi_big : ∀ (i : Fin m) {t' ε' : ℝ}, |t'| ≤ τ_lim → 0 < ε' →
      ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
        ‖flowMap (cutoffVec R_big (h_vec i))
          (isGloballyLipschitz_cutoffVec R_big ((hh_mem i).contDiff hFSmooth)) t' x - ψ x‖ ≤ ε')
    {w_tilde : Vec d → Vec d} (hwt_lip : IsGloballyLipschitz w_tilde)
    (hwt_def : w_tilde = fun x ↦ ∑ i : Fin m, a i • cutoffVec R_big (h_vec i) x)
    (hwt_stay : ∀ x ∈ K', ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖flowMap w_tilde hwt_lip s x‖ ≤ R_enl - 1 / 2) :
    ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K',
      ‖flowMap w_tilde hwt_lip τ x - ψ x‖ ≤ δ / 2 := by
  let f_vec : Fin m → Vec d → Vec d := fun i ↦ cutoffVec R_big (h_vec i)
  have hf_lip : ∀ i : Fin m, IsGloballyLipschitz (f_vec i) :=
    fun i ↦ isGloballyLipschitz_cutoffVec R_big ((hh_mem i).contDiff hFSmooth)
  have hex_hb : ∀ i : Fin m, ∃ M_i M1_i : ℝ, 0 ≤ M_i ∧ 0 ≤ M1_i ∧
      (∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖h_vec i y‖ ≤ M_i) ∧
      (∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖fderiv ℝ (h_vec i) y‖ ≤ M1_i) := by
    intro i
    obtain ⟨M_i, M1_i, _, hMi, hM1i, _, hb_i, hfd1_i, _⟩ :=
      exists_c2_bounds_on_ball (((hh_mem i).contDiff hFSmooth).of_le (by simp))
        (by linarith only [hRk₀_nn, hRenl_ge] : 0 ≤ R_enl + 2)
    exact ⟨M_i, M1_i, hMi, hM1i, hb_i, hfd1_i⟩
  choose M_hi M1_hi hMhi_nn hM1hi_nn hMhi_b hM1hi_b using hex_hb
  let M_h1 := ∑ i : Fin m, M_hi i
  let L_h1 := ∑ i : Fin m, M1_hi i
  have hMh1_nn : 0 ≤ M_h1 := Finset.sum_nonneg fun i _ ↦ hMhi_nn i
  have hLh1_nn : 0 ≤ L_h1 := Finset.sum_nonneg fun i _ ↦ hM1hi_nn i
  have hf_enl1_b : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ‖f_vec i y‖ ≤ M_h1 := by
    intro i y hy; dsimp only [f_vec]
    rw [cutoffVec_eq_on_closedBall R_big (h_vec i)
      (Metric.closedBall_subset_closedBall hRbig_ge hy)]
    exact (hMhi_b i y hy).trans
      (Finset.single_le_sum (fun j _ ↦ hMhi_nn j) (Finset.mem_univ i))
  have hf_enl1_lip : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
        ‖f_vec i y - f_vec i z‖ ≤ L_h1 * ‖y - z‖ := by
    intro i y hy z hz; dsimp only [f_vec]
    rw [cutoffVec_eq_on_closedBall R_big (h_vec i)
        (Metric.closedBall_subset_closedBall hRbig_ge hy),
      cutoffVec_eq_on_closedBall R_big (h_vec i)
        (Metric.closedBall_subset_closedBall hRbig_ge hz)]
    have hmvt := (convex_closedBall (0 : Vec d) (R_enl + 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w_pt _ ↦ (((hh_mem i).contDiff hFSmooth).differentiable (by decide)).differentiableAt)
      (hM1hi_b i) hz hy
    exact hmvt.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hM1hi_nn j) (Finset.mem_univ i)) (norm_nonneg _))
  let A_sum := ∑ i : Fin m, a i
  have hAsum_nn : 0 ≤ A_sum := Finset.sum_nonneg fun i _ ↦ ha_nn i
  let M_g1 := (A_sum + 1) ^ 2 * M_h1 + 1
  let L_g1 := (A_sum + 1) * L_h1 + 1
  have hMg1_pos : 0 < M_g1 := by positivity
  have hLg1_pos : 0 < L_g1 := by positivity
  have hMh1_le_Mg1 : M_h1 ≤ M_g1 := by
    have h1 : 1 ≤ (A_sum + 1) ^ 2 := one_le_pow₀ (by linarith only [hAsum_nn])
    exact (le_mul_of_one_le_left hMh1_nn h1).trans (le_add_of_nonneg_right zero_le_one)
  have hLh1_le_Lg1 : L_h1 ≤ L_g1 := by
    have h1 : 1 ≤ A_sum + 1 := by linarith only [hAsum_nn]
    exact (le_mul_of_one_le_left hLh1_nn h1).trans (le_add_of_nonneg_right zero_le_one)
  let g : Fin m → Vec d → Vec d := fun i x ↦ a i • f_vec i x
  have hAsum_sq : A_sum ≤ (A_sum + 1) ^ 2 := by nlinarith only [hAsum_nn]
  have hMh1_Asum_le : M_h1 * A_sum ≤ M_g1 :=
    ((mul_le_mul_of_nonneg_left hAsum_sq hMh1_nn).trans_eq (mul_comm _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hg_enl1_b : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ‖g i y‖ ≤ M_g1 := by
    intro i y hy; dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (ha_nn i)]
    have hai_le : a i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)
    have hmul := mul_le_mul hai_le (hf_enl1_b i y hy) (norm_nonneg _) hAsum_nn
    exact (hmul.trans_eq (mul_comm _ _)).trans hMh1_Asum_le
  have hg_enl1_lip : ∀ (i : Fin m), ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖g i y - g i z‖ ≤ L_g1 * ‖y - z‖ := by
    intro i y hy z hz; dsimp only [g]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ha_nn i)]
    have hai_le : a i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)
    have h1 : a i * ‖f_vec i y - f_vec i z‖ ≤ a i * (L_h1 * ‖y - z‖) :=
      mul_le_mul_of_nonneg_left (hf_enl1_lip i y hy z hz) (ha_nn i)
    have h2 : a i * L_h1 ≤ L_g1 :=
      (mul_le_mul_of_nonneg_right (hai_le.trans (le_add_of_nonneg_right zero_le_one))
        hLh1_nn).trans (le_add_of_nonneg_right zero_le_one)
    calc a i * ‖f_vec i y - f_vec i z‖ ≤ (a i * L_h1) * ‖y - z‖ := h1.trans_eq (by ring)
      _ ≤ L_g1 * ‖y - z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hwt_enl1_b : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2), ‖w_tilde y‖ ≤ M_g1 := by
    intro y hy; rw [hwt_def]
    have h1 : ‖∑ i : Fin m, a i • cutoffVec R_big (h_vec i) y‖ ≤ ∑ i : Fin m, a i * M_h1 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (ha_nn i)]
      exact mul_le_mul_of_nonneg_left (hf_enl1_b i y hy) (ha_nn i)
    have h2 : ∑ i : Fin m, a i * M_h1 = A_sum * M_h1 := by rw [← Finset.sum_mul]
    exact (h1.trans_eq (h2.trans (mul_comm _ _))).trans hMh1_Asum_le
  have hwt_enl1_lip : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
      ∀ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
        ‖w_tilde y - w_tilde z‖ ≤ L_g1 * ‖y - z‖ := by
    intro y hy z hz; rw [hwt_def, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    have h1 : ‖∑ i : Fin m, a i • (cutoffVec R_big (h_vec i) y - cutoffVec R_big (h_vec i) z)‖ ≤
        ∑ i : Fin m, a i * (L_h1 * ‖y - z‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (ha_nn i)]
      exact mul_le_mul_of_nonneg_left (hf_enl1_lip i y hy z hz) (ha_nn i)
    have h2 : ∑ i : Fin m, a i * (L_h1 * ‖y - z‖) = (A_sum * L_h1) * ‖y - z‖ := by
      rw [← Finset.sum_mul]; ring
    have h3 : A_sum * L_h1 ≤ L_g1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hLh1_nn).trans
        (le_add_of_nonneg_right zero_le_one)
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  let C_eul := L_g1 * M_g1 * Real.exp (L_g1 * τ) + (m : ℝ) ^ 2 * L_g1 * M_g1 + 1
  let C_tr := (m : ℝ) * L_g1 * M_g1 * Real.exp (L_g1 * τ) *
    Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) + 1
  let η_tol := min (δ / 8) (1 / 8)
  have hη_pos : 0 < η_tol := by positivity
  let B_n := max (A_sum * τ / τ_lim) (max (8 * (m : ℝ) * M_g1 * τ)
    (max (8 * M_h1 * A_sum * τ)
      (max (Real.exp (L_g1 * τ) * C_eul * τ ^ 2 / η_tol)
        (Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ ^ 2 / η_tol)))) + 1
  obtain ⟨N_n, hNn⟩ := exists_nat_gt B_n
  let n := max N_n 1
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_gt_B : B_n < (n : ℝ) := hNn.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  let Δt := τ / (n : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hτ_pos hn_rpos
  have hnΔt : (n : ℝ) * Δt = τ := mul_div_cancel₀ τ hn_rpos.ne'
  have hΔt_le_τ : Δt ≤ τ := div_le_self hτ_pos.le (Nat.one_le_cast.mpr hn_pos)
  have hBn_sub_le : max (A_sum * τ / τ_lim) (max (8 * (m : ℝ) * M_g1 * τ)
      (max (8 * M_h1 * A_sum * τ)
        (max (Real.exp (L_g1 * τ) * C_eul * τ ^ 2 / η_tol)
          (Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ ^ 2 / η_tol)))) ≤ (n : ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans hn_gt_B.le
  have h1_Asum : A_sum * τ / τ_lim ≤ (n : ℝ) :=
    (le_max_left _ _).trans hBn_sub_le
  have h1_mg1 : 8 * (m : ℝ) * M_g1 * τ ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hBn_sub_le)
  have h1_mh1 : 8 * M_h1 * A_sum * τ ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hBn_sub_le))
  have h1_eul : Real.exp (L_g1 * τ) * C_eul * τ ^ 2 / η_tol ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hBn_sub_le)))
  have h1_tr : Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ ^ 2 / η_tol ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hBn_sub_le)))
  have hai_Δt_le1 : ∀ i : Fin m, a i * Δt ≤ τ_lim := by
    intro i
    have hai_le : a i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)
    refine (mul_le_mul_of_nonneg_right hai_le hΔt_pos.le).trans ?_
    rw [show A_sum * Δt = (A_sum * τ) / (n : ℝ) by dsimp [Δt]; ring, div_le_iff₀ hn_rpos]
    exact ((div_le_iff₀ hτlim_pos).mp h1_Asum).trans_eq (mul_comm _ _)
  have hstep_disp : ∀ i : Fin m, M_h1 * (a i * Δt) ≤ 1 / 8 := by
    intro i
    have hai_le : a i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hai_le hΔt_pos.le) hMh1_nn).trans ?_
    rw [show M_h1 * (A_sum * Δt) = (M_h1 * A_sum * τ) / (n : ℝ) by dsimp [Δt]; ring,
      div_le_div_iff₀ hn_rpos (by norm_num : (0 : ℝ) < 8)]
    linarith only [h1_mh1]
  have hm_Mg1_Δt : (m : ℝ) * M_g1 * Δt ≤ 1 / 8 := by
    rw [show (m : ℝ) * M_g1 * Δt = ((m : ℝ) * M_g1 * τ) / (n : ℝ) by dsimp [Δt]; ring,
      div_le_div_iff₀ hn_rpos (by norm_num : (0 : ℝ) < 8)]
    linarith only [h1_mg1]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
  have hMg1_Δt : M_g1 * Δt ≤ 1 / 8 := by
    have h1 : M_g1 * Δt ≤ (m : ℝ) * M_g1 * Δt := by
      have hpos : 0 ≤ M_g1 * Δt := mul_nonneg hMg1_pos.le hΔt_pos.le
      calc M_g1 * Δt = 1 * (M_g1 * Δt) := (one_mul _).symm
        _ ≤ (m : ℝ) * (M_g1 * Δt) := mul_le_mul_of_nonneg_right hm_ge1 hpos
        _ = (m : ℝ) * M_g1 * Δt := by ring
    exact h1.trans hm_Mg1_Δt
  have heul_tol : Real.exp (L_g1 * τ) * C_eul * τ * Δt ≤ η_tol := by
    rw [div_le_iff₀ hη_pos] at h1_eul
    rw [show Real.exp (L_g1 * τ) * C_eul * τ * Δt =
      (Real.exp (L_g1 * τ) * C_eul * τ ^ 2) / (n : ℝ) by dsimp [Δt]; ring,
      div_le_iff₀ hn_rpos]
    exact h1_eul.trans_eq (mul_comm _ _)
  have htr_tol : Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ * Δt ≤ η_tol := by
    rw [div_le_iff₀ hη_pos] at h1_tr
    rw [show Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ * Δt =
      (Real.exp ((m : ℝ) * L_g1 * (A_sum * τ)) * C_tr * τ ^ 2) / (n : ℝ) by dsimp [Δt]; ring,
      div_le_iff₀ hn_rpos]
    exact h1_tr.trans_eq (mul_comm _ _)
  let roundList : List (Vec d → Vec d) :=
    (List.finRange m).reverse.map fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt)
  let Ψ_round : Vec d → Vec d := composeList roundList
  have hΨ_round_eq : ∀ z : Vec d,
      Ψ_round z = (List.finRange m).foldl
        (fun y i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt) y) z :=
    fun z ↦ composeList_reverse_map (List.finRange m)
      (fun i y ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt) y) z
  have hsubstep_stay : ∀ (i : Fin m) (z : Vec d),
      z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) →
      ∀ s₃ ∈ Set.uIcc 0 (a i * Δt),
        flowMap (f_vec i) (hf_lip i) s₃ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) := by
    intro i z hz s₃ hs₃
    have hz_n : ‖z‖ ≤ R_enl + 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hai_nn : 0 ≤ a i * Δt := mul_nonneg (ha_nn i) hΔt_pos.le
    exact norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_enl + 1 / 2) (R := R_enl + 2)
      (hf_lip i) hMh1_nn (hf_enl1_b i) hz_n
      (by rw [abs_of_nonneg hai_nn]; linarith only [hstep_disp i]) s₃ hs₃
  have hsubstep_bound : ∀ (i : Fin m) (z : Vec d),
      z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) →
      ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) z - z‖ ≤ M_h1 * (a i * Δt) ∧
      ‖flowMap (f_vec i) (hf_lip i) (a i * Δt) z - (z + Δt • g i z)‖ ≤
        L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2 := by
    intro i z hz
    have hai_nn : 0 ≤ a i * Δt := mul_nonneg (ha_nn i) hΔt_pos.le
    have hstay_i : ∀ s₃ ∈ Set.Icc (0 : ℝ) (a i * Δt),
        flowMap (f_vec i) (hf_lip i) s₃ z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
      fun s₃ hs₃ ↦ hsubstep_stay i z hz s₃ (by rwa [Set.uIcc_of_le hai_nn])
    have hdisp_i : ∀ s₃ ∈ Set.Icc (0 : ℝ) (a i * Δt),
        ‖flowMap (f_vec i) (hf_lip i) s₃ z - z‖ ≤ M_h1 * s₃ := by
      intro s₃ hs₃
      rw [flowMap_eq_add_integral (f_vec i) (hf_lip i) z s₃, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_h1) fun u hu ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_nonneg hs₃.1])
      rw [Set.uIoc_of_le hs₃.1] at hu
      exact hf_enl1_b i _ (hstay_i u ⟨hu.1.le, hu.2.trans hs₃.2⟩)
    refine ⟨hdisp_i (a i * Δt) ⟨hai_nn, le_rfl⟩, ?_⟩
    have hint_i : IntervalIntegrable
        (fun u : ℝ ↦ f_vec i (flowMap (f_vec i) (hf_lip i) u z)) volume 0 (a i * Δt) :=
      ((hf_lip i).continuous.comp (continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_flowMap (f_vec i) (hf_lip i) z u).continuousAt)).intervalIntegrable _ _
    have hsmul_eq : Δt • g i z = (a i * Δt) • f_vec i z := by
      dsimp only [g]; rw [smul_smul]; ring_nf
    rw [flowMap_eq_add_integral (f_vec i) (hf_lip i) z (a i * Δt), add_sub_add_left_eq_sub,
      hsmul_eq, show (a i * Δt) • f_vec i z = ∫ _ in (0 : ℝ)..(a i * Δt), f_vec i z by simp,
      ← intervalIntegral.integral_sub hint_i intervalIntegrable_const]
    have hai_le : a i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L_g1 * M_h1 * Real.exp (L_g1 * τ) * (a i * Δt)) fun u hu ↦ ?_).trans (by
        rw [sub_zero, abs_of_nonneg hai_nn]
        have hai_sq : a i ^ 2 ≤ (A_sum + 1) ^ 2 := by
          nlinarith only [ha_nn i, hai_le, hAsum_nn]
        have hsq : M_h1 * (a i * Δt) * (a i * Δt) ≤ M_g1 * Δt ^ 2 := by
          have h1 : a i ^ 2 * M_h1 ≤ M_g1 :=
            (mul_le_mul_of_nonneg_right hai_sq hMh1_nn).trans (le_add_of_nonneg_right zero_le_one)
          calc M_h1 * (a i * Δt) * (a i * Δt) = (a i ^ 2 * M_h1) * Δt ^ 2 := by ring
            _ ≤ M_g1 * Δt ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Δt)
        have hpos_c : 0 ≤ L_g1 * Real.exp (L_g1 * τ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq hpos_c
        calc L_g1 * M_h1 * Real.exp (L_g1 * τ) * (a i * Δt) * (a i * Δt)
            = L_g1 * Real.exp (L_g1 * τ) * (M_h1 * (a i * Δt) * (a i * Δt)) := by ring
          _ ≤ L_g1 * Real.exp (L_g1 * τ) * (M_g1 * Δt ^ 2) := hmul
          _ = L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2 := by ring)
    rw [Set.uIoc_of_le hai_nn] at hu
    have hu_in : u ∈ Set.Icc (0 : ℝ) (a i * Δt) := ⟨hu.1.le, hu.2⟩
    have hz1 : z ∈ Metric.closedBall (0 : Vec d) (R_enl + 2) :=
      Metric.closedBall_subset_closedBall (by norm_num) hz
    have hlip_u := hf_enl1_lip i _ (hstay_i u hu_in) z hz1
    have hd_u : ‖flowMap (f_vec i) (hf_lip i) u z - z‖ ≤ M_h1 * (a i * Δt) :=
      (hdisp_i u hu_in).trans (mul_le_mul_of_nonneg_left hu.2 hMh1_nn)
    exact ((hlip_u.trans (mul_le_mul hLh1_le_Lg1 hd_u (norm_nonneg _) hLg1_pos.le)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg hLg1_pos.le hτ_pos.le)))).trans_eq (by ring)
  let eulerStep : Vec d → Vec d := fun z ↦
    (List.finRange m).foldl (fun y i ↦ y + Δt • g i y) z
  have heuler_bound : ∀ z ∈ Metric.closedBall (0 : Vec d) R_enl,
      ‖eulerStep z - (z + Δt • w_tilde z)‖ ≤ (m : ℝ) ^ 2 * L_g1 * M_g1 * Δt ^ 2 :=
    heuler_bound_step hMg1_pos hLg1_pos hΔt_pos hm_Mg1_Δt hg_enl1_b hg_enl1_lip fun z ↦ by
      rw [← Fin.sum_univ_def, hwt_def]; dsimp only [g]; rw [Finset.smul_sum]
  have hexact_step : ∀ z ∈ Metric.closedBall (0 : Vec d) R_enl,
      ‖flowMap w_tilde hwt_lip Δt z - (z + Δt • w_tilde z)‖ ≤
        L_g1 * M_g1 * Real.exp (L_g1 * τ) * Δt ^ 2 :=
    hexact_step_bound hwt_lip hMg1_pos hLg1_pos hΔt_pos hτ_pos hMg1_Δt hwt_enl1_b hwt_enl1_lip
  have hCeul_diff : (m : ℝ) ^ 2 * L_g1 * M_g1 ≤
      C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ) := by
    have heq : C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ) = (m : ℝ) ^ 2 * L_g1 * M_g1 := by
      dsimp only [C_eul]; ring
    exact heq.ge
  have hCeul_sum : L_g1 * M_g1 * Real.exp (L_g1 * τ) +
      (C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ)) ≤ C_eul := by
    have heq : L_g1 * M_g1 * Real.exp (L_g1 * τ) +
        (C_eul - 1 - L_g1 * M_g1 * Real.exp (L_g1 * τ)) = C_eul - 1 := by ring
    rw [heq]; exact sub_le_self C_eul zero_le_one
  have heuler_iter : ∀ (x : Vec d), x ∈ K' → ∀ k ≤ n,
      ‖flowMap w_tilde hwt_lip ((k : ℝ) * Δt) x - eulerStep^[k] x‖ ≤
        Real.exp ((k : ℝ) * L_g1 * Δt) * ((k : ℝ) * C_eul * Δt ^ 2) ∧
      ‖eulerStep^[k] x‖ ≤ R_enl - 1 / 4 := fun x hx ↦
    eulerIter_approx_step hwt_lip hLg1_pos hMg1_pos hΔt_pos
      hCeul_sum hwt_enl1_b hwt_enl1_lip hexact_step
      (fun z hz ↦ (heuler_bound z hz).trans (mul_le_mul_of_nonneg_right hCeul_diff (sq_nonneg Δt)))
      hMg1_Δt (heul_tol.trans (min_le_right _ _)) hRk₀_sub hRenl_ge hwt_stay hnΔt hx
  have hstep_disp_Mg1 : ∀ i : Fin m, M_h1 * (a i * Δt) ≤ M_g1 * Δt := fun i ↦ by
    have hai_le : a i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)
    calc M_h1 * (a i * Δt) = (M_h1 * a i) * Δt := by ring
      _ ≤ (M_h1 * A_sum) * Δt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hai_le hMh1_nn) hΔt_pos.le
      _ ≤ M_g1 * Δt := mul_le_mul_of_nonneg_right hMh1_Asum_le hΔt_pos.le
  have htrotter_iter : ∀ (x : Vec d), x ∈ K' → ∀ k ≤ n,
      ‖Ψ_round^[k] x - eulerStep^[k] x‖ ≤
        Real.exp ((k : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt))) *
          ((k : ℝ) * C_tr * Δt ^ 2) ∧
      ‖Ψ_round^[k] x‖ ≤ R_enl := fun x hx ↦
    trotterIter_approx_step hf_lip ha_nn hMh1_nn hMg1_pos hLg1_pos hAsum_nn
      hΔt_pos hΔt_le_τ hLh1_le_Lg1
      (fun i ↦ Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i))
      hstep_disp_Mg1 hm_Mg1_Δt (le_add_of_nonneg_right zero_le_one)
      (htr_tol.trans (min_le_right _ _))
      hΨ_round_eq (fun _ ↦ rfl) hf_enl1_lip hg_enl1_b hsubstep_stay hsubstep_bound
      hRk₀_sub hRenl_ge hnΔt hx (fun k hk ↦ (heuler_iter x hx k hk).2)
  let steps_trotter : List (Vec d → Vec d) := (List.replicate n roundList).flatten
  have hsteps_eq : ∀ x : Vec d, composeList steps_trotter x = Ψ_round^[n] x :=
    fun x ↦ composeList_flatten_replicate n roundList x
  have hsublist_disp : ∀ (l' : List (Fin m)), l'.length ≤ m → ∀ y₀ : Vec d, ‖y₀‖ ≤ R_enl →
      ‖composeList (l'.map fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt)) y₀ - y₀‖ ≤
        1 / 8 := by
    intro l' hl' y₀ hy₀
    have hlen_disp : (l'.length : ℝ) * (M_g1 * Δt) ≤ 1 / 8 := by
      have h1 : (l'.length : ℝ) * (M_g1 * Δt) ≤ (m : ℝ) * M_g1 * Δt := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl')
          (mul_nonneg hMg1_pos.le hΔt_pos.le)
      exact h1.trans hm_Mg1_Δt
    have haux : ∀ (l : List (Fin m)), (l.length : ℝ) * (M_g1 * Δt) ≤ 1 / 8 →
        ‖composeList (l.map fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt)) y₀ - y₀‖ ≤
          (l.length : ℝ) * (M_g1 * Δt) := by
      intro l; induction l with
      | nil => simp
      | cons j tl ih =>
        intro hlt
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlt
        have htl_lt : (tl.length : ℝ) * (M_g1 * Δt) ≤ 1 / 8 := by
          have hpos : 0 ≤ M_g1 * Δt := mul_nonneg hMg1_pos.le hΔt_pos.le
          have h1 : (tl.length : ℝ) * (M_g1 * Δt) ≤ ((tl.length : ℝ) + 1) * (M_g1 * Δt) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos
          exact h1.trans hlt
        simp only [List.map_cons, composeList_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one]
        set z := composeList (tl.map fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt)) y₀
        have hz_in : z ∈ Metric.closedBall (0 : Vec d) (R_enl + 1 / 2) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖z‖ ≤ ‖y₀‖ + ‖z - y₀‖ := by simpa using norm_add_le y₀ (z - y₀)
          linarith only [htri, hy₀, ih htl_lt, htl_lt]
        rw [show flowMap (f_vec j) (hf_lip j) (a j * Δt) z - y₀ =
            (flowMap (f_vec j) (hf_lip j) (a j * Δt) z - z) + (z - y₀) by abel]
        exact ((norm_add_le _ _).trans
          (add_le_add (((hsubstep_bound j z hz_in).1).trans (hstep_disp_Mg1 j))
            (ih htl_lt))).trans_eq (by ring)
    exact (haux l' hlen_disp).trans hlen_disp
  have hmap_split : ∀ (l : List (Fin m)) (pre_r suf_r : List (Vec d → Vec d))
      (φ : Vec d → Vec d),
      l.map (fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt)) = pre_r ++ φ :: suf_r →
      ∃ l' : List (Fin m), l'.length ≤ l.length ∧
        suf_r = l'.map (fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt)) := by
    intro l; induction l with
    | nil => intro pre_r _ _ h; cases pre_r <;> simp at h
    | cons j tl ih =>
      intro pre_r suf_r φ h
      cases pre_r with
      | nil =>
        simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨tl, by simp, rfl⟩
      | cons p₀ pre' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
        rcases h with ⟨_, htl⟩
        obtain ⟨l', hlen, rfl⟩ := ih pre' suf_r φ htl
        exact ⟨l', Nat.le_succ_of_le hlen, rfl⟩
  obtain ⟨ψ_tr, hψtr_mem, hψtr_err⟩ := approx_composeList_on_ball steps_trotter (R_enl + 2)
    (fun φ hφ ↦ by
      rw [List.mem_flatten] at hφ; obtain ⟨l, hl_rep, hφ_l⟩ := hφ
      rw [List.mem_replicate] at hl_rep; rcases hl_rep with ⟨_, rfl⟩
      rw [List.mem_map] at hφ_l; obtain ⟨i, _, rfl⟩ := hφ_l
      obtain ⟨Ki, hKi⟩ := isGloballyLipschitz_iff.mp (hf_lip i)
      exact ⟨(lipschitzWith_flowMap (hf_lip i) hKi (a i * Δt)).continuous,
        fun K₁ _ hK₁sub δ₁ hδ₁ ↦ by
          obtain ⟨ψ, hψF, hψ⟩ := hRmi_big i
            (by rw [abs_of_nonneg (mul_nonneg (ha_nn i) hΔt_pos.le)]; exact hai_Δt_le1 i) hδ₁
          exact ⟨ψ, hψF, fun y hy ↦ hψ y (Metric.ball_subset_closedBall (hK₁sub hy))⟩⟩)
    hK'
    (fun pre suf φ hsplit x hx ↦ by
      obtain ⟨k_idx, pre_r, suf_r, hk_lt, hr_eq, rfl⟩ :=
        split_flatten_replicate n roundList pre suf φ hsplit
      rw [composeList_append, composeList_flatten_replicate]
      have hy₀ := (htrotter_iter x hx (n - k_idx - 1) (by omega)).2
      obtain ⟨l', hl', rfl⟩ := hmap_split (List.finRange m).reverse pre_r suf_r φ hr_eq
      simp only [List.length_reverse, List.length_finRange] at hl'
      have hd := hsublist_disp l' hl' _ hy₀
      rw [Metric.mem_ball, dist_zero_right]
      have htri := norm_add_le (Ψ_round^[n - k_idx - 1] x)
        (composeList (l'.map fun i ↦ flowMap (f_vec i) (hf_lip i) (a i * Δt))
          (Ψ_round^[n - k_idx - 1] x) - Ψ_round^[n - k_idx - 1] x)
      rw [add_sub_cancel] at htri
      exact (htri.trans (add_le_add hy₀ hd)).trans_lt
        (add_lt_add_right (by norm_num : (1 / 8 : ℝ) < 2) R_enl))
    (ε := δ / 4) (by positivity)
  refine ⟨ψ_tr, hψtr_mem, fun x hx ↦ ?_⟩
  have h1 : ‖flowMap w_tilde hwt_lip τ x - eulerStep^[n] x‖ ≤ δ / 8 := by
    have he := (heuler_iter x hx n le_rfl).1
    rw [hnΔt, show (n : ℝ) * L_g1 * Δt = L_g1 * ((n : ℝ) * Δt) by ring, hnΔt,
      show (n : ℝ) * C_eul * Δt ^ 2 = C_eul * ((n : ℝ) * Δt) * Δt by ring, hnΔt,
      ← mul_assoc, ← mul_assoc] at he
    exact he.trans (heul_tol.trans (min_le_left _ _))
  have h2 : ‖Ψ_round^[n] x - eulerStep^[n] x‖ ≤ δ / 8 := by
    have ht := (htrotter_iter x hx n le_rfl).1
    rw [show (n : ℝ) * ((m : ℝ) * L_g1 * (A_sum * Δt)) =
        (m : ℝ) * L_g1 * (A_sum * ((n : ℝ) * Δt)) by ring,
      show (n : ℝ) * C_tr * Δt ^ 2 = C_tr * ((n : ℝ) * Δt) * Δt by ring,
      hnΔt, ← mul_assoc, ← mul_assoc] at ht
    exact ht.trans (htr_tol.trans (min_le_left _ _))
  have h3 : ‖Ψ_round^[n] x - ψ_tr x‖ ≤ δ / 4 := by
    rw [← hsteps_eq x]; exact hψtr_err x hx
  have htri1 : ‖flowMap w_tilde hwt_lip τ x - Ψ_round^[n] x‖ ≤
      ‖flowMap w_tilde hwt_lip τ x - eulerStep^[n] x‖ +
      ‖Ψ_round^[n] x - eulerStep^[n] x‖ := by
    rw [norm_sub_rev (Ψ_round^[n] x) (eulerStep^[n] x),
      ← sub_add_sub_cancel (flowMap w_tilde hwt_lip τ x) (eulerStep^[n] x) (Ψ_round^[n] x)]
    exact norm_add_le _ _
  have htri2 : ‖flowMap w_tilde hwt_lip τ x - ψ_tr x‖ ≤
      ‖flowMap w_tilde hwt_lip τ x - Ψ_round^[n] x‖ + ‖Ψ_round^[n] x - ψ_tr x‖ := by
    rw [← sub_add_sub_cancel (flowMap w_tilde hwt_lip τ x) (Ψ_round^[n] x) (ψ_tr x)]
    exact norm_add_le _ _
  linarith only [h1, h2, h3, htri1, htri2]

private lemma approx_cutoff_flow_in_G {d : ℕ} {F : ControlFamily d}
    (hFSmooth : F.IsSmooth) (hFLip : F.IsLipschitz) (hFSymm : F.IsSymmetric)
    (hLie_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ h ∈ lieGeneratedSubmodule F, ∀ x ∈ K, ‖g x - h x‖ ≤ δ)
    (w : Vec d → Vec d) (hw : IsGloballyLipschitz w) {τ : ℝ} (hτ : 0 ≤ τ)
    (K' : Set (Vec d)) (hK' : IsCompact K') (δ : ℝ) (hδ : 0 < δ) :
    ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖flowMap w hw τ x - ψ x‖ ≤ δ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · refine ⟨id, id_mem_flowHypothesisSpace F, fun x _ ↦ ?_⟩
    simp [flowMap_zero, hδ.le]
  obtain ⟨Lw_nn, hLw_nn⟩ := isGloballyLipschitz_iff.mp hw
  have hLw_lip : LipschitzWith Lw_nn w := by simpa using hLw_nn
  obtain ⟨R_k₀₀, hRk₀₀⟩ := hK'.isBounded.subset_closedBall (0 : Vec d)
  let R_k₀ := max R_k₀₀ 1
  have hRk₀_nn : 0 ≤ R_k₀ := le_max_of_le_right zero_le_one
  have hRk₀_sub : K' ⊆ Metric.closedBall (0 : Vec d) R_k₀ :=
    hRk₀₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Mw₀, hMw₀⟩ := (isCompact_closedBall (0 : Vec d) R_k₀).exists_bound_of_continuousOn
    hw.continuous.norm.continuousOn
  let M_w := max Mw₀ 0
  have hMw_b : ∀ x ∈ Metric.closedBall (0 : Vec d) R_k₀, ‖w x‖ ≤ M_w := by
    intro x hx; have h := hMw₀ x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_left _ _)
  let exp_Lτ := Real.exp ((Lw_nn : ℝ) * τ)
  let R_enl := R_k₀ + (M_w + 1) * τ * exp_Lτ + 3
  have hRenl_ge : R_k₀ + 1 ≤ R_enl := by
    dsimp [R_enl, exp_Lτ]; linarith [mul_nonneg (by positivity : 0 ≤ M_w + 1)
      (mul_nonneg hτ_pos.le (Real.exp_pos ((Lw_nn : ℝ) * τ)).le)]
  let δ_ode := min (1 / (τ * exp_Lτ + 1)) ((δ / 2) / (τ * exp_Lτ + 1))
  have hδ_ode_pos : 0 < δ_ode := by positivity
  obtain ⟨g_tilde, hg_mem, hg_close⟩ := hLie_dense (Metric.closedBall (0 : Vec d) R_enl)
    (isCompact_closedBall (0 : Vec d) R_enl) w hw.continuous.continuousOn (δ_ode / 2)
    (half_pos hδ_ode_pos)
  let S_lie : ControlFamily d := { u | LieBracketClosure F u }
  have hS_symm : S_lie.IsSymmetric := by
    rw [ControlFamily.isSymmetric_iff]; intro u hu; exact hu.neg hFSymm
  have hg_mem' : g_tilde ∈ Submodule.span ℝ S_lie := by
    rwa [lieGeneratedSubmodule_def] at hg_mem
  obtain ⟨m, h_vec, a, hh_mem, ha_nn, hg_eq⟩ := exists_nonneg_linComb_of_mem_span hS_symm hg_mem'
  have h_per_i : ∀ i : Fin m, ∃ (R_mi τ_step : ℝ),
      R_enl + 4 ≤ R_mi ∧ 0 < τ_step ∧
      ∀ (R_b : ℝ), R_mi ≤ R_b → ∀ {t' ε' : ℝ}, |t'| ≤ τ_step → 0 < ε' →
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ Metric.closedBall (0 : Vec d) (R_enl + 2),
          ‖flowMap (cutoffVec R_b (h_vec i))
            (isGloballyLipschitz_cutoffVec R_b ((hh_mem i).contDiff hFSmooth)) t' x - ψ x‖ ≤
            ε' := by
    intro i
    obtain ⟨M_h4, _, _, hMh4_nn, _, _, hh4_b, _, _⟩ :=
      exists_c2_bounds_on_ball (((hh_mem i).contDiff hFSmooth).of_le (by simp))
        (by linarith : 0 ≤ R_enl + 4)
    obtain ⟨R_mi, τ_mi, _, hRmi_ge, hτmi_pos, hRmi_approx⟩ :=
      (approxCutoffFlowable_iff.mp
        (approx_flowMap_cutoff_of_lieBracketClosure hFSmooth hFLip hFSymm (hh_mem i)))
        (R_enl + 4) (by linarith)
    let τ_step := min τ_mi (1 / (2 * M_h4 + 2))
    have hτstep_pos : 0 < τ_step := by positivity
    refine ⟨R_mi, τ_step, hRmi_ge, hτstep_pos, fun R_b hRb {t' ε'} ht' hε' ↦ ?_⟩
    let f_mi := cutoffVec R_mi (h_vec i)
    let f_b := cutoffVec R_b (h_vec i)
    have hfmi_lip : IsGloballyLipschitz f_mi :=
      isGloballyLipschitz_cutoffVec R_mi ((hh_mem i).contDiff hFSmooth)
    have hfb_lip : IsGloballyLipschitz f_b :=
      isGloballyLipschitz_cutoffVec R_b ((hh_mem i).contDiff hFSmooth)
    have hfmi_b : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 4), ‖f_mi y‖ ≤ M_h4 := by
      intro y hy
      dsimp only [f_mi]
      rw [cutoffVec_eq_on_closedBall R_mi (h_vec i)
        (Metric.closedBall_subset_closedBall hRmi_ge hy)]
      exact hh4_b y hy
    have heq_fb_fmi : ∀ y ∈ Metric.closedBall (0 : Vec d) (R_enl + 4), f_mi y = f_b y := by
      intro y hy
      dsimp only [f_mi, f_b]
      rw [cutoffVec_eq_on_closedBall R_mi (h_vec i)
          (Metric.closedBall_subset_closedBall hRmi_ge hy),
        cutoffVec_eq_on_closedBall R_b (h_vec i)
          (Metric.closedBall_subset_closedBall (hRmi_ge.trans hRb) hy)]
    have hMh4_t' : M_h4 * |t'| ≤ 1 / 2 := by
      have ht'_le : |t'| ≤ 1 / (2 * M_h4 + 2) := ht'.trans (min_le_right _ _)
      have h1 : M_h4 * |t'| ≤ M_h4 * (1 / (2 * M_h4 + 2)) :=
        mul_le_mul_of_nonneg_left ht'_le hMh4_nn
      have h2 : M_h4 * (1 / (2 * M_h4 + 2)) ≤ 1 / 2 := by
        rw [mul_one_div,
          div_le_div_iff₀ (by linarith : 0 < 2 * M_h4 + 2) (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact h1.trans h2
    obtain ⟨ψ, hψF, hψ⟩ := hRmi_approx (t := t') (ht'.trans (min_le_left _ _)) hε'
    refine ⟨ψ, hψF, fun x hx ↦ ?_⟩
    have hx_n : ‖x‖ ≤ R_enl + 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hstay := norm_flowMap_le_of_norm_bound_on_ball (R₀ := R_enl + 2) (R := R_enl + 4)
      hfmi_lip hMh4_nn hfmi_b hx_n (by linarith [hMh4_t'])
    have hfl_eq : flowMap f_mi hfmi_lip t' x = flowMap f_b hfb_lip t' x :=
      (flowMap_eq_of_eqOn_closedBall hfmi_lip hfb_lip heq_fb_fmi hstay).symm
    rw [← hfl_eq]
    exact hψ x (Metric.closedBall_subset_closedBall (by linarith) hx)
  choose R_mi τ_step hRmi_ge hτstep_pos hRmi_step using h_per_i
  let R_sup := if hm : m = 0 then (0 : ℝ) else Finset.sup' Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩) R_mi
  have hRsup_ge : ∀ i : Fin m, R_mi i ≤ R_sup := by
    intro i; have hm : m ≠ 0 := Fin.pos i |>.ne'
    simp only [R_sup, hm, dite_false]; exact Finset.le_sup' R_mi (Finset.mem_univ i)
  let R_big := max (R_enl + 4) R_sup
  let w_tilde : Vec d → Vec d := fun x ↦ ∑ i : Fin m, a i • cutoffVec R_big (h_vec i) x
  have hwt_lip : IsGloballyLipschitz w_tilde :=
    isGloballyLipschitz_sum_fin (fun i x ↦ a i • cutoffVec R_big (h_vec i) x) fun i ↦ by
      obtain ⟨Ki, hKi⟩ := isGloballyLipschitz_iff.mp
        (isGloballyLipschitz_cutoffVec R_big ((hh_mem i).contDiff hFSmooth))
      refine isGloballyLipschitz_iff.mpr
        ⟨(a i).toNNReal * Ki, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (ha_nn i),
        NNReal.coe_mul, Real.coe_toNNReal _ (ha_nn i), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using hKi.dist_le_mul x y) (ha_nn i)
  have hwt_eq_gt : ∀ y ∈ Metric.closedBall (0 : Vec d) R_big, w_tilde y = g_tilde y := by
    intro y hy; dsimp only [w_tilde]; rw [hg_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [cutoffVec_eq_on_closedBall R_big (h_vec i) hy]
  have hw_stay : ∀ x ∈ K', ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖flowMap w hw s x‖ ≤ R_enl - 2 := by
    intro x hx s hs
    have hx_k : x ∈ Metric.closedBall (0 : Vec d) R_k₀ := hRk₀_sub hx
    have hx_n : ‖x‖ ≤ R_k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_k
    let ψ : ℝ → Vec d := fun u ↦ flowMap w hw u x - x
    have hcont_ψ : ContinuousOn ψ (Set.Icc 0 τ) :=
      ((continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_flowMap w hw x u).continuousAt).sub continuous_const).continuousOn
    have hderiv_ψ : ∀ u ∈ Set.Ico (0 : ℝ) τ,
        HasDerivWithinAt ψ (w (flowMap w hw u x)) (Set.Ici u) u := fun u _ ↦
      ((hasDerivAt_flowMap w hw x u).sub_const x).hasDerivWithinAt
    have hbound_ψ : ∀ u ∈ Set.Ico (0 : ℝ) τ, ‖w (flowMap w hw u x)‖ ≤
        (Lw_nn : ℝ) * ‖ψ u‖ + M_w := by
      intro u _
      have h1 := hLw_lip.dist_le_mul (flowMap w hw u x) x
      rw [dist_eq_norm, dist_eq_norm] at h1
      rw [← sub_add_cancel (w (flowMap w hw u x)) (w x)]
      exact (norm_add_le _ _).trans (add_le_add h1 (hMw_b x hx_k))
    have hψ0 : ‖ψ 0‖ ≤ 0 := by simp [ψ]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont_ψ hderiv_ψ hψ0 hbound_ψ s hs
    rw [sub_zero] at hgr
    have hdisp : ‖flowMap w hw s x - x‖ ≤ M_w * τ * exp_Lτ :=
      (hgr.trans (gronwallBound_zero_le_mul_exp (V := M_w) (NNReal.coe_nonneg Lw_nn)
        (le_max_right _ _))).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (NNReal.coe_nonneg Lw_nn)))
          (Real.exp_pos ((Lw_nn : ℝ) * s)).le (mul_nonneg (le_max_right _ _) hτ_pos.le))
    have htri : ‖flowMap w hw s x‖ ≤ ‖x‖ + ‖flowMap w hw s x - x‖ := by
      simpa using norm_add_le x (flowMap w hw s x - x)
    have hmw_le : M_w * τ * exp_Lτ ≤ (M_w + 1) * τ * exp_Lτ := by gcongr; linarith
    dsimp [R_enl]; linarith
  have hgron_diff : ∀ (x : Vec d) (r : ℝ), r ∈ Set.Icc (0 : ℝ) τ →
      (∀ u ∈ Set.Ico (0 : ℝ) r,
        ‖w (flowMap w_tilde hwt_lip u x) - w_tilde (flowMap w_tilde hwt_lip u x)‖ ≤ δ_ode) →
      ∀ s ∈ Set.Icc (0 : ℝ) r,
        ‖flowMap w hw s x - flowMap w_tilde hwt_lip s x‖ ≤ δ_ode * τ * exp_Lτ := by
    intro x r hr hclose_u s hs
    let e : ℝ → Vec d := fun u ↦ flowMap w hw u x - flowMap w_tilde hwt_lip u x
    have hcont_e : ContinuousOn e (Set.Icc 0 r) :=
      ((continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_flowMap w hw x u).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun u ↦
          (hasDerivAt_flowMap w_tilde hwt_lip x u).continuousAt)).continuousOn
    have hderiv_e : ∀ u ∈ Set.Ico (0 : ℝ) r,
        HasDerivWithinAt e (w (flowMap w hw u x) - w_tilde (flowMap w_tilde hwt_lip u x))
          (Set.Ici u) u := fun u _ ↦
      ((hasDerivAt_flowMap w hw x u).sub
        (hasDerivAt_flowMap w_tilde hwt_lip x u)).hasDerivWithinAt
    have hbound_e : ∀ u ∈ Set.Ico (0 : ℝ) r,
        ‖w (flowMap w hw u x) - w_tilde (flowMap w_tilde hwt_lip u x)‖ ≤
          (Lw_nn : ℝ) * ‖e u‖ + δ_ode := by
      intro u hu
      have h1 := hLw_lip.dist_le_mul (flowMap w hw u x) (flowMap w_tilde hwt_lip u x)
      rw [dist_eq_norm, dist_eq_norm] at h1
      rw [← sub_add_sub_cancel (w (flowMap w hw u x)) (w (flowMap w_tilde hwt_lip u x))
        (w_tilde (flowMap w_tilde hwt_lip u x))]
      exact (norm_add_le _ _).trans (add_le_add h1 (hclose_u u hu))
    have he0 : ‖e 0‖ ≤ 0 := by simp [e]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont_e hderiv_e he0 hbound_e s hs
    rw [sub_zero] at hgr
    exact (hgr.trans (gronwallBound_zero_le_mul_exp (V := δ_ode) (NNReal.coe_nonneg Lw_nn)
      hδ_ode_pos.le)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hs.2.trans hr.2) hδ_ode_pos.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hr.2)
          (NNReal.coe_nonneg Lw_nn)))
        (Real.exp_pos ((Lw_nn : ℝ) * s)).le (mul_nonneg hδ_ode_pos.le hτ_pos.le))
  have hδ_ode_prod : δ_ode * τ * exp_Lτ ≤ min 1 (δ / 2) := by
    have h1 : δ_ode * (τ * exp_Lτ + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have h2 : δ_ode * (τ * exp_Lτ + 1) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have h3 : δ_ode * τ * exp_Lτ ≤ δ_ode * (τ * exp_Lτ + 1) := by nlinarith
    exact le_min (h3.trans h1) (h3.trans h2)
  have hwt_stay_and_close : ∀ x ∈ K', ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖flowMap w_tilde hwt_lip s x‖ ≤ R_enl - 1 / 2 ∧
      ‖flowMap w hw s x - flowMap w_tilde hwt_lip s x‖ ≤ δ / 2 := by
    intro x hx
    have hx_n : ‖x‖ ≤ R_k₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hRk₀_sub hx
    have hcont : Continuous (fun u : ℝ ↦ ‖flowMap w_tilde hwt_lip u x‖) :=
      (continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_flowMap w_tilde hwt_lip x u).continuousAt).norm
    let T_b := R_enl - 1 / 2
    let E_set : Set ℝ := { u ∈ Set.Icc (0 : ℝ) τ | T_b ≤ ‖flowMap w_tilde hwt_lip u x‖ }
    have hstay_tb : ∀ u ∈ Set.Icc (0 : ℝ) τ, ‖flowMap w_tilde hwt_lip u x‖ ≤ T_b := by
      intro u hu; by_contra hgt; push Not at hgt
      have hE_closed : IsClosed E_set := isClosed_Icc.inter (isClosed_le continuous_const hcont)
      let u₀ := sInf E_set
      have hu₀_in : u₀ ∈ E_set := hE_closed.csInf_mem ⟨u, ⟨hu, hgt.le⟩⟩ ⟨0, fun _ hq ↦ hq.1.1⟩
      have hu₀_pos : 0 < u₀ := by
        refine lt_of_le_of_ne hu₀_in.1.1 fun h0 ↦ ?_
        have h0' := hu₀_in.2; rw [← h0, flowMap_zero] at h0'; dsimp [T_b] at h0'; linarith
      have hioo : Set.Ioo (0 : ℝ) u₀ ⊆
          { r : ℝ | ‖flowMap w_tilde hwt_lip r x‖ ≤ T_b } := by
        intro r hr; by_contra hr_gt
        have hr_gt' : T_b < ‖flowMap w_tilde hwt_lip r x‖ := lt_of_not_ge hr_gt
        exact not_lt.mpr (csInf_le (s := E_set) ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hr.1.le, hr.2.le.trans hu₀_in.1.2⟩, hr_gt'.le⟩) hr.2
      have hicc : Set.Icc (0 : ℝ) u₀ ⊆
          { r : ℝ | ‖flowMap w_tilde hwt_lip r x‖ ≤ T_b } := by
        rw [← closure_Ioo hu₀_pos.ne]
        exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hioo
      have hdiff_u₀ := hgron_diff x u₀ hu₀_in.1 (fun r hr ↦ by
        have hr_ball : flowMap w_tilde hwt_lip r x ∈ Metric.closedBall (0 : Vec d) R_enl := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hle := hicc ⟨hr.1, hr.2.le⟩; dsimp [T_b] at hle; linarith
        rw [hwt_eq_gt _ (Metric.closedBall_subset_closedBall
          (by dsimp [R_big]; linarith [le_max_left (R_enl + 4) R_sup]) hr_ball)]
        exact (hg_close _ hr_ball).trans (half_le_self hδ_ode_pos.le)) u₀ ⟨hu₀_in.1.1, le_rfl⟩
      have htri : ‖flowMap w_tilde hwt_lip u₀ x‖ ≤
          ‖flowMap w hw u₀ x‖ + ‖flowMap w hw u₀ x - flowMap w_tilde hwt_lip u₀ x‖ := by
        rw [norm_sub_rev (flowMap w hw u₀ x)]
        simpa using norm_add_le (flowMap w hw u₀ x)
          (flowMap w_tilde hwt_lip u₀ x - flowMap w hw u₀ x)
      have hw_u₀ := hw_stay x hx u₀ hu₀_in.1
      have h1_le := hdiff_u₀.trans (hδ_ode_prod.trans (min_le_left _ _))
      have h0' := hu₀_in.2; dsimp [T_b] at h0'; linarith
    intro s hs
    refine ⟨hstay_tb s hs, (hgron_diff x τ ⟨hτ_pos.le, le_rfl⟩ (fun r hr ↦ by
      have hr_ball : flowMap w_tilde hwt_lip r x ∈ Metric.closedBall (0 : Vec d) R_enl := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle := hstay_tb r ⟨hr.1, hr.2.le⟩; dsimp [T_b] at hle; linarith
      rw [hwt_eq_gt _ (Metric.closedBall_subset_closedBall
        (by dsimp [R_big]; linarith [le_max_left (R_enl + 4) R_sup]) hr_ball)]
      exact (hg_close _ hr_ball).trans (half_le_self hδ_ode_pos.le)) s hs).trans
        (hδ_ode_prod.trans (min_le_right _ _))⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨id, id_mem_flowHypothesisSpace F, fun x hx ↦ ?_⟩
    have h0 : w_tilde = fun _ ↦ 0 := by ext y; simp [w_tilde]
    have hfl0 : ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (w_tilde ((fun _ : ℝ ↦ x) u)) u :=
      fun u ↦ by simpa [h0] using hasDerivAt_const u x
    have hid_eq : flowMap w_tilde hwt_lip τ x = x :=
      (eq_flowMap_of_hasDerivAt hwt_lip hfl0 τ).symm
    have hcl := (hwt_stay_and_close x hx τ ⟨hτ_pos.le, le_rfl⟩).2
    rw [hid_eq] at hcl; exact hcl.trans (by linarith)
  · have h_univ_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
    let τ_lim := Finset.inf' Finset.univ h_univ_ne τ_step
    have hτlim_pos : 0 < τ_lim := (Finset.lt_inf'_iff h_univ_ne).mpr fun i _ ↦ hτstep_pos i
    have hτlim_le : ∀ i : Fin m, τ_lim ≤ τ_step i :=
      fun i ↦ Finset.inf'_le τ_step (Finset.mem_univ i)
    obtain ⟨ψ_tr, hψtr_mem, hψtr_err⟩ := approx_nonneg_linComb_cutoff_flow hFSmooth hK'
      hτ_pos hτlim_pos hδ hRk₀_nn hRk₀_sub hRenl_ge
      (by dsimp [R_big]; linarith [le_max_left (R_enl + 4) R_sup]) hm_pos hh_mem ha_nn
      (fun i {t' ε'} ht' hε' ↦ hRmi_step i R_big ((hRsup_ge i).trans (le_max_right _ _))
        (ht'.trans (hτlim_le i)) hε')
      hwt_lip rfl (fun x hx s hs ↦ (hwt_stay_and_close x hx s hs).1)
    refine ⟨ψ_tr, hψtr_mem, fun x hx ↦ ?_⟩
    have h1 := (hwt_stay_and_close x hx τ ⟨hτ_pos.le, le_rfl⟩).2
    have h2 := hψtr_err x hx
    rw [← sub_add_sub_cancel (flowMap w hw τ x) (flowMap w_tilde hwt_lip τ x) (ψ_tr x)]
    exact (norm_add_le _ _).trans (by linarith)

/-- **Corollary 1** (`root.tex:888-891`): if a control family
$\mathcal{F}$ is smooth, symmetric, and globally Lipschitz and $\mathrm{Lie}(\mathcal{F})$ is dense
in $C(\mathcal{K}, \mathbb{R}^d)$ for every compact $\mathcal{K} \subset \mathbb{R}^d$, then
$\mathcal{H}(\mathcal{F})$ has the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_of_dense_lie {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {F : ControlFamily d} (hFSmooth : F.IsSmooth)
    (hFLip : F.IsLipschitz) (hFSymm : F.IsSymmetric)
    (hLie_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ h ∈ lieGeneratedSubmodule F, ∀ x ∈ K, ‖g x - h x‖ ≤ δ) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace F) := by
  let G : ControlFamily d :=
    { w : Vec d → Vec d | ∃ (R : ℝ) (h : Vec d → Vec d),
      h ∈ lieGeneratedSubmodule F ∧ w = cutoffVec R h }
  have hLie_smooth : ∀ h ∈ lieGeneratedSubmodule F, ContDiff ℝ ∞ h := by
    intro h hh
    rw [lieGeneratedSubmodule_def] at hh
    induction hh using Submodule.span_induction with
    | mem g hg => exact hg.contDiff hFSmooth
    | zero => exact contDiff_const
    | add g₁ g₂ _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | smul c g _ ih => exact contDiff_const.smul ih
  have hGLip : G.IsLipschitz := by
    rw [ControlFamily.isLipschitz_iff]
    rintro w ⟨R, h, hh, rfl⟩
    exact isGloballyLipschitz_cutoffVec R (hLie_smooth h hh)
  have hG_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ w ∈ G, ∀ x ∈ K, ‖g x - w x‖ ≤ δ := by
    intro K hK g hg δ hδ
    obtain ⟨h, hh, hclose⟩ := hLie_dense K hK g hg δ hδ
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Vec d)
    refine ⟨cutoffVec R h, ⟨R, h, hh, rfl⟩, fun x hx ↦ ?_⟩
    rw [cutoffVec_eq_on_closedBall R h (hR hx)]
    exact hclose x hx
  have hGUAP := hasCUAP_flowHypothesisSpace_of_dense hn hΩ hGLip hG_dense
  rw [hasCUAP_iff_euclid] at hGUAP ⊢
  intro Φ hΦ ε hε
  obtain ⟨hG, hhG_mem, hhG_err⟩ := hGUAP Φ hΦ (ε / 2) (half_pos hε)
  obtain ⟨steps_G, hsteps_G, hhG_eq⟩ := mem_flowHypothesisSpace_exists_composeList hhG_mem
  obtain ⟨ψ_final, hψfinal_mem, hψfinal_err⟩ := approx_composeList_in_flowHypothesisSpace steps_G
    (fun φ hφ ↦ by
      obtain ⟨w, _, hwLip, τ, hτ, rfl⟩ := hsteps_G φ hφ
      obtain ⟨Kw, hKw⟩ := isGloballyLipschitz_iff.mp hwLip
      exact ⟨(lipschitzWith_flowMap hwLip hKw τ).continuous,
        fun K' hK' δ hδ ↦ approx_cutoff_flow_in_G hFSmooth hFLip hFSymm hLie_dense
          w hwLip hτ K' hK' δ hδ⟩)
    hΩ (half_pos hε)
  refine ⟨ψ_final, hψfinal_mem, fun x hx ↦ ?_⟩
  rw [← sub_add_sub_cancel (Φ x) (hG x) (ψ_final x)]
  have h1 := norm_add_le (Φ x - hG x) (hG x - ψ_final x)
  have h2 := hhG_err x hx
  have h3 : ‖hG x - ψ_final x‖ ≤ ε / 2 := by rw [hhG_eq]; exact hψfinal_err x hx
  linarith

end Papers.arxiv_2312_12903
