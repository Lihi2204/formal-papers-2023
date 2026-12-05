module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuaiyu Zhou, Yiheng Wei, Jinde Cao, Yang
   Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time
   optimization", arXiv:2310.18915, https://arxiv.org/abs/2310.18915. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18915.SingleStage

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Trajectory Existence for Single-Stage PTZGS (`SS-PTZGS`)

This module proves global forward existence (`exists_ssPTZGSTrajectory`) for the single-stage
prescribed-time zero-gradient-sum (`SS-PTZGS`) algorithm (`\eqref{al2}`) of Zhou, Wei, Cao, and
Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time optimization"
(`arXiv:2310.18915v1`), under standard Lean axioms.

## Main declarations

- `exists_ssPTZGSTrajectory`: global existence of a trajectory `IsSSPTZGSTrajectory A f p x₀ x`
  for arbitrary initial states `x₀` under `IsConnectedUndirectedGraph` and
  `LocalObjectiveAssumptions`, via the autonomous coupled gradient/sliding ODE in log-scaled
  time `u = log ϱ₁(t)`.
- `exists_ssPTZGS_convergent_trajectory`: end-to-end single-stage prescribed-time global
  optimization theorem combining trajectory existence, prescribed-time convergence within `T₁`,
  and global optimality of `globalMinimizer f`.

## Source correspondence

- Subsection III-D (`\eqref{al2}`): `exists_ssPTZGSTrajectory`,
  `exists_ssPTZGS_convergent_trajectory`.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section GlobalExistence

variable {V : Type*} {n : ℕ} [Fintype V]

private lemma ss_bregmanSlidingLyapunov_hasDerivAt {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : SSPTZGSParams) (q : ℝ)
    {x y : ℝ → V → EuclideanSpace ℝ (Fin n)} {x' y' : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt x (x' u) (Ici 0) u)
    (hy : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' u) (Ici 0) u)
    (hode_x : ∀ u ∈ Ici (0 : ℝ), ∀ i : V,
      x' u i = hessianInv (f i) (x u i)
        (p.κ₁ • (-(p.κ₂ • (p.c • y u i + gradient (f i) (x u i))) -
          p.c • weightedVecLap A (x u) i)))
    (hode_y : ∀ u ∈ Ici (0 : ℝ), ∀ i : V,
      y' u i = p.κ₁ • weightedVecLap A (x u) i)
    {u : ℝ} (hu : u ∈ Ici (0 : ℝ)) :
    let s : ℝ → V → EuclideanSpace ℝ (Fin n) := fun r i ↦ p.c • y r i + gradient (f i) (x r i)
    HasDerivWithinAt
      (fun r ↦ (q / 2) * ∑ i : V, ‖s r i‖ ^ 2 + bregmanSum f (globalMinimizer f) (x r))
      (-(p.κ₁) *
        (p.c * ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ +
          p.κ₂ * ∑ i : V, ⟪s u i, x u i - globalMinimizer f⟫_ℝ +
          q * p.κ₂ * ∑ i : V, ‖s u i‖ ^ 2))
      (Ici u) u := by
  intro s
  have hxi : ∀ i : V, HasDerivWithinAt (fun r ↦ x r i) (x' u i) (Ici u) u := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
      i).hasFDerivAt.comp_hasDerivWithinAt u (hx u hu)).mono (Ici_subset_Ici.mpr hu)
  have hyi : ∀ i : V, HasDerivWithinAt (fun r ↦ y r i) (y' u i) (Ici u) u := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
      i).hasFDerivAt.comp_hasDerivWithinAt u (hy u hu)).mono (Ici_subset_Ici.mpr hu)
  have hsi : ∀ i : V,
      HasDerivWithinAt (fun r ↦ s r i) (-(p.κ₁ * p.κ₂) • s u i) (Ici u) u := fun i ↦ by
    have hgrad : HasDerivWithinAt (fun r ↦ gradient (f i) (x r i))
        (TauCeti.hessianOperator (f i) (x u i) (x' u i)) (Ici u) u :=
      ((hf.contDiff i).contDiffAt (x := x u i)).hasFDerivAt_gradient.comp_hasDerivWithinAt_of_eq
        u (hxi i) rfl
    have hcancel : TauCeti.hessianOperator (f i) (x u i) (x' u i) =
        p.κ₁ • (-(p.κ₂ • s u i) - p.c • weightedVecLap A (x u) i) := by
      rw [hode_x u hu i]
      exact hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x u i)) _
    refine (((hyi i).const_smul p.c).add hgrad).congr_deriv ?_
    rw [hode_y u hu i, hcancel, smul_sub, smul_neg, smul_smul, smul_smul]
    ext k
    simp only [s, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hs_norm : ∀ i : V, HasDerivWithinAt (fun r ↦ ‖s r i‖ ^ 2)
      (-(2 * (p.κ₁ * p.κ₂)) * ‖s u i‖ ^ 2) (Ici u) u := fun i ↦ by
    have hi := (hsi i).inner ℝ (hsi i)
    refine (by simpa only [real_inner_self_eq_norm_sq] using hi :
      HasDerivWithinAt (fun r ↦ ‖s r i‖ ^ 2)
        (⟪s u i, -(p.κ₁ * p.κ₂) • s u i⟫_ℝ + ⟪-(p.κ₁ * p.κ₂) • s u i, s u i⟫_ℝ)
        (Ici u) u).congr_deriv ?_
    rw [real_inner_comm (s u i), real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hS_deriv : HasDerivWithinAt (fun r ↦ (q / 2) * ∑ i : V, ‖s r i‖ ^ 2)
      (-p.κ₁ * (q * p.κ₂ * ∑ i : V, ‖s u i‖ ^ 2)) (Ici u) u := by
    refine ((HasDerivWithinAt.fun_sum fun i _ ↦ hs_norm i).const_mul (q / 2)).congr_deriv ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hB_deriv : HasDerivWithinAt (fun r ↦ bregmanSum f (globalMinimizer f) (x r))
      (-p.κ₁ * (p.c * ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ +
        p.κ₂ * ∑ i : V, ⟪s u i, x u i - globalMinimizer f⟫_ℝ)) (Ici u) u := by
    refine (hasDerivWithinAt_bregmanSum hf (globalMinimizer f) hxi).congr_deriv ?_
    have hcancel : ∀ i : V, TauCeti.hessianOperator (f i) (x u i) (x' u i) =
        p.κ₁ • (-(p.κ₂ • s u i) - p.c • weightedVecLap A (x u) i) := fun i ↦ by
      rw [hode_x u hu i]
      exact hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x u i)) _
    have hlap_eq : ∑ i : V, ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ =
        -∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
      calc ∑ i : V, ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ
            = ∑ i : V, ⟪globalMinimizer f, weightedVecLap A (x u) i⟫_ℝ -
                ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
              simp_rw [inner_sub_right, Finset.sum_sub_distrib,
                real_inner_comm (weightedVecLap A (x u) _) (globalMinimizer f),
                real_inner_comm (weightedVecLap A (x u) _) (x u _)]
        _ = ⟪globalMinimizer f, ∑ i : V, weightedVecLap A (x u) i⟫_ℝ -
                ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by rw [← inner_sum]
        _ = -∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
              rw [sum_weightedVecLap_eq_zero hG.isWeightBalanced, inner_zero_right, zero_sub]
    have hs_eq : ∑ i : V, ⟪s u i, globalMinimizer f - x u i⟫_ℝ =
        -∑ i : V, ⟪s u i, x u i - globalMinimizer f⟫_ℝ := by
      simp_rw [← neg_sub (x u _) (globalMinimizer f), inner_neg_right, Finset.sum_neg_distrib]
    simp_rw [hcancel, real_inner_smul_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
    calc ∑ i : V, -(p.κ₁ * (-(p.κ₂ * ⟪s u i, globalMinimizer f - x u i⟫_ℝ) -
            p.c * ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ))
          = -(p.κ₁ * ∑ i : V, (-(p.κ₂ * ⟪s u i, globalMinimizer f - x u i⟫_ℝ) -
              p.c * ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ)) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      _ = -(p.κ₁ * (-(p.κ₂ * ∑ i : V, ⟪s u i, globalMinimizer f - x u i⟫_ℝ) -
              p.c * ∑ i : V, ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      _ = -p.κ₁ * (p.c * ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ +
              p.κ₂ * ∑ i : V, ⟪s u i, x u i - globalMinimizer f⟫_ℝ) := by
            rw [hs_eq, hlap_eq]; ring
  refine (hS_deriv.add hB_deriv).congr_deriv ?_
  ring

private lemma ss_continuousOn_bregmanSum {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (hf : LocalObjectiveAssumptions f γ ψ Γ)
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} (hx : ContinuousOn x s)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun u ↦ bregmanSum f xStar (x u)) s := by
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  have hxi : ContinuousOn (fun u ↦ x u i) s := (continuousOn_pi.mp hx) i
  have hfi : ContinuousOn (fun u ↦ f i (x u i)) s :=
    ((hf.contDiff i).continuous).comp_continuousOn hxi
  have hgi : ContinuousOn (fun u ↦ gradient (f i) (x u i)) s :=
    ((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn hxi
  exact (continuousOn_const.sub hfi).sub (hgi.inner (continuousOn_const.sub hxi))

private lemma ss_autonomous_decay {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : SSPTZGSParams)
    {z_au y_au : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (hz_cont : ContinuousOn z_au (Ici 0)) (hy_cont : ContinuousOn y_au (Ici 0))
    (hx_cont : ContinuousOn (fun u i ↦ invGradient (f i) (z_au u i)) (Ici 0))
    (hz_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z_au
      (fun i ↦ p.κ₁ • (-(p.κ₂ • (p.c • y_au u i + z_au u i)) -
        p.c • weightedVecLap A (fun j ↦ invGradient (f j) (z_au u j)) i)) (Ici 0) u)
    (hy_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt y_au
      (fun i ↦ p.κ₁ • weightedVecLap A (fun j ↦ invGradient (f j) (z_au u j)) i) (Ici 0) u)
    (hy_sum0 : ∀ u ∈ Ici (0 : ℝ), ∑ i : V, y_au u i = 0) :
    ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
      (∀ u ∈ Ici (0 : ℝ), ∀ i : V,
        ‖invGradient (f i) (z_au u i) - globalMinimizer f‖ ≤ C * Real.exp (-α * u)) ∧
      (∀ i : V, Tendsto (fun u ↦ p.c • y_au u i + z_au u i) atTop (𝓝 0)) := by
  classical
  have : Nonempty V := hG.nonempty
  let x_au : ℝ → V → EuclideanSpace ℝ (Fin n) := fun u i ↦ invGradient (f i) (z_au u i)
  let s_au : ℝ → V → EuclideanSpace ℝ (Fin n) := fun u i ↦ p.c • y_au u i + z_au u i
  have hz_eq : ∀ u i, gradient (f i) (x_au u i) = z_au u i := fun u i ↦
    gradient_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i) (z_au u i)
  have hs_eq_grad : ∀ u i, s_au u i = p.c • y_au u i + gradient (f i) (x_au u i) := fun u i ↦ by
    simp [s_au, hz_eq]
  have hx_ode : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt x_au
      (fun i ↦ hessianInv (f i) (x_au u i) (p.κ₁ • (-(p.κ₂ • (p.c • y_au u i + z_au u i)) -
        p.c • weightedVecLap A (x_au u) i))) (Ici 0) u := fun u hu ↦ by
    rw [hasDerivWithinAt_pi]
    intro i
    have hfd := hasFDerivAt_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)
      (z_au u i)
    have hzi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
      i).hasFDerivAt.comp_hasDerivWithinAt u (hz_deriv u hu)
    exact hfd.comp_hasDerivWithinAt u hzi
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ i : V, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf.gamma_pos i
  have hs_cont_sq : ContinuousOn (fun u ↦ ∑ i : V, ‖s_au u i‖ ^ 2) (Ici 0) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hyi : ContinuousOn (fun u ↦ y_au u i) (Ici 0) := (continuousOn_pi.mp hy_cont) i
    have hzi : ContinuousOn (fun u ↦ z_au u i) (Ici 0) := (continuousOn_pi.mp hz_cont) i
    have hsi : ContinuousOn (fun u ↦ p.c • y_au u i + z_au u i) (Ici 0) :=
      ((continuousOn_const (c := p.c)).smul hyi).add hzi
    exact (hsi.norm).pow 2
  have hbreg_cont : ContinuousOn (fun u ↦ bregmanSum f (globalMinimizer f) (x_au u)) (Ici 0) :=
    ss_continuousOn_bregmanSum hf hx_cont (globalMinimizer f)
  have hdrift : ∃ q σ_S : ℝ, 0 < q ∧ 0 < σ_S ∧ ∀ r ∈ Ici (0 : ℝ),
      σ_S * ((q / 2) * ∑ i : V, ‖s_au r i‖ ^ 2 + bregmanSum f (globalMinimizer f) (x_au r)) ≤
        p.c * ∑ i : V, ⟪x_au r i, weightedVecLap A (x_au r) i⟫_ℝ +
          p.κ₂ * ∑ i : V, ⟪s_au r i, x_au r i - globalMinimizer f⟫_ℝ +
          q * p.κ₂ * ∑ i : V, ‖s_au r i‖ ^ 2 := by
    by_cases hsub : Subsingleton V
    · obtain ⟨q, σ₁, hq, hσ₁, hbd⟩ := ssPTZGS_drift_bound_subsingleton hG hf p
      refine ⟨q, σ₁, hq, hσ₁, fun r hr ↦ hbd (x_au r) (s_au r) fun j ↦ ?_⟩
      have hsum := hy_sum0 r hr
      have hsub_eq : ∑ k : V, y_au r k = ∑ _k : V, y_au r j :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Subsingleton.elim k j]
      rw [hsub_eq, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V)] at hsum
      have hc_ne : (Fintype.card V : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hG.nonempty).ne'
      have hy0 : y_au r j = 0 := (smul_eq_zero.mp hsum).resolve_left hc_ne
      rw [hs_eq_grad, hy0, smul_zero, zero_add]
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨q, σ_S, hq, hσ_S, hbd⟩ := ssPTZGS_drift_bound_nontrivial hG hf p
      refine ⟨q, σ_S, hq, hσ_S, fun r hr ↦ hbd (x_au r) (s_au r) ?_⟩
      simp_rw [hs_eq_grad, Finset.sum_add_distrib, ← Finset.smul_sum,
        hy_sum0 r hr, smul_zero, zero_add]
  have hex_V : ∃ q α : ℝ, 0 < q ∧ 0 < α ∧
      (∀ u ∈ Ici (0 : ℝ),
        (q / 2) * ∑ i : V, ‖s_au u i‖ ^ 2 + bregmanSum f (globalMinimizer f) (x_au u) ≤
          ((q / 2) * ∑ i : V, ‖s_au 0 i‖ ^ 2 + bregmanSum f (globalMinimizer f) (x_au 0)) *
            Real.exp (-α * u)) := by
    obtain ⟨q, σ_S, hq_pos, hσ_S, hcore_all⟩ := hdrift
    let α : ℝ := p.κ₁ * σ_S
    have hα : 0 < α := mul_pos p.hκ₁ hσ_S
    refine ⟨q, α, hq_pos, hα, fun u hu ↦ ?_⟩
    let V_u : ℝ → ℝ := fun r ↦
      (q / 2) * ∑ i : V, ‖s_au r i‖ ^ 2 + bregmanSum f (globalMinimizer f) (x_au r)
    let V_u' : ℝ → ℝ := fun r ↦
      -(p.κ₁) * (p.c * ∑ i : V, ⟪x_au r i, weightedVecLap A (x_au r) i⟫_ℝ +
        p.κ₂ * ∑ i : V, ⟪s_au r i, x_au r i - globalMinimizer f⟫_ℝ +
        q * p.κ₂ * ∑ i : V, ‖s_au r i‖ ^ 2)
    have hV_cont : ContinuousOn V_u (Ici 0) :=
      (continuousOn_const.mul hs_cont_sq).add hbreg_cont
    have hV_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt V_u (V_u' r) (Ici r) r := fun r hr ↦ by
      have hraw := ss_bregmanSlidingLyapunov_hasDerivAt hG hf p q hx_ode hy_deriv
        (fun u _ i ↦ by rw [hz_eq]) (fun _ _ _ ↦ rfl) hr
      dsimp only at hraw
      simpa only [V_u, V_u', hs_eq_grad, neg_mul] using hraw
    have hV_le : ∀ r ∈ Ici (0 : ℝ), V_u' r ≤ -α * V_u r := fun r hr ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hcore_all r hr) p.hκ₁.le
      have hneg := neg_le_neg hmul
      calc V_u' r = -(p.κ₁ * (p.c * ∑ i : V, ⟪x_au r i, weightedVecLap A (x_au r) i⟫_ℝ +
            p.κ₂ * ∑ i : V, ⟪s_au r i, x_au r i - globalMinimizer f⟫_ℝ +
            q * p.κ₂ * ∑ i : V, ‖s_au r i‖ ^ 2)) := by ring
        _ ≤ -(p.κ₁ * (σ_S * V_u r)) := hneg
        _ = -α * V_u r := by dsimp [α]; ring
    simpa [V_u] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le hu
  obtain ⟨q, α, hq, hα, hdecay⟩ := hex_V
  let V₀ : ℝ := (q / 2) * ∑ i : V, ‖s_au 0 i‖ ^ 2 + bregmanSum f (globalMinimizer f) (x_au 0)
  have hV₀_nn : 0 ≤ V₀ := add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (bregmanSum_nonneg hf _ _)
  refine ⟨α / 2, Real.sqrt ((2 / γ_min) * V₀), half_pos hα, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro u hu i
    have hlow := bregmanSum_ge hf hγ_min (globalMinimizer f) (x_au u)
    have hsingle : ‖x_au u i - globalMinimizer f‖ ^ 2 ≤
        ∑ j : V, ‖x_au u j - globalMinimizer f‖ ^ 2 :=
      Finset.single_le_sum (fun (j : V) _ ↦ sq_nonneg ‖x_au u j - globalMinimizer f‖)
        (Finset.mem_univ i)
    have hlow' : (γ_min / 2) * ‖x_au u i - globalMinimizer f‖ ^ 2 ≤
        bregmanSum f (globalMinimizer f) (x_au u) :=
      (mul_le_mul_of_nonneg_left hsingle (div_nonneg hγ_pos.le zero_le_two)).trans hlow
    have hS_nn : 0 ≤ (q / 2) * ∑ j : V, ‖s_au u j‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq_le : ‖x_au u i - globalMinimizer f‖ ^ 2 ≤
        ((2 / γ_min) * V₀) * Real.exp (-(α * u)) := by
      calc ‖x_au u i - globalMinimizer f‖ ^ 2
            = (2 / γ_min) * ((γ_min / 2) * ‖x_au u i - globalMinimizer f‖ ^ 2) := by
              field_simp [hγ_pos.ne']
        _ ≤ (2 / γ_min) * ((q / 2) * ∑ j : V, ‖s_au u j‖ ^ 2 +
              bregmanSum f (globalMinimizer f) (x_au u)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (2 / γ_min) * (V₀ * Real.exp (-α * u)) :=
            mul_le_mul_of_nonneg_left (hdecay u hu) (by positivity)
        _ = ((2 / γ_min) * V₀) * Real.exp (-(α * u)) := by ring_nf
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
    have hexp_sqrt : Real.sqrt (Real.exp (-(α * u))) = Real.exp (-(α / 2 * u)) := by
      rw [show -(α * u) = ((2 : ℕ) : ℝ) * (-(α / 2 * u)) by norm_num; ring,
        Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le]
    simpa [hexp_sqrt] using hsqrt
  · intro i
    have hs_le : ∀ u ∈ Ici (0 : ℝ), ‖s_au u i‖ ^ 2 ≤
        (2 / q) * (V₀ * Real.exp (-α * u)) := fun u hu ↦ by
      have hsingle : ‖s_au u i‖ ^ 2 ≤ ∑ j : V, ‖s_au u j‖ ^ 2 :=
        Finset.single_le_sum (fun (j : V) _ ↦ sq_nonneg ‖s_au u j‖) (Finset.mem_univ i)
      have hS_le : (q / 2) * ‖s_au u i‖ ^ 2 ≤
          (q / 2) * ∑ j : V, ‖s_au u j‖ ^ 2 + bregmanSum f (globalMinimizer f) (x_au u) := by
        have hb_nn := bregmanSum_nonneg hf (globalMinimizer f) (x_au u)
        nlinarith [mul_le_mul_of_nonneg_left hsingle (by positivity : 0 ≤ q / 2)]
      calc ‖s_au u i‖ ^ 2 = (2 / q) * ((q / 2) * ‖s_au u i‖ ^ 2) := by field_simp [hq.ne']
        _ ≤ (2 / q) * (V₀ * Real.exp (-α * u)) :=
            mul_le_mul_of_nonneg_left (hS_le.trans (hdecay u hu)) (by positivity)
    have hexp : Tendsto (fun u ↦ (2 / q) * (V₀ * Real.exp (-α * u))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u ↦ Real.exp (-α * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa using (h0.const_mul V₀).const_mul (2 / q)
    have hsq_tend : Tendsto (fun u ↦ ‖s_au u i‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.mono (Ici_mem_atTop 0) hs_le)
    have hnorm_tend : Tendsto (fun u ↦ ‖s_au u i‖) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun u ↦ Real.sqrt (‖s_au u i‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun u ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend

/-- Global existence of an SS-PTZGS trajectory for arbitrary initial states
`x₀ : V → EuclideanSpace ℝ (Fin n)` on any connected undirected weighted graph. -/
theorem exists_ssPTZGSTrajectory {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : SSPTZGSParams)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → V → EuclideanSpace ℝ (Fin n), IsSSPTZGSTrajectory A f p x₀ x := by
  classical
  have : Nonempty V := hG.nonempty
  let invG : (V → EuclideanSpace ℝ (Fin n)) → (V → EuclideanSpace ℝ (Fin n)) :=
    fun z i ↦ invGradient (f i) (z i)
  let F : ℝ → ((V → EuclideanSpace ℝ (Fin n)) × (V → EuclideanSpace ℝ (Fin n))) →
      ((V → EuclideanSpace ℝ (Fin n)) × (V → EuclideanSpace ℝ (Fin n))) :=
    fun _ zy ↦
      let z := zy.1
      let y := zy.2
      let x := invG z
      (fun i ↦ p.κ₁ • (-(p.κ₂ • (p.c • y i + z i)) - p.c • weightedVecLap A x i),
       fun i ↦ p.κ₁ • weightedVecLap A x i)
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ i : V, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf.gamma_pos i
  let A_sum : ℝ := ∑ i : V, ∑ j : V, |A i j|
  have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let L₁ : ℝ := p.κ₁ * (p.κ₂ * (p.c + 1) + p.c * (2 * A_sum) * γ_min⁻¹)
  let L₂ : ℝ := p.κ₁ * (2 * A_sum) * γ_min⁻¹
  let L : ℝ := max L₁ L₂
  have hL_nn : 0 ≤ L := by
    have h1 := p.hκ₁; have h2 := p.hκ₂; have h3 := p.hc
    positivity
  have hinvG_lip : ∀ u v : V → EuclideanSpace ℝ (Fin n), ∀ i : V,
      ‖invG u i - invG v i‖ ≤ γ_min⁻¹ * ‖u - v‖ := fun u v i ↦ by
    have h1 := norm_invGradient_sub_le (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)
      (u i) (v i)
    have hinv_le : (γ i)⁻¹ ≤ γ_min⁻¹ := inv_anti₀ hγ_pos (hγ_min i)
    have hnorm_le : ‖u i - v i‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
    calc ‖invG u i - invG v i‖
          ≤ (γ i)⁻¹ * ‖u i - v i‖ := h1
      _ ≤ γ_min⁻¹ * ‖u - v‖ :=
            mul_le_mul hinv_le hnorm_le (norm_nonneg _) (inv_nonneg.mpr hγ_pos.le)
  have hlap_lip : ∀ u v : V → EuclideanSpace ℝ (Fin n), ∀ i : V,
      ‖weightedVecLap A (invG u) i - weightedVecLap A (invG v) i‖ ≤
        (2 * A_sum) * γ_min⁻¹ * ‖u - v‖ := fun u v i ↦ by
    simp only [weightedVecLap_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j : V,
        ‖A i j • (invG u i - invG u j) - A i j • (invG v i - invG v j)‖ ≤
          |A i j| * (2 * (γ_min⁻¹ * ‖u - v‖)) := fun j ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsplit : (invG u i - invG u j) - (invG v i - invG v j) =
          (invG u i - invG v i) - (invG u j - invG v j) := by abel
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith [hinvG_lip u v i, hinvG_lip u v j])
    calc ∑ j : V, ‖A i j • (invG u i - invG u j) - A i j • (invG v i - invG v j)‖
          ≤ ∑ j : V, |A i j| * (2 * (γ_min⁻¹ * ‖u - v‖)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : V, |A i j|) * (2 * (γ_min⁻¹ * ‖u - v‖)) := by rw [← Finset.sum_mul]
      _ ≤ A_sum * (2 * (γ_min⁻¹ * ‖u - v‖)) := by
          gcongr
          exact Finset.single_le_sum
            (fun k _ ↦ Finset.sum_nonneg fun (j : V) _ ↦ abs_nonneg (A k j)) (Finset.mem_univ i)
      _ = (2 * A_sum) * γ_min⁻¹ * ‖u - v‖ := by ring
  have hF_lip : ∀ u ∈ Ici (0 : ℝ),
      ∀ p₁ p₂ : (V → EuclideanSpace ℝ (Fin n)) × (V → EuclideanSpace ℝ (Fin n)),
      ‖F u p₁ - F u p₂‖ ≤ L * ‖p₁ - p₂‖ := fun _ _ p₁ p₂ ↦ by
    rw [Prod.norm_def, max_le_iff]
    have hnorm1 : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := norm_fst_le (p₁ - p₂)
    have hnorm2 : ‖p₁.2 - p₂.2‖ ≤ ‖p₁ - p₂‖ := norm_snd_le (p₁ - p₂)
    constructor
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
      intro i
      change ‖p.κ₁ • (-(p.κ₂ • (p.c • p₁.2 i + p₁.1 i)) - p.c • weightedVecLap A (invG p₁.1) i) -
          p.κ₁ • (-(p.κ₂ • (p.c • p₂.2 i + p₂.1 i)) -
            p.c • weightedVecLap A (invG p₂.1) i)‖ ≤ L * ‖p₁ - p₂‖
      have hsub_eq :
          p.κ₁ • (-(p.κ₂ • (p.c • p₁.2 i + p₁.1 i)) - p.c • weightedVecLap A (invG p₁.1) i) -
          p.κ₁ • (-(p.κ₂ • (p.c • p₂.2 i + p₂.1 i)) - p.c • weightedVecLap A (invG p₂.1) i) =
            (-p.κ₁ * p.κ₂ * p.c) • (p₁.2 i - p₂.2 i) + (-p.κ₁ * p.κ₂) • (p₁.1 i - p₂.1 i) +
              (-p.κ₁ * p.c) •
                (weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i) := by
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul]; ring
      rw [hsub_eq]
      have htri : ‖(-p.κ₁ * p.κ₂ * p.c) • (p₁.2 i - p₂.2 i) + (-p.κ₁ * p.κ₂) • (p₁.1 i - p₂.1 i) +
            (-p.κ₁ * p.c) •
              (weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i)‖ ≤
          p.κ₁ * p.κ₂ * p.c * ‖p₁.2 i - p₂.2 i‖ + p.κ₁ * p.κ₂ * ‖p₁.1 i - p₂.1 i‖ +
            p.κ₁ * p.c * ‖weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i‖ := by
        have h1 := norm_add_le
          ((-p.κ₁ * p.κ₂ * p.c) • (p₁.2 i - p₂.2 i) + (-p.κ₁ * p.κ₂) • (p₁.1 i - p₂.1 i))
          ((-p.κ₁ * p.c) • (weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i))
        have h2 := norm_add_le ((-p.κ₁ * p.κ₂ * p.c) • (p₁.2 i - p₂.2 i))
          ((-p.κ₁ * p.κ₂) • (p₁.1 i - p₂.1 i))
        have hna : ‖(-p.κ₁ * p.κ₂ * p.c) • (p₁.2 i - p₂.2 i)‖ =
            p.κ₁ * p.κ₂ * p.c * ‖p₁.2 i - p₂.2 i‖ := by
          rw [norm_smul, Real.norm_eq_abs, show -p.κ₁ * p.κ₂ * p.c = -(p.κ₁ * p.κ₂ * p.c) by ring,
            abs_neg, abs_of_pos (mul_pos (mul_pos p.hκ₁ p.hκ₂) p.hc)]
        have hnb : ‖(-p.κ₁ * p.κ₂) • (p₁.1 i - p₂.1 i)‖ = p.κ₁ * p.κ₂ * ‖p₁.1 i - p₂.1 i‖ := by
          rw [norm_smul, Real.norm_eq_abs, show -p.κ₁ * p.κ₂ = -(p.κ₁ * p.κ₂) by ring,
            abs_neg, abs_of_pos (mul_pos p.hκ₁ p.hκ₂)]
        have hnc : ‖(-p.κ₁ * p.c) •
              (weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i)‖ =
            p.κ₁ * p.c * ‖weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i‖ := by
          rw [norm_smul, Real.norm_eq_abs, show -p.κ₁ * p.c = -(p.κ₁ * p.c) by ring,
            abs_neg, abs_of_pos (mul_pos p.hκ₁ p.hc)]
        linarith
      have hni2 : ‖p₁.2 i - p₂.2 i‖ ≤ ‖p₁ - p₂‖ := (norm_le_pi_norm (p₁.2 - p₂.2) i).trans hnorm2
      have hni1 : ‖p₁.1 i - p₂.1 i‖ ≤ ‖p₁ - p₂‖ := (norm_le_pi_norm (p₁.1 - p₂.1) i).trans hnorm1
      have hlap := (hlap_lip p₁.1 p₂.1 i).trans
        (mul_le_mul_of_nonneg_left hnorm1 (by positivity))
      calc ‖(-p.κ₁ * p.κ₂ * p.c) • (p₁.2 i - p₂.2 i) + (-p.κ₁ * p.κ₂) • (p₁.1 i - p₂.1 i) +
              (-p.κ₁ * p.c) •
                (weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i)‖
            ≤ p.κ₁ * p.κ₂ * p.c * ‖p₁.2 i - p₂.2 i‖ + p.κ₁ * p.κ₂ * ‖p₁.1 i - p₂.1 i‖ +
                p.κ₁ * p.c *
                  ‖weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i‖ := htri
        _ ≤ p.κ₁ * p.κ₂ * p.c * ‖p₁ - p₂‖ + p.κ₁ * p.κ₂ * ‖p₁ - p₂‖ +
              p.κ₁ * p.c * ((2 * A_sum) * γ_min⁻¹ * ‖p₁ - p₂‖) := by
            have h1 := p.hκ₁; have h2 := p.hκ₂; have h3 := p.hc
            gcongr
        _ = L₁ * ‖p₁ - p₂‖ := by dsimp [L₁]; ring
        _ ≤ L * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (norm_nonneg _)
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
      intro i
      change ‖p.κ₁ • weightedVecLap A (invG p₁.1) i -
          p.κ₁ • weightedVecLap A (invG p₂.1) i‖ ≤ L * ‖p₁ - p₂‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos p.hκ₁]
      have hlap := (hlap_lip p₁.1 p₂.1 i).trans
        (mul_le_mul_of_nonneg_left hnorm1 (by positivity))
      calc p.κ₁ * ‖weightedVecLap A (invG p₁.1) i - weightedVecLap A (invG p₂.1) i‖
            ≤ p.κ₁ * ((2 * A_sum) * γ_min⁻¹ * ‖p₁ - p₂‖) :=
              mul_le_mul_of_nonneg_left hlap p.hκ₁.le
        _ = L₂ * ‖p₁ - p₂‖ := by dsimp [L₂]; ring
        _ ≤ L * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (norm_nonneg _)
  have hF_cont : ∀ q0, ContinuousOn (fun u ↦ F u q0) (Ici 0) := fun _ ↦ continuousOn_const
  let z₀ : V → EuclideanSpace ℝ (Fin n) := fun i ↦ gradient (f i) (x₀ i)
  obtain ⟨zy, hzy_sol⟩ := ODE.exists_isGlobalODESolutionIci continuousOn_const hF_cont hF_lip
    (z₀, (0 : V → EuclideanSpace ℝ (Fin n)))
  let z_au : ℝ → V → EuclideanSpace ℝ (Fin n) := fun u ↦ (zy u).1
  let y_au : ℝ → V → EuclideanSpace ℝ (Fin n) := fun u ↦ (zy u).2
  let x_au : ℝ → V → EuclideanSpace ℝ (Fin n) := fun u i ↦ invG (z_au u) i
  have hz_au_cont : ContinuousOn z_au (Ici 0) :=
    (ContinuousLinearMap.fst ℝ (V → EuclideanSpace ℝ (Fin n))
      (V → EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hzy_sol.continuousOn
  have hy_au_cont : ContinuousOn y_au (Ici 0) :=
    (ContinuousLinearMap.snd ℝ (V → EuclideanSpace ℝ (Fin n))
      (V → EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn hzy_sol.continuousOn
  have hx_au_cont : ContinuousOn x_au (Ici 0) := by
    rw [continuousOn_pi]
    intro i
    have hcont_inv : Continuous (invGradient (f i)) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (γ i)⁻¹) fun a b ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal (γ i)⁻¹ (inv_nonneg.mpr (hf.gamma_pos i).le)] using
          norm_invGradient_sub_le (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i) a b).continuous
    exact hcont_inv.comp_continuousOn ((continuousOn_pi.mp hz_au_cont) i)
  have hz_au_deriv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt z_au (fun i ↦ p.κ₁ • (-(p.κ₂ • (p.c • y_au u i + z_au u i)) -
        p.c • weightedVecLap A (x_au u) i)) (Ici 0) u := fun u hu ↦
    ((ContinuousLinearMap.fst ℝ (V → EuclideanSpace ℝ (Fin n))
      (V → EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivWithinAt u
        (hzy_sol.hasDerivWithinAt hu)).congr_deriv rfl
  have hy_au_deriv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt y_au (fun i ↦ p.κ₁ • weightedVecLap A (x_au u) i) (Ici 0) u := fun u hu ↦
    ((ContinuousLinearMap.snd ℝ (V → EuclideanSpace ℝ (Fin n))
      (V → EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivWithinAt u
        (hzy_sol.hasDerivWithinAt hu)).congr_deriv rfl
  have hx_au_ode : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt x_au
      (fun i ↦ hessianInv (f i) (x_au u i) (p.κ₁ • (-(p.κ₂ • (p.c • y_au u i + z_au u i)) -
        p.c • weightedVecLap A (x_au u) i))) (Ici 0) u := fun u hu ↦ by
    rw [hasDerivWithinAt_pi]
    intro i
    have hfd := hasFDerivAt_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)
      (z_au u i)
    have hzi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
      i).hasFDerivAt.comp_hasDerivWithinAt u (hz_au_deriv u hu)
    exact hfd.comp_hasDerivWithinAt u hzi
  have hy_au_sum_zero : ∀ u ∈ Ici (0 : ℝ), ∑ i : V, y_au u i = 0 := fun u hu ↦ by
    let S : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ ∑ i : V, y_au r i
    have hS_cont : ContinuousOn S (Icc 0 u) :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_pi.mp hy_au_cont) i).mono Icc_subset_Ici_self
    have hS_deriv : ∀ r ∈ Ico (0 : ℝ) u, HasDerivWithinAt S 0 (Ici r) r := fun r hr ↦ by
      have hsum_d : HasDerivWithinAt S (∑ i : V, p.κ₁ • weightedVecLap A (x_au r) i) (Ici r) r :=
        HasDerivWithinAt.fun_sum fun i _ ↦
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
            i).hasFDerivAt.comp_hasDerivWithinAt r (hy_au_deriv r hr.1)).mono
              (Ici_subset_Ici.mpr hr.1))
      have h0 : ∑ i : V, p.κ₁ • weightedVecLap A (x_au r) i = 0 := by
        rw [← Finset.smul_sum, sum_weightedVecLap_eq_zero hG.isWeightBalanced, smul_zero]
      rwa [h0] at hsum_d
    have hS0 : S 0 = 0 := by simp [S, y_au, hzy_sol.apply_zero]
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hS_cont hS_deriv
      hS0 (fun _ _ ↦ by simp) u ⟨hu, le_rfl⟩
  obtain ⟨α_x, C_x, hα_x, hC_x, hx_decay, hs_au_tend_u⟩ :=
    ss_autonomous_decay hG hf p hz_au_cont hy_au_cont hx_au_cont hz_au_deriv hy_au_deriv
      hy_au_sum_zero
  have hx_au_tend : Tendsto x_au atTop (𝓝 (fun _ ↦ globalMinimizer f)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hexp : Tendsto (fun u ↦ C_x * Real.exp (-α_x * u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_x))).const_mul C_x
    have hnorm : Tendsto (fun u ↦ ‖x_au u i - globalMinimizer f‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.mono (Ici_mem_atTop 0) fun u hu ↦ hx_decay u hu i)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  let u₁ : ℝ → ℝ := fun t ↦ Real.log (prescribedTimeScale p.t₀ p.T₁ p.h₁ t)
  have hu₁_nn : ∀ t : ℝ, 0 ≤ u₁ t := fun t ↦
    Real.log_nonneg (one_le_prescribedTimeScale p.hh₁.le)
  have hu₁_t₀ : u₁ p.t₀ = 0 := by simp [u₁, prescribedTimeScale_self p.hT₁]
  have hu₁_tend : Tendsto u₁ (𝓝[<] p.t₁) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_prescribedTimeScale_atTop p.hT₁ p.hh₁)
  have hu₁_cont : ContinuousOn u₁ (Ico p.t₀ p.t₁) :=
    ContinuousOn.log (continuousOn_prescribedTimeScale p.t₀ p.T₁ p.h₁)
      fun t _ ↦ (prescribedTimeScale_pos p.t₀ p.T₁ p.h₁ t).ne'
  have hu₁_deriv : ∀ t ∈ Ico p.t₀ p.t₁,
      HasDerivWithinAt u₁ (prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) (Ici t) t := fun t _ ↦ by
    have hpos := prescribedTimeScale_pos p.t₀ p.T₁ p.h₁ t
    have hlog := (hasDerivWithinAt_prescribedTimeScale p.t₀ p.T₁ p.h₁ t).log hpos.ne'
    refine hlog.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hpos.ne']
  let x : ℝ → V → EuclideanSpace ℝ (Fin n) := fun t i ↦
    if t < p.t₁ then x_au (u₁ t) i else globalMinimizer f
  have hx_cont : ∀ i, ContinuousOn (fun t ↦ x t i) (Ici p.t₀) := fun i ↦ by
    have h1 : ContinuousOn (fun t ↦ x_au (u₁ t) i) (Ico p.t₀ p.t₁) :=
      ((continuousOn_pi.mp hx_au_cont) i).comp hu₁_cont fun t _ ↦ hu₁_nn t
    have hlim : Tendsto (fun t ↦ x_au (u₁ t) i) (𝓝[<] p.t₁) (𝓝 (globalMinimizer f)) :=
      ((tendsto_pi_nhds.mp hx_au_tend) i).comp hu₁_tend
    intro t ht
    rcases lt_trichotomy t p.t₁ with hlt1 | rfl | hgt1
    · have hnhds : Iio p.t₁ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Iio_mem_nhds hlt1)
      have hmem1 : Ico p.t₀ p.t₁ ∈ 𝓝[Ici p.t₀] t :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt1))
      exact ((h1 t ⟨ht, hlt1⟩).mono_of_mem_nhdsWithin hmem1).congr_of_eventuallyEq
        (Eventually.mono hnhds fun s hs ↦ by simp [x, hs]) (by simp [x, hlt1])
    · have hleft : Tendsto (fun s ↦ x s i) (𝓝[<] p.t₁) (𝓝 (x p.t₁ i)) := by
        have hmem : Ico p.t₀ p.t₁ ∈ 𝓝[<] p.t₁ := Ico_mem_nhdsLT p.t₀_lt_t₁
        have heq : x p.t₁ i = globalMinimizer f := by simp [x]
        rw [heq]
        exact hlim.congr' (Eventually.mono hmem fun s hs ↦ by simp [x, hs.2])
      have hright : Tendsto (fun s ↦ x s i) (𝓝[>] p.t₁) (𝓝 (x p.t₁ i)) := by
        have heq : x p.t₁ i = globalMinimizer f := by simp [x]
        rw [heq]
        exact (tendsto_const_nhds (x := globalMinimizer f)).congr'
          (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by simp [x, not_lt.mpr (le_of_lt hs)])
      exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have hnhds : Ioi p.t₁ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Ioi_mem_nhds hgt1)
      exact (continuousWithinAt_const (b := globalMinimizer f)).congr_of_eventuallyEq
        (Eventually.mono hnhds fun s hs ↦ by simp [x, not_lt.mpr hs.le])
        (by simp [x, not_lt.mpr hgt1.le])
  have hx_init : x p.t₀ = x₀ := by
    ext i
    simp [x, p.t₀_lt_t₁, x_au, z_au, invG, hu₁_t₀, hzy_sol.apply_zero, z₀,
      invGradient_gradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)]
  have hx_int : ∀ t ∈ Ici p.t₀, ∀ i,
      IntervalIntegrable
        (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
        volume 0 t := fun t ht i ↦ by
    have hcont_lap : ContinuousOn (fun τ ↦ weightedVecLap A (x τ) i) (Ici p.t₀) := by
      simp_rw [weightedVecLap_apply]
      exact continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_const (c := A i j)).smul ((hx_cont i).sub (hx_cont j))
    have h0 : IntervalIntegrable
        (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
        volume 0 p.t₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le p.ht₀]
      refine (integrableOn_zero (μ := volume) (s := Ioo 0 p.t₀)).congr_fun (fun τ hτ ↦ ?_)
        measurableSet_Ioo
      have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
      rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
    have h_t₀_t₁ : IntervalIntegrable
        (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
        volume p.t₀ p.t₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le p.t₀_lt_t₁.le]
      let g : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i
      have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioo p.t₀ p.t₁)) := by
        have hco : ContinuousOn g (Ioo p.t₀ p.t₁) :=
          ((continuousOn_prescribedTimeLogRate p.t₀ p.T₁ p.h₁).mono Ioo_subset_Ico_self).smul
            (hcont_lap.mono (Ioo_subset_Ico_self.trans Ico_subset_Ici_self))
        exact hco.aestronglyMeasurable measurableSet_Ioo
      let K_int : ℝ := (p.h₁ * (2 * A_sum * C_x)) / p.T₁ ^ (α_x * p.h₁)
      let p_exp : ℝ := α_x * p.h₁ - 1
      have hp_exp : -1 < p_exp := by dsimp [p_exp]; have := p.hh₁; linarith [mul_pos hα_x this]
      have hmaj : IntegrableOn (fun τ : ℝ ↦ K_int * (p.t₁ - τ) ^ p_exp)
          (Ioo p.t₀ p.t₁) volume := by
        have hbase : IntervalIntegrable (fun s : ℝ ↦ s ^ p_exp) volume 0 p.T₁ :=
          intervalIntegral.intervalIntegrable_rpow' hp_exp
        have hshift := hbase.comp_sub_left p.t₁
        have heq_t₀ : p.t₁ - p.T₁ = p.t₀ := by rw [SSPTZGSParams.t₁_def]; ring
        rw [sub_zero, heq_t₀] at hshift
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le p.t₀_lt_t₁.le).mp
          (hshift.symm.const_mul K_int)
      refine hmaj.mono' hmeas_g ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτ_ico : τ ∈ Ico p.t₀ (p.t₀ + p.T₁) := ⟨hτ.1.le, hτ.2⟩
      have hτ_pos : 0 < p.t₁ - τ := by rw [SSPTZGSParams.t₁_def] at hτ ⊢; linarith [hτ.2]
      have hrate_eq : prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ = p.h₁ / (p.t₁ - τ) := by
        rw [prescribedTimeLogRate_apply_mem hτ_ico]
        rw [SSPTZGSParams.t₁_def]; ring_nf
      have hscale_eq : prescribedTimeScale p.t₀ p.T₁ p.h₁ τ = p.T₁ ^ p.h₁ / (p.t₁ - τ) ^ p.h₁ := by
        rw [prescribedTimeScale_apply_mem hτ_ico]
        rw [SSPTZGSParams.t₁_def]; ring_nf
      have hlap_bound : ‖weightedVecLap A (x τ) i‖ ≤ (2 * A_sum * C_x) *
          Real.exp (-α_x * u₁ τ) := by
        have hxτ : ∀ j : V, ‖x τ j - globalMinimizer f‖ ≤ C_x * Real.exp (-α_x * u₁ τ) := fun j ↦ by
          simpa [x, hτ.2] using hx_decay (u₁ τ) (hu₁_nn τ) j
        simp only [weightedVecLap_apply]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ j : V, ‖A i j • (x τ i - x τ j)‖ ≤
            |A i j| * (2 * C_x * Real.exp (-α_x * u₁ τ)) := fun j ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsub : x τ i - x τ j =
              (x τ i - globalMinimizer f) - (x τ j - globalMinimizer f) := by abel
          rw [hsub]
          exact (norm_sub_le _ _).trans (by linarith [hxτ i, hxτ j])
        calc ∑ j : V, ‖A i j • (x τ i - x τ j)‖
              ≤ ∑ j : V, |A i j| * (2 * C_x * Real.exp (-α_x * u₁ τ)) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (∑ j : V, |A i j|) * (2 * C_x * Real.exp (-α_x * u₁ τ)) := by rw [← Finset.sum_mul]
          _ ≤ A_sum * (2 * C_x * Real.exp (-α_x * u₁ τ)) := by
              gcongr
              exact Finset.single_le_sum
                (fun k _ ↦ Finset.sum_nonneg fun (j : V) _ ↦ abs_nonneg (A k j))
                (Finset.mem_univ i)
          _ = (2 * A_sum * C_x) * Real.exp (-α_x * u₁ τ) := by ring
      have hexp_eq : Real.exp (-α_x * u₁ τ) =
          (p.t₁ - τ) ^ (α_x * p.h₁) / p.T₁ ^ (α_x * p.h₁) := by
        have hpos_s := prescribedTimeScale_pos p.t₀ p.T₁ p.h₁ τ
        rw [show -α_x * u₁ τ = (-α_x) * Real.log (prescribedTimeScale p.t₀ p.T₁ p.h₁ τ) by rfl,
          mul_comm, Real.exp_mul, Real.exp_log hpos_s, hscale_eq,
          Real.div_rpow (Real.rpow_nonneg p.hT₁.le _) (Real.rpow_nonneg hτ_pos.le _),
          ← Real.rpow_mul p.hT₁.le, ← Real.rpow_mul hτ_pos.le,
          show p.h₁ * -α_x = -(α_x * p.h₁) by ring,
          Real.rpow_neg p.hT₁.le, Real.rpow_neg hτ_pos.le, div_eq_mul_inv, inv_inv, mul_comm,
          ← div_eq_mul_inv]
      calc ‖g τ‖ = |prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ| * ‖weightedVecLap A (x τ) i‖ := by
              dsimp [g]; rw [norm_smul, Real.norm_eq_abs]
        _ = (p.h₁ / (p.t₁ - τ)) * ‖weightedVecLap A (x τ) i‖ := by
              rw [hrate_eq, abs_of_pos (div_pos p.hh₁ hτ_pos)]
        _ ≤ (p.h₁ / (p.t₁ - τ)) * ((2 * A_sum * C_x) * Real.exp (-α_x * u₁ τ)) :=
              mul_le_mul_of_nonneg_left hlap_bound (div_pos p.hh₁ hτ_pos).le
        _ = K_int * (p.t₁ - τ) ^ p_exp := by
              rw [hexp_eq]
              have hrpow_sub : (p.t₁ - τ) ^ (α_x * p.h₁) / (p.t₁ - τ) = (p.t₁ - τ) ^ p_exp := by
                rw [Real.rpow_sub hτ_pos, Real.rpow_one]
              dsimp [K_int, p_exp]
              calc (p.h₁ / (p.t₁ - τ)) * ((2 * A_sum * C_x) *
                      ((p.t₁ - τ) ^ (α_x * p.h₁) / p.T₁ ^ (α_x * p.h₁)))
                    = (p.h₁ * (2 * A_sum * C_x)) / p.T₁ ^ (α_x * p.h₁) *
                        ((p.t₁ - τ) ^ (α_x * p.h₁) / (p.t₁ - τ)) := by ring
                _ = (p.h₁ * (2 * A_sum * C_x)) / p.T₁ ^ (α_x * p.h₁) * (p.t₁ - τ) ^ p_exp := by
                      rw [hrpow_sub]
    have ht_int : IntervalIntegrable
        (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
        volume p.t₀ t := by
      by_cases ht1 : t < p.t₁
      · refine h_t₀_t₁.mono_set ?_
        rw [uIcc_of_le ht, uIcc_of_le p.t₀_lt_t₁.le]
        exact Icc_subset_Icc_right ht1.le
      · push Not at ht1
        have h_t₁_t : IntervalIntegrable
            (fun τ ↦ prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i)
            volume p.t₁ t := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht1]
          refine (integrableOn_zero (μ := volume) (s := Ioo p.t₁ t)).congr_fun (fun τ hτ ↦ ?_)
            measurableSet_Ioo
          have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_lt_of_ge hτ.1.le) hmem.2
          rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
        exact h_t₀_t₁.trans h_t₁_t
    exact h0.trans ht_int
  have hy_eq_int : ∀ t ∈ Ico p.t₀ p.t₁, ∀ i : V,
      y_au (u₁ t) i = p.κ₁ • ∫ τ in (0 : ℝ)..t,
        prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i := fun t ht i ↦ by
    let g : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
      prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i
    have hg_cont : ContinuousOn (fun τ ↦ p.κ₁ • g τ) (Icc p.t₀ t) := by
      have hsub : Icc p.t₀ t ⊆ Ico p.t₀ p.t₁ := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
      have hlap_cont : ContinuousOn (fun τ ↦ weightedVecLap A (x τ) i) (Ici p.t₀) := by
        simp_rw [weightedVecLap_apply]
        exact continuousOn_finsetSum Finset.univ fun j _ ↦
          (continuousOn_const (c := A i j)).smul ((hx_cont i).sub (hx_cont j))
      have hg_c : ContinuousOn g (Icc p.t₀ t) :=
        ((continuousOn_prescribedTimeLogRate p.t₀ p.T₁ p.h₁).mono hsub).smul
          (hlap_cont.mono (hsub.trans Ico_subset_Ici_self))
      exact continuousOn_const.smul (f := fun _ ↦ p.κ₁) hg_c
    have hy_comp_cont : ContinuousOn (fun r ↦ y_au (u₁ r) i) (Icc p.t₀ t) := by
      have hsub : Icc p.t₀ t ⊆ Ico p.t₀ p.t₁ := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
      exact ((continuousOn_pi.mp hy_au_cont) i).comp (hu₁_cont.mono hsub) fun r _ ↦ hu₁_nn r
    have hy_deriv : ∀ r ∈ Ioo p.t₀ t,
        HasDerivWithinAt (fun τ ↦ y_au (u₁ τ) i) (p.κ₁ • g r) (Ioi r) r := fun r hr ↦ by
      have hr_ico : r ∈ Ico p.t₀ p.t₁ := ⟨hr.1.le, hr.2.trans ht.2⟩
      have hy_at := ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n)) i).hasFDerivAt.comp_hasDerivWithinAt
        (u₁ r) (hy_au_deriv (u₁ r) (hu₁_nn r)))
      have hu_d := hu₁_deriv r hr_ico
      have hmaps : MapsTo u₁ (Ico r p.t₁) (Ici (0 : ℝ)) := fun s _ ↦ hu₁_nn s
      have hc : HasDerivWithinAt (fun τ ↦ y_au (u₁ τ) i)
          ((prescribedTimeLogRate p.t₀ p.T₁ p.h₁ r) • (p.κ₁ • weightedVecLap A (x_au (u₁ r)) i))
          (Ico r p.t₁) r :=
        (hy_at.scomp r (hu_d.mono Ico_subset_Ici_self) hmaps).congr_deriv rfl
      have hmem : Ico r p.t₁ ∈ 𝓝[Ioi r] r := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hr_ico.2]
        exact mem_of_superset self_mem_nhdsWithin Ioo_subset_Ico_self
      refine (hc.mono_of_mem_nhdsWithin hmem).congr_deriv ?_
      have hx_eq : x_au (u₁ r) = x r := by ext j k; simp [x, hr_ico.2]
      dsimp [g]; rw [hx_eq, smul_comm]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (uIcc_of_le ht.1 ▸ hy_comp_cont)
      (by simpa [min_eq_left ht.1, max_eq_right ht.1] using hy_deriv)
      (hg_cont.intervalIntegrable_of_Icc ht.1)
    have hy0 : y_au (u₁ p.t₀) i = 0 := by simp [hu₁_t₀, y_au, hzy_sol.apply_zero]
    rw [hy0, sub_zero, intervalIntegral.integral_smul] at hftc
    have h0_t₀ : ∫ τ in (0 : ℝ)..p.t₀, g τ = 0 := by
      rw [intervalIntegral.integral_of_le p.ht₀, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
      dsimp [g]; rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
    have hsplit : ∫ τ in (0 : ℝ)..t, g τ = ∫ τ in p.t₀..t, g τ := by
      have h0_int : IntervalIntegrable g volume 0 p.t₀ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le p.ht₀]
        refine (integrableOn_zero (μ := volume) (s := Ioo 0 p.t₀)).congr_fun (fun τ hτ ↦ ?_)
          measurableSet_Ioo
        have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem ↦ (not_le_of_gt hτ.2) hmem.1
        dsimp [g]; rw [prescribedTimeLogRate_apply_of_notMem hnot, zero_smul]
      have h_int : IntervalIntegrable g volume p.t₀ t := by
        refine (hx_int t ht.1 i).mono_set ?_
        rw [uIcc_of_le ht.1, uIcc_of_le (p.ht₀.trans ht.1)]
        exact Icc_subset_Icc_left p.ht₀
      rw [← intervalIntegral.integral_add_adjacent_intervals h0_int h_int, h0_t₀, zero_add]
    rw [hsplit, ← hftc]
  have hs_au_tend : ∀ i : V, Tendsto (fun t ↦ p.c • y_au (u₁ t) i + gradient (f i) (x t i))
      (𝓝[<] p.t₁) (𝓝 0) := by
    intro i
    have hcomp := (hs_au_tend_u i).comp hu₁_tend
    refine hcomp.congr' ?_
    filter_upwards [Ico_mem_nhdsLT p.t₀_lt_t₁] with t ht
    simp [x, ht.2, x_au, invG, gradient_invGradient (hf.contDiff i) (hf.gamma_pos i)
      (hf.hessian_ge i)]
  have hx_deriv : ∀ t ∈ Ici p.t₀, ∀ i : V,
      HasDerivWithinAt (fun r ↦ x r i) (ssPTZGSStateRHS A f p x t i) (Ici t) t := by
    intro t ht i
    by_cases ht1 : t < p.t₁
    · have hmem : Ico t p.t₁ ∈ 𝓝[Ici t] t := by
        rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht1)
      have hx_at := ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n)) i).hasFDerivAt.comp_hasDerivWithinAt
        (u₁ t) (hx_au_ode (u₁ t) (hu₁_nn t)))
      have hu_d := hu₁_deriv t ⟨ht, ht1⟩
      have hmaps : MapsTo u₁ (Ico t p.t₁) (Ici (0 : ℝ)) := fun r _ ↦ hu₁_nn r
      have hc : HasDerivWithinAt (fun r ↦ x_au (u₁ r) i)
          ((prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
            (hessianInv (f i) (x_au (u₁ t) i)
              (p.κ₁ • (-(p.κ₂ • (p.c • y_au (u₁ t) i + z_au (u₁ t) i)) -
                p.c • weightedVecLap A (x_au (u₁ t)) i)))) (Ico t p.t₁) t :=
        (hx_at.scomp t (hu_d.mono Ico_subset_Ici_self) hmaps).congr_deriv rfl
      have hcongr : HasDerivWithinAt (fun r ↦ x r i)
          ((prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) •
            (hessianInv (f i) (x_au (u₁ t) i)
              (p.κ₁ • (-(p.κ₂ • (p.c • y_au (u₁ t) i + z_au (u₁ t) i)) -
                p.c • weightedVecLap A (x_au (u₁ t)) i)))) (Ici t) t :=
        (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
          (Eventually.mono hmem fun s hs ↦ by simp only [x, hs.2, ↓reduceIte])
          (by simp only [x, ht1, ↓reduceIte])
      refine hcongr.congr_deriv ?_
      have hx_eq : x_au (u₁ t) = x t := by ext j k; simp [x, ht1]
      have hz_eq : z_au (u₁ t) i = gradient (f i) (x t i) := by
        simp [x, ht1, x_au, invG, gradient_invGradient (hf.contDiff i) (hf.gamma_pos i)
          (hf.hessian_ge i)]
      have hs_eq : p.c • y_au (u₁ t) i + z_au (u₁ t) i = ssPTZGSSlidingSurface A f p x t i := by
        rw [hy_eq_int t ⟨ht, ht1⟩ i, hz_eq, ssPTZGSSlidingSurface_apply, smul_smul]
      rw [ssPTZGSStateRHS_def, hx_eq, hs_eq, ← map_smul, smul_smul, mul_comm
        (prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) p.κ₁]
    · push Not at ht1
      have hmem : Ici t ∈ 𝓝[Ici t] t := self_mem_nhdsWithin
      have hcongr : HasDerivWithinAt (fun r ↦ x r i) 0 (Ici t) t :=
        (hasDerivWithinAt_const t (Ici t) (globalMinimizer f)).congr_of_eventuallyEq
          (Eventually.mono hmem fun s hs ↦ by
            simp only [x, not_lt.mpr (ht1.trans hs), ↓reduceIte])
          (by simp only [x, not_lt.mpr ht1, ↓reduceIte])
      refine hcongr.congr_deriv ?_
      have hs0 : ssPTZGSSlidingSurface A f p x t i = 0 := by
        let g : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
          prescribedTimeLogRate p.t₀ p.T₁ p.h₁ τ • weightedVecLap A (x τ) i
        have hg_int_t₁ : IntervalIntegrable g volume 0 p.t₁ := hx_int p.t₁ p.t₀_lt_t₁.le i
        have hg_int_t₁_t : IntervalIntegrable g volume p.t₁ t := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht1]
          refine (integrableOn_zero (μ := volume) (s := Ioo p.t₁ t)).congr_fun (fun τ hτ ↦ ?_)
            measurableSet_Ioo
          have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem' ↦ (not_lt_of_ge hτ.1.le) hmem'.2
          simp [g, prescribedTimeLogRate_apply_of_notMem hnot]
        have hg_zero_t₁_t : ∫ τ in p.t₁..t, g τ = 0 := by
          rw [intervalIntegral.integral_of_le ht1, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
          have hnot : τ ∉ Ico p.t₀ (p.t₀ + p.T₁) := fun hmem' ↦ (not_lt_of_ge hτ.1.le) hmem'.2
          simp [g, prescribedTimeLogRate_apply_of_notMem hnot]
        have hint_split : ∫ τ in (0 : ℝ)..t, g τ = ∫ τ in (0 : ℝ)..p.t₁, g τ := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_t₁ hg_int_t₁_t,
            hg_zero_t₁_t, add_zero]
        have hprim_cont : ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (Icc 0 p.t₁) :=
          uIcc_of_le (p.ht₀.trans p.t₀_lt_t₁.le) ▸
            intervalIntegral.continuousOn_primitive_interval' hg_int_t₁
              (left_mem_uIcc)
        have hint_tend : Tendsto (fun r ↦ (p.c * p.κ₁) • ∫ τ in (0 : ℝ)..r, g τ)
            (𝓝[<] p.t₁) (𝓝 ((p.c * p.κ₁) • ∫ τ in (0 : ℝ)..p.t₁, g τ)) := by
          have hsub : Ico p.t₀ p.t₁ ⊆ Icc 0 p.t₁ := fun r hr ↦ ⟨p.ht₀.trans hr.1, hr.2.le⟩
          have hlim_int : Tendsto (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (𝓝[<] p.t₁)
              (𝓝 (∫ τ in (0 : ℝ)..p.t₁, g τ)) := by
            refine (hprim_cont p.t₁ ⟨p.ht₀.trans p.t₀_lt_t₁.le, le_rfl⟩).tendsto.mono_left ?_
            exact nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT p.t₀_lt_t₁) hsub)
          exact hlim_int.const_smul (p.c * p.κ₁)
        have hgrad_tend : Tendsto (fun r ↦ gradient (f i) (x r i)) (𝓝[<] p.t₁)
            (𝓝 (gradient (f i) (globalMinimizer f))) := by
          have hx_lim : Tendsto (fun r ↦ x r i) (𝓝[<] p.t₁) (𝓝 (globalMinimizer f)) := by
            have h1 : Tendsto (fun r ↦ x_au (u₁ r) i) (𝓝[<] p.t₁) (𝓝 (globalMinimizer f)) :=
              ((tendsto_pi_nhds.mp hx_au_tend) i).comp hu₁_tend
            exact h1.congr'
              (Eventually.mono (Ico_mem_nhdsLT p.t₀_lt_t₁) fun r hr ↦ by simp [x, hr.2])
          exact (((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.tendsto _).comp hx_lim
        have hs_tend_both : Tendsto
            (fun r ↦ ((p.c * p.κ₁) • ∫ τ in (0 : ℝ)..r, g τ) + gradient (f i) (x r i))
            (𝓝[<] p.t₁) (𝓝 (((p.c * p.κ₁) • ∫ τ in (0 : ℝ)..p.t₁, g τ) +
              gradient (f i) (globalMinimizer f))) := hint_tend.add hgrad_tend
        have hs_tend_zero : Tendsto
            (fun r ↦ ((p.c * p.κ₁) • ∫ τ in (0 : ℝ)..r, g τ) + gradient (f i) (x r i))
            (𝓝[<] p.t₁) (𝓝 0) := by
          refine (hs_au_tend i).congr' ?_
          filter_upwards [Ico_mem_nhdsLT p.t₀_lt_t₁] with r hr
          dsimp [g]; rw [hy_eq_int r hr i, smul_smul]; rfl
        have hlim_eq := tendsto_nhds_unique hs_tend_both hs_tend_zero
        have hx_t : x t i = globalMinimizer f := by simp [x, not_lt.mpr ht1]
        rw [ssPTZGSSlidingSurface_apply, hint_split, hx_t]
        exact hlim_eq
      have hrate0 : prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t = 0 :=
        prescribedTimeLogRate_apply_of_notMem fun hmem' ↦ (not_lt_of_ge ht1) hmem'.2
      have hlap0 : weightedVecLap A (x t) i = 0 := by
        have hx_const : x t = fun _ ↦ globalMinimizer f := by
          ext j k; simp [x, not_lt.mpr ht1]
        simp [hx_const, weightedVecLap_apply]
      rw [ssPTZGSStateRHS_def, hs0, hrate0, hlap0, mul_zero, zero_smul, map_zero]
  exact ⟨x, hx_cont, hx_init, hx_int, hx_deriv⟩

/-- End-to-end single-stage prescribed-time global optimization: for any connected undirected
weighted graph `A`, local objectives `f` satisfying `LocalObjectiveAssumptions`, tuning parameters
`p : SSPTZGSParams`, and arbitrary initial states `x₀`, there exists a global SS-PTZGS trajectory
`x` starting at `x₀` such that every agent's state `x t i` converges to the unique global minimizer
`globalMinimizer f` of `globalObjective f` as `t → (t₀ + T₁)⁻` and equals `globalMinimizer f` for
all `t ≥ t₀ + T₁`. -/
theorem exists_ssPTZGS_convergent_trajectory {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : SSPTZGSParams)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → V → EuclideanSpace ℝ (Fin n),
      IsSSPTZGSTrajectory A f p x₀ x ∧
      IsMinOn (globalObjective f) univ (globalMinimizer f) ∧
      ∀ i : V,
        Tendsto (fun t ↦ x t i) (𝓝[<] p.t₁) (𝓝 (globalMinimizer f)) ∧
        ∀ t ∈ Ici p.t₁, x t i = globalMinimizer f := by
  have : Nonempty V := hG.nonempty
  obtain ⟨x, htraj⟩ := exists_ssPTZGSTrajectory hG hf p x₀
  exact ⟨x, htraj, (globalMinimizer_spec hf).1, fun i ↦
    ssPTZGS_prescribedTime_convergence hG hf htraj i⟩

end GlobalExistence

end Papers.arxiv_2310_18915
