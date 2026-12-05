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

public import Papers.arxiv_2310_18915.MultiStage

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Trajectory Existence for Multi-Stage PTZGS (`MS-PTZGS`)

This module proves global forward existence (`exists_msPTZGSTrajectory`) for the multi-stage
prescribed-time zero-gradient-sum (`MS-PTZGS`) algorithm (`\eqref{al1}`) of Zhou, Wei, Cao, and
Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time optimization"
(`arXiv:2310.18915v1`), under standard Lean axioms.

## Main declarations

- `exists_msPTZGSTrajectory`: global existence of a trajectory `IsMSPTZGSTrajectory A f p x₀ x φ`
  for arbitrary initial states `x₀` under `IsConnectedUndirectedGraph` and
  `LocalObjectiveAssumptions`, by closed-form Stage-1 integration and autonomous dual
  gradient-coordinate reparameterization (`u = log ϱ₂(t)`) on Stage 2 via
  `ODE.exists_isGlobalODESolutionIci`.
- `exists_msPTZGS_convergent_trajectory`: end-to-end multi-stage prescribed-time global
  optimization theorem combining trajectory existence, prescribed-time convergence within
  `T₁ + T₂`, and global optimality of `globalMinimizer f`.

## Source correspondence

- Subsection III-C (`\eqref{al1}`): `exists_msPTZGSTrajectory`,
  `exists_msPTZGS_convergent_trajectory`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section GlobalExistence

variable {V : Type*} {n : ℕ} [Fintype V]

private lemma msStage2_bregmanSum_hasDerivAt {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) {c κ₂ : ℝ}
    {z : ℝ → V → EuclideanSpace ℝ (Fin n)} {z' : ℝ → V → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' u) (Ici 0) u)
    (hode : ∀ u ∈ Ici (0 : ℝ), ∀ i : V,
      z' u i = -(c * κ₂) • weightedVecLap A (fun j ↦ invGradient (f j) (z u j)) i)
    {u : ℝ} (hu : u ∈ Ici (0 : ℝ)) :
    let x : ℝ → V → EuclideanSpace ℝ (Fin n) := fun r j ↦ invGradient (f j) (z r j)
    HasDerivWithinAt (fun r ↦ bregmanSum f (globalMinimizer f) (x r))
      (-(c * κ₂) * ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ) (Ici u) u := by
  intro x
  have hx : ∀ i : V, HasDerivWithinAt (fun r ↦ x r i)
      (hessianInv (f i) (x u i) (z' u i)) (Ici u) u := fun i ↦ by
    have hzi : HasDerivWithinAt (fun r ↦ z r i) (z' u i) (Ici u) u :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
        i).hasFDerivAt.comp_hasDerivWithinAt u (hz u hu)).mono
        (Ici_subset_Ici.mpr hu))
    exact (hasFDerivAt_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)
      (z u i)).comp_hasDerivWithinAt u hzi
  refine (hasDerivWithinAt_bregmanSum hf (globalMinimizer f) hx).congr_deriv ?_
  have hcancel : ∀ i : V,
      TauCeti.hessianOperator (f i) (x u i) (hessianInv (f i) (x u i) (z' u i)) =
        -(c * κ₂) • weightedVecLap A (x u) i := fun i ↦ by
    rw [hessianOperator_hessianInv_apply (hf.gamma_pos i) (hf.hessian_ge i (x u i)),
      hode u hu i]
  simp_rw [hcancel, real_inner_smul_left, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have heq : ∑ i : V, ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ =
      -∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
    calc ∑ i : V, ⟪weightedVecLap A (x u) i, globalMinimizer f - x u i⟫_ℝ
          = ∑ i : V, ⟪globalMinimizer f, weightedVecLap A (x u) i⟫_ℝ -
              ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
            simp_rw [inner_sub_right, Finset.sum_sub_distrib,
              real_inner_comm (weightedVecLap A (x u) _) (globalMinimizer f),
              real_inner_comm (weightedVecLap A (x u) _) (x u _)]
      _ = ⟪globalMinimizer f, ∑ i : V, weightedVecLap A (x u) i⟫_ℝ -
              ∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
            rw [← inner_sum]
      _ = -∑ i : V, ⟪x u i, weightedVecLap A (x u) i⟫_ℝ := by
            rw [sum_weightedVecLap_eq_zero hG.isWeightBalanced, inner_zero_right, zero_sub]
  rw [heq]
  ring

/-- Global existence of an MS-PTZGS trajectory for arbitrary initial states
`x₀ : V → EuclideanSpace ℝ (Fin n)` on any connected undirected weighted graph. -/
theorem exists_msPTZGSTrajectory {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : MSPTZGSParams)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) :
    ∃ x φ : ℝ → V → EuclideanSpace ℝ (Fin n), IsMSPTZGSTrajectory A f p x₀ x φ := by
  classical
  have : Nonempty V := hG.nonempty
  let invG : (V → EuclideanSpace ℝ (Fin n)) → (V → EuclideanSpace ℝ (Fin n)) :=
    fun z i ↦ invGradient (f i) (z i)
  let F₂ : ℝ → (V → EuclideanSpace ℝ (Fin n)) → (V → EuclideanSpace ℝ (Fin n)) :=
    fun _ z i ↦ -(p.c * p.κ₂) • weightedVecLap A (invG z) i
  let γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min : ∀ i : V, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf.gamma_pos i
  let A_sum : ℝ := ∑ i : V, ∑ j : V, |A i j|
  have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let L₂ : ℝ := (p.c * p.κ₂) * (2 * A_sum) * γ_min⁻¹
  have hL₂_nn : 0 ≤ L₂ := by
    have hc := p.hc; have hκ := p.hκ₂; positivity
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
  have hF₂_lip : ∀ u ∈ Ici (0 : ℝ), ∀ z₁ z₂ : V → EuclideanSpace ℝ (Fin n),
      ‖F₂ u z₁ - F₂ u z₂‖ ≤ L₂ * ‖z₁ - z₂‖ := fun _ _ z₁ z₂ ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL₂_nn (norm_nonneg _))]
    intro i
    change ‖-(p.c * p.κ₂) • weightedVecLap A (invG z₁) i -
        -(p.c * p.κ₂) • weightedVecLap A (invG z₂) i‖ ≤ L₂ * ‖z₁ - z₂‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos p.hc p.hκ₂)]
    have hlap : ‖weightedVecLap A (invG z₁) i - weightedVecLap A (invG z₂) i‖ ≤
        (2 * A_sum) * (γ_min⁻¹ * ‖z₁ - z₂‖) := by
      simp only [weightedVecLap_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : V,
          ‖A i j • (invG z₁ i - invG z₁ j) - A i j • (invG z₂ i - invG z₂ j)‖ ≤
            |A i j| * (2 * (γ_min⁻¹ * ‖z₁ - z₂‖)) := fun j ↦ by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsplit : (invG z₁ i - invG z₁ j) - (invG z₂ i - invG z₂ j) =
            (invG z₁ i - invG z₂ i) - (invG z₁ j - invG z₂ j) := by abel
        rw [hsplit]
        exact (norm_sub_le _ _).trans (by linarith [hinvG_lip z₁ z₂ i, hinvG_lip z₁ z₂ j])
      calc ∑ j : V, ‖A i j • (invG z₁ i - invG z₁ j) - A i j • (invG z₂ i - invG z₂ j)‖
            ≤ ∑ j : V, |A i j| * (2 * (γ_min⁻¹ * ‖z₁ - z₂‖)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j : V, |A i j|) * (2 * (γ_min⁻¹ * ‖z₁ - z₂‖)) := by rw [← Finset.sum_mul]
        _ ≤ A_sum * (2 * (γ_min⁻¹ * ‖z₁ - z₂‖)) := by
            gcongr
            exact Finset.single_le_sum
              (fun k _ ↦ Finset.sum_nonneg fun (j : V) _ ↦ abs_nonneg (A k j)) (Finset.mem_univ i)
        _ = (2 * A_sum) * (γ_min⁻¹ * ‖z₁ - z₂‖) := by ring
    calc (p.c * p.κ₂) * ‖weightedVecLap A (invG z₁) i - weightedVecLap A (invG z₂) i‖
          ≤ (p.c * p.κ₂) * ((2 * A_sum) * (γ_min⁻¹ * ‖z₁ - z₂‖)) :=
            mul_le_mul_of_nonneg_left hlap (mul_pos p.hc p.hκ₂).le
      _ = L₂ * ‖z₁ - z₂‖ := by dsimp [L₂]; ring
  have hF₂_cont : ∀ z : V → EuclideanSpace ℝ (Fin n), ContinuousOn (fun u ↦ F₂ u z) (Ici 0) :=
    fun _ ↦ continuousOn_const
  obtain ⟨z₂, hz₂_sol⟩ := ODE.exists_isGlobalODESolutionIci continuousOn_const hF₂_cont hF₂_lip 0
  let y₂ : ℝ → V → EuclideanSpace ℝ (Fin n) := fun u i ↦ invG (z₂ u) i
  have hy₂_cont : ContinuousOn y₂ (Ici 0) := by
    rw [continuousOn_pi]
    intro i
    have hcont_inv : Continuous (invGradient (f i)) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (γ i)⁻¹) fun a b ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal (γ i)⁻¹ (inv_nonneg.mpr (hf.gamma_pos i).le)] using
          norm_invGradient_sub_le (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i) a b).continuous
    exact hcont_inv.comp_continuousOn ((continuousOn_pi.mp hz₂_sol.continuousOn) i)
  have hz₂_sum_zero : ∀ u ∈ Ici (0 : ℝ), ∑ i : V, z₂ u i = 0 := fun u hu ↦ by
    let S : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ ∑ i : V, z₂ r i
    have hS_cont : ContinuousOn S (Icc 0 u) :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_pi.mp hz₂_sol.continuousOn) i).mono Icc_subset_Ici_self
    have hS_deriv : ∀ r ∈ Ico (0 : ℝ) u, HasDerivWithinAt S 0 (Ici r) r := fun r hr ↦ by
      have hsum_d : HasDerivWithinAt S (∑ i : V, F₂ r (z₂ r) i) (Ici r) r :=
        HasDerivWithinAt.fun_sum fun i _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n))
            i).hasFDerivAt.comp_hasDerivWithinAt r (hz₂_sol.hasDerivWithinAt_Ici hr.1))
      have h0 : ∑ i : V, F₂ r (z₂ r) i = 0 := by
        simp_rw [F₂, ← Finset.smul_sum, sum_weightedVecLap_eq_zero hG.isWeightBalanced, smul_zero]
      rwa [h0] at hsum_d
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hS_cont hS_deriv
      (by simp [S, hz₂_sol.apply_zero]) (fun _ _ ↦ by simp) u ⟨hu, le_rfl⟩
  have hy₂_tend : Tendsto y₂ atTop (𝓝 (fun _ ↦ globalMinimizer f)) := by
    let W₂ : ℝ → ℝ := fun u ↦ bregmanSum f (globalMinimizer f) (y₂ u)
    let W₂' : ℝ → ℝ := fun u ↦ -(p.c * p.κ₂) * ∑ i : V, ⟪y₂ u i, weightedVecLap A (y₂ u) i⟫_ℝ
    have hW₂_cont : ContinuousOn W₂ (Ici 0) := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hyi := (continuousOn_pi.mp hy₂_cont) i
      have hfi : ContinuousOn (fun u ↦ f i (y₂ u i)) (Ici 0) :=
        ((hf.contDiff i).continuous).comp_continuousOn hyi
      have hgi : ContinuousOn (fun u ↦ gradient (f i) (y₂ u i)) (Ici 0) :=
        ((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.comp_continuousOn hyi
      exact (continuousOn_const.sub hfi).sub (hgi.inner (continuousOn_const.sub hyi))
    have hW₂_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt W₂ (W₂' u) (Ici u) u := fun u hu ↦
      msStage2_bregmanSum_hasDerivAt hG hf
        (fun r hr ↦ hz₂_sol.hasDerivWithinAt hr) (fun _ _ _ ↦ rfl) hu
    let Γ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Γ
    have hΓ_max : ∀ i : V, Γ i ≤ Γ_max := fun i ↦ Finset.le_sup' Γ (Finset.mem_univ i)
    have hΓ_pos : 0 < Γ_max := by
      obtain ⟨i₀⟩ := hG.nonempty
      exact (hf.Gamma_pos i₀).trans_le (hΓ_max i₀)
    have hW₂_nn : ∀ u ∈ Ici (0 : ℝ), 0 ≤ W₂ u := fun u _ ↦
      bregmanSum_nonneg hf (globalMinimizer f) (y₂ u)
    have hex_rate : ∃ α > 0, ∀ u ∈ Ici (0 : ℝ), W₂ u ≤ W₂ 0 * Real.exp (-α * u) := by
      by_cases hsub : Subsingleton V
      · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
        have hy_const : y₂ u = fun _ ↦ globalMinimizer f := by
          obtain ⟨i₀⟩ := hG.nonempty
          have hgrad0 : ∑ i : V, gradient (f i) (y₂ u i) = 0 := by
            simpa [y₂, invG, gradient_invGradient (hf.contDiff _) (hf.gamma_pos _)
              (hf.hessian_ge _)] using hz₂_sum_zero u hu
          have hx0 : ∑ i : V, gradient (f i) (y₂ u i₀) = 0 :=
            (Finset.sum_congr rfl fun i _ ↦ by rw [Subsingleton.elim i i₀]).symm.trans hgrad0
          have hxi0 := (sum_gradient_eq_zero_iff_eq_globalMinimizer hf (y₂ u i₀)).mp hx0
          ext i k; rw [Subsingleton.elim i i₀, hxi0]
        have hW0 : W₂ u = 0 := by simp [W₂, hy_const]
        rw [hW0]; exact mul_nonneg (hW₂_nn 0 le_rfl) (Real.exp_pos _).le
      · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
        let lam₂ : ℝ := secondWeightedLapEigenvalue A
        have hlam₂ : 0 < lam₂ := secondWeightedLapEigenvalue_pos hG
        let α : ℝ := (2 * p.c * p.κ₂ * lam₂) / Γ_max
        have hα : 0 < α := by have hc := p.hc; have hκ := p.hκ₂; positivity
        refine ⟨α, hα, fun u hu ↦ ?_⟩
        have hle : ∀ s ∈ Ici (0 : ℝ), W₂' s ≤ -α * W₂ s := fun s hs ↦ by
          have hgrad0 : ∑ i : V, gradient (f i) (y₂ s i) = 0 := by
            simpa [y₂, invG, gradient_invGradient (hf.contDiff _) (hf.gamma_pos _)
              (hf.hessian_ge _)] using hz₂_sum_zero s hs
          have hmean := bregmanSum_le_mean_of_sum_gradient_eq_zero hf hgrad0
          set xbar := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, y₂ s i
          have hup : W₂ s ≤ (Γ_max / 2) * ∑ i : V, ‖y₂ s i - xbar‖ ^ 2 :=
            hmean.trans (bregmanSum_le_Gamma hf hΓ_max xbar (y₂ s))
          have hray := secondWeightedLapEigenvalue_mul_sum_norm_sub_mean_sq_le hG (y₂ s)
          have hbound : W₂ s ≤
              (Γ_max / (2 * lam₂)) * ∑ i : V, ⟪y₂ s i, weightedVecLap A (y₂ s) i⟫_ℝ := by
            have h1 : (Γ_max / 2) * ∑ i : V, ‖y₂ s i - xbar‖ ^ 2 ≤
                (Γ_max / (2 * lam₂)) * (lam₂ * ∑ i : V, ‖y₂ s i - xbar‖ ^ 2) := by
              have hdiv : (Γ_max / (2 * lam₂)) * lam₂ = Γ_max / 2 := by field_simp [hlam₂.ne']
              rw [← mul_assoc, hdiv]
            have h2 : (Γ_max / (2 * lam₂)) * (lam₂ * ∑ i : V, ‖y₂ s i - xbar‖ ^ 2) ≤
                (Γ_max / (2 * lam₂)) * ∑ i : V, ⟪y₂ s i, weightedVecLap A (y₂ s) i⟫_ℝ :=
              mul_le_mul_of_nonneg_left hray (by positivity)
            exact hup.trans (h1.trans h2)
          have hmul : α * W₂ s ≤
              (p.c * p.κ₂) * ∑ i : V, ⟪y₂ s i, weightedVecLap A (y₂ s) i⟫_ℝ := by
            calc α * W₂ s
                  ≤ α * ((Γ_max / (2 * lam₂)) *
                      ∑ i : V, ⟪y₂ s i, weightedVecLap A (y₂ s) i⟫_ℝ) :=
                    mul_le_mul_of_nonneg_left hbound hα.le
              _ = (p.c * p.κ₂) * ∑ i : V, ⟪y₂ s i, weightedVecLap A (y₂ s) i⟫_ℝ := by
                  dsimp [α]; field_simp [hlam₂.ne', hΓ_pos.ne']
          dsimp [W₂']
          rw [neg_mul, neg_mul]
          exact neg_le_neg hmul
        simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW₂_cont
          (fun s hs ↦ hW₂_deriv s hs) hle hu
    obtain ⟨α, hα, hdecay⟩ := hex_rate
    have hW₂_tend : Tendsto W₂ atTop (𝓝 0) := by
      have hexp : Tendsto (fun u ↦ W₂ 0 * Real.exp (-α * u)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (W₂ 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (Eventually.of_forall fun _ ↦ bregmanSum_nonneg hf _ _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact hdecay u hu
    rw [tendsto_pi_nhds]
    intro i
    have hnorm_le : ∀ u : ℝ, ‖y₂ u i - globalMinimizer f‖ ^ 2 ≤ (2 / γ_min) * W₂ u := fun u ↦ by
      have hlow := bregmanSum_ge hf hγ_min (globalMinimizer f) (y₂ u)
      have hsingle : ‖y₂ u i - globalMinimizer f‖ ^ 2 ≤
          ∑ j : V, ‖y₂ u j - globalMinimizer f‖ ^ 2 :=
        Finset.single_le_sum (fun (j : V) _ ↦ sq_nonneg ‖y₂ u j - globalMinimizer f‖)
          (Finset.mem_univ i)
      have hlow' : (γ_min / 2) * ‖y₂ u i - globalMinimizer f‖ ^ 2 ≤ W₂ u :=
        (mul_le_mul_of_nonneg_left hsingle (div_nonneg hγ_pos.le zero_le_two)).trans hlow
      calc ‖y₂ u i - globalMinimizer f‖ ^ 2
            = (2 / γ_min) * ((γ_min / 2) * ‖y₂ u i - globalMinimizer f‖ ^ 2) := by
              field_simp [hγ_pos.ne']
        _ ≤ (2 / γ_min) * W₂ u := mul_le_mul_of_nonneg_left hlow' (by positivity)
    have hlim_sq : Tendsto (fun u ↦ ‖y₂ u i - globalMinimizer f‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hW₂_tend.const_mul (2 / γ_min)) (fun _ ↦ sq_nonneg _) hnorm_le
    have hlim_norm : Tendsto (fun u ↦ ‖y₂ u i - globalMinimizer f‖) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun u ↦ Real.sqrt (‖y₂ u i - globalMinimizer f‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun u ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm
  let u₂ : ℝ → ℝ := fun t ↦ Real.log (prescribedTimeScale p.t₁ p.T₂ p.h₂ t)
  have hu₂_nn : ∀ t : ℝ, 0 ≤ u₂ t := fun t ↦
    Real.log_nonneg (one_le_prescribedTimeScale p.hh₂.le)
  have hu₂_t₁ : u₂ p.t₁ = 0 := by simp [u₂, prescribedTimeScale_self p.hT₂]
  have hu₂_tend : Tendsto u₂ (𝓝[<] p.t₂) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_prescribedTimeScale_atTop p.hT₂ p.hh₂)
  have hu₂_cont : ContinuousOn u₂ (Ico p.t₁ p.t₂) :=
    ContinuousOn.log (continuousOn_prescribedTimeScale p.t₁ p.T₂ p.h₂)
      fun t _ ↦ (prescribedTimeScale_pos p.t₁ p.T₂ p.h₂ t).ne'
  have hu₂_deriv : ∀ t ∈ Ico p.t₁ p.t₂,
      HasDerivWithinAt u₂ (prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) (Ici t) t := fun t ht ↦ by
    have hpos := prescribedTimeScale_pos p.t₁ p.T₂ p.h₂ t
    have hlog := (hasDerivWithinAt_prescribedTimeScale p.t₁ p.T₂ p.h₂ t).log hpos.ne'
    refine hlog.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hpos.ne']
  let z₁ : ℝ → V → EuclideanSpace ℝ (Fin n) := fun t i ↦
    (if t < p.t₁ then (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-1 : ℝ) *
      Real.exp (-p.κ₁ * (t - p.t₀)) else 0) • gradient (f i) (x₀ i)
  have hz₁_cont : ContinuousOn z₁ (Icc p.t₀ p.t₁) := by
    rw [continuousOn_pi]
    intro i
    let α₁ : ℝ → ℝ := fun t ↦
      if t < p.t₁ then (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-1 : ℝ) *
        Real.exp (-p.κ₁ * (t - p.t₀)) else 0
    have hα₁_cont : ContinuousOn α₁ (Icc p.t₀ p.t₁) := by
      have hico : ContinuousOn (fun t ↦
          (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-1 : ℝ) * Real.exp (-p.κ₁ * (t - p.t₀)))
          (Ico p.t₀ p.t₁) :=
        ((ContinuousOn.rpow_const (continuousOn_prescribedTimeScale p.t₀ p.T₁ p.h₁)
          fun t _ ↦ Or.inl (prescribedTimeScale_pos p.t₀ p.T₁ p.h₁ t).ne').mul
          (Continuous.continuousOn (by fun_prop)))
      have hlim_lt : Tendsto (fun t ↦
          (prescribedTimeScale p.t₀ p.T₁ p.h₁ t) ^ (-1 : ℝ) * Real.exp (-p.κ₁ * (t - p.t₀)))
          (𝓝[<] p.t₁) (𝓝 0) := by
        have h1 := tendsto_prescribedTimeScale_rpow_neg (t₀ := p.t₀) p.hT₁ p.hh₁ one_pos
        have hc : Continuous fun t : ℝ ↦ Real.exp (-p.κ₁ * (t - p.t₀)) := by fun_prop
        simpa [MSPTZGSParams.t₁_def] using h1.mul ((hc.tendsto p.t₁).mono_left nhdsWithin_le_nhds)
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hopen : Ioo (p.t₀ - 1) p.t₁ ∈ 𝓝[Icc p.t₀ p.t₁] t :=
          nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [ht.1]) hlt)
        have hev : (fun s ↦ (prescribedTimeScale p.t₀ p.T₁ p.h₁ s) ^ (-1 : ℝ) *
              Real.exp (-p.κ₁ * (s - p.t₀))) =ᶠ[𝓝[Icc p.t₀ p.t₁] t] α₁ := by
          filter_upwards [hopen] with s hs; simp [α₁, hs.2]
        have hev_ico : Ico p.t₀ p.t₁ ∈ 𝓝[Icc p.t₀ p.t₁] t := by
          rw [← Ici_inter_Iio]
          exact mem_of_superset (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hlt))) fun s hs ↦ ⟨hs.1.1, hs.2⟩
        have ht_ico := (hico t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hev_ico
        exact ht_ico.congr_of_eventuallyEq hev.symm (by simp [α₁, hlt])
      · have hnhds : 𝓝[Icc p.t₀ p.t₁] p.t₁ = pure p.t₁ ⊔ 𝓝[Ico p.t₀ p.t₁] p.t₁ := by
          rw [← insert_right_Ico (le_of_lt p.t₀_lt_t₁), nhdsWithin_insert]
        have hlim_ico : Tendsto α₁ (𝓝[Ico p.t₀ p.t₁] p.t₁) (𝓝 0) := by
          rw [nhdsWithin_Ico_eq_nhdsLT p.t₀_lt_t₁]
          refine hlim_lt.congr' ?_
          filter_upwards [Ico_mem_nhdsLT p.t₀_lt_t₁] with s hs; simp [α₁, hs.2]
        have hαt₁ : α₁ p.t₁ = 0 := by simp [α₁]
        change ContinuousWithinAt α₁ (Icc p.t₀ p.t₁) p.t₁
        rw [ContinuousWithinAt, hnhds, hαt₁, tendsto_sup]
        exact ⟨by simpa [hαt₁] using tendsto_pure_nhds α₁ p.t₁, hlim_ico⟩
    exact hα₁_cont.smul continuousOn_const
  have hz₁_deriv : ∀ t ∈ Ico p.t₀ p.t₁, ∀ i : V,
      HasDerivWithinAt (fun r ↦ z₁ r i)
        (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • z₁ t i)) (Ici t) t := by
    intro t ht i
    have hpow := hasDerivWithinAt_prescribedTimeScale_rpow p.t₀ p.T₁ p.h₁ (-1) t
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-p.κ₁ * (s - p.t₀)))
        (-p.κ₁ * Real.exp (-p.κ₁ * (t - p.t₀))) (Ici t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -p.κ₁ * (s - p.t₀)) (-p.κ₁) t := by
        simpa using ((hasDerivAt_id t).sub_const p.t₀).const_mul (-p.κ₁)
      simpa [mul_comm] using hlin.exp.hasDerivWithinAt
    have hsc := (hpow.mul hexp).smul_const (gradient (f i) (x₀ i))
    have hmem : Ico t p.t₁ ∈ 𝓝[Ici t] t := by
      rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)
    have hcongr : HasDerivWithinAt (fun r ↦ z₁ r i)
        ((-1 * prescribedTimeScale p.t₀ p.T₁ p.h₁ t ^ (-1 : ℝ) *
            prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t * Real.exp (-p.κ₁ * (t - p.t₀)) +
          prescribedTimeScale p.t₀ p.T₁ p.h₁ t ^ (-1 : ℝ) *
            (-p.κ₁ * Real.exp (-p.κ₁ * (t - p.t₀)))) • gradient (f i) (x₀ i)) (Ici t) t :=
      hsc.congr_of_eventuallyEq
        (Eventually.mono hmem fun s hs ↦ by simp only [z₁, hs.2, ↓reduceIte]; rfl)
        (by simp only [z₁, ht.2, ↓reduceIte]; rfl)
    refine hcongr.congr_deriv ?_
    simp only [z₁, ht.2, ↓reduceIte, ← neg_smul, smul_smul]
    congr 1
    ring
  let x : ℝ → V → EuclideanSpace ℝ (Fin n) := fun t i ↦
    if t < p.t₁ then invGradient (f i) (z₁ t i)
    else if t < p.t₂ then y₂ (u₂ t) i
    else globalMinimizer f
  let φ : ℝ → V → EuclideanSpace ℝ (Fin n) := fun t i ↦
    if t < p.t₁ then 0
    else if t < p.t₂ then -(p.c)⁻¹ • z₂ (u₂ t) i
    else -(p.c)⁻¹ • gradient (f i) (globalMinimizer f)
  have hx_cont : ∀ i, ContinuousOn (fun t ↦ x t i) (Ici p.t₀) := fun i ↦ by
    have hcont_inv : Continuous (invGradient (f i)) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (γ i)⁻¹) fun a b ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal (γ i)⁻¹ (inv_nonneg.mpr (hf.gamma_pos i).le)] using
          norm_invGradient_sub_le (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i) a b).continuous
    have h1 : ContinuousOn (fun t ↦ invGradient (f i) (z₁ t i)) (Icc p.t₀ p.t₁) :=
      hcont_inv.comp_continuousOn ((continuousOn_pi.mp hz₁_cont) i)
    have h2 : ContinuousOn (fun t ↦ y₂ (u₂ t) i) (Ico p.t₁ p.t₂) :=
      ((continuousOn_pi.mp hy₂_cont) i).comp hu₂_cont fun t _ ↦ hu₂_nn t
    have hlim2 : Tendsto (fun t ↦ y₂ (u₂ t) i) (𝓝[<] p.t₂) (𝓝 (globalMinimizer f)) :=
      ((tendsto_pi_nhds.mp hy₂_tend) i).comp hu₂_tend
    have hx_t₁_eq : invGradient (f i) (z₁ p.t₁ i) = y₂ (u₂ p.t₁) i := by
      simp [z₁, y₂, invG, hu₂_t₁, hz₂_sol.apply_zero]
    intro t ht
    rcases lt_trichotomy t p.t₁ with hlt1 | rfl | hgt1
    · have hnhds : Iio p.t₁ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Iio_mem_nhds hlt1)
      have hmem1 : Icc p.t₀ p.t₁ ∈ 𝓝[Ici p.t₀] t :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hlt1))
      exact ((h1 t ⟨ht, hlt1.le⟩).mono_of_mem_nhdsWithin hmem1).congr_of_eventuallyEq
        (Eventually.mono hnhds fun s hs ↦ by simp [x, hs]) (by simp [x, hlt1])
    · have hleft : Tendsto (fun s ↦ x s i) (𝓝[<] p.t₁) (𝓝 (x p.t₁ i)) := by
        have hmem : Ico p.t₀ p.t₁ ∈ 𝓝[<] p.t₁ := Ico_mem_nhdsLT p.t₀_lt_t₁
        have ht1 := (h1 p.t₁ ⟨p.t₀_lt_t₁.le, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset hmem Ico_subset_Icc_self))
        rw [hx_t₁_eq] at ht1
        have heq : x p.t₁ i = y₂ (u₂ p.t₁) i := by simp [x, p.t₁_lt_t₂]
        rw [heq]
        exact ht1.congr' (Eventually.mono hmem fun s hs ↦ by simp [x, hs.2])
      have hright : Tendsto (fun s ↦ x s i) (𝓝[>] p.t₁) (𝓝 (x p.t₁ i)) := by
        have hmem : Ico p.t₁ p.t₂ ∈ 𝓝[>] p.t₁ :=
          mem_of_superset (Ioo_mem_nhdsGT p.t₁_lt_t₂) Ioo_subset_Ico_self
        have ht2 := (h2 p.t₁ ⟨le_rfl, p.t₁_lt_t₂⟩).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        have heq : x p.t₁ i = y₂ (u₂ p.t₁) i := by simp [x, p.t₁_lt_t₂]
        rw [heq]
        exact ht2.congr' (Eventually.mono (Ioo_mem_nhdsGT p.t₁_lt_t₂) fun s hs ↦ by
          simp [x, not_lt.mpr hs.1.le, hs.2])
      exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · rcases lt_trichotomy t p.t₂ with hlt2 | rfl | hgt2
      · have hnhds : Ioo p.t₁ p.t₂ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Ioo_mem_nhds hgt1 hlt2)
        have hmem2 : Ico p.t₁ p.t₂ ∈ 𝓝[Ici p.t₀] t :=
          mem_of_superset hnhds Ioo_subset_Ico_self
        exact ((h2 t ⟨hgt1.le, hlt2⟩).mono_of_mem_nhdsWithin hmem2).congr_of_eventuallyEq
          (Eventually.mono hnhds fun s hs ↦ by simp [x, not_lt.mpr hs.1.le, hs.2])
          (by simp [x, not_lt.mpr hgt1.le, hlt2])
      · have hleft : Tendsto (fun s ↦ x s i) (𝓝[<] p.t₂) (𝓝 (x p.t₂ i)) := by
          have hmem : Ioo p.t₁ p.t₂ ∈ 𝓝[<] p.t₂ := Ioo_mem_nhdsLT p.t₁_lt_t₂
          have heq : x p.t₂ i = globalMinimizer f := by simp [x, not_lt.mpr p.t₁_lt_t₂.le]
          rw [heq]
          exact hlim2.congr' (Eventually.mono hmem fun s hs ↦ by simp [x, not_lt.mpr hs.1.le, hs.2])
        have hright : Tendsto (fun s ↦ x s i) (𝓝[>] p.t₂) (𝓝 (x p.t₂ i)) := by
          have heq : x p.t₂ i = globalMinimizer f := by simp [x, not_lt.mpr p.t₁_lt_t₂.le]
          rw [heq]
          exact (tendsto_const_nhds (x := globalMinimizer f)).congr'
            (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
              simp [x, not_lt.mpr (p.t₁_lt_t₂.le.trans (le_of_lt hs)), not_lt.mpr (le_of_lt hs)])
        exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
      · have hnhds : Ioi p.t₂ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Ioi_mem_nhds hgt2)
        exact (continuousWithinAt_const (b := globalMinimizer f)).congr_of_eventuallyEq
          (Eventually.mono hnhds fun s hs ↦ by
            simp [x, not_lt.mpr (p.t₁_lt_t₂.le.trans hs.le), not_lt.mpr hs.le])
          (by simp [x, not_lt.mpr (p.t₁_lt_t₂.le.trans hgt2.le), not_lt.mpr hgt2.le])
  have hφ_cont : ∀ i, ContinuousOn (fun t ↦ φ t i) (Ici p.t₀) := fun i ↦ by
    have h2 : ContinuousOn (fun t ↦ -(p.c)⁻¹ • z₂ (u₂ t) i) (Ico p.t₁ p.t₂) :=
      (continuousOn_const (c := -(p.c)⁻¹)).smul
        (((continuousOn_pi.mp hz₂_sol.continuousOn) i).comp hu₂_cont fun t _ ↦ hu₂_nn t)
    have hlim2 : Tendsto (fun t ↦ -(p.c)⁻¹ • z₂ (u₂ t) i) (𝓝[<] p.t₂)
        (𝓝 (-(p.c)⁻¹ • gradient (f i) (globalMinimizer f))) := by
      have hy_grad : Tendsto (fun t ↦ gradient (f i) (y₂ (u₂ t) i)) (𝓝[<] p.t₂)
          (𝓝 (gradient (f i) (globalMinimizer f))) :=
        (((hf.contDiff i).gradient_right (m := 1) le_rfl).continuous.tendsto _).comp
          (((tendsto_pi_nhds.mp hy₂_tend) i).comp hu₂_tend)
      have hconst_tend := hy_grad.const_smul (-(p.c)⁻¹)
      refine hconst_tend.congr' ?_
      filter_upwards [Ico_mem_nhdsLT p.t₁_lt_t₂] with t _
      simp [y₂, invG, gradient_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)]
    intro t ht
    rcases lt_trichotomy t p.t₁ with hlt1 | rfl | hgt1
    · have hnhds : Iio p.t₁ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Iio_mem_nhds hlt1)
      exact (continuousWithinAt_const (b := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq
        (Eventually.mono hnhds fun s hs ↦ by simp [φ, hs]) (by simp [φ, hlt1])
    · have hφ_t₁_zero : φ p.t₁ i = 0 := by
        simp [φ, p.t₁_lt_t₂, hu₂_t₁, hz₂_sol.apply_zero]
      have hφ_t₁_right : φ p.t₁ i = -(p.c)⁻¹ • z₂ (u₂ p.t₁) i := by simp [φ, p.t₁_lt_t₂]
      have hleft : Tendsto (fun s ↦ φ s i) (𝓝[<] p.t₁) (𝓝 (φ p.t₁ i)) := by
        rw [hφ_t₁_zero]
        exact (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin n)))).congr'
          (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by simp [φ, hs])
      have hright : Tendsto (fun s ↦ φ s i) (𝓝[>] p.t₁) (𝓝 (φ p.t₁ i)) := by
        have hmem : Ico p.t₁ p.t₂ ∈ 𝓝[>] p.t₁ :=
          mem_of_superset (Ioo_mem_nhdsGT p.t₁_lt_t₂) Ioo_subset_Ico_self
        have ht2 := (h2 p.t₁ ⟨le_rfl, p.t₁_lt_t₂⟩).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
        rw [hφ_t₁_right]
        exact ht2.congr' (Eventually.mono (Ioo_mem_nhdsGT p.t₁_lt_t₂) fun s hs ↦ by
          simp [φ, not_lt.mpr hs.1.le, hs.2])
      exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · rcases lt_trichotomy t p.t₂ with hlt2 | rfl | hgt2
      · have hnhds : Ioo p.t₁ p.t₂ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Ioo_mem_nhds hgt1 hlt2)
        have hmem2 : Ico p.t₁ p.t₂ ∈ 𝓝[Ici p.t₀] t :=
          mem_of_superset hnhds Ioo_subset_Ico_self
        exact ((h2 t ⟨hgt1.le, hlt2⟩).mono_of_mem_nhdsWithin hmem2).congr_of_eventuallyEq
          (Eventually.mono hnhds fun s hs ↦ by simp [φ, not_lt.mpr hs.1.le, hs.2])
          (by simp [φ, not_lt.mpr hgt1.le, hlt2])
      · have hleft : Tendsto (fun s ↦ φ s i) (𝓝[<] p.t₂) (𝓝 (φ p.t₂ i)) := by
          have hmem : Ioo p.t₁ p.t₂ ∈ 𝓝[<] p.t₂ := Ioo_mem_nhdsLT p.t₁_lt_t₂
          have heq : φ p.t₂ i = -(p.c)⁻¹ • gradient (f i) (globalMinimizer f) := by
            simp [φ, not_lt.mpr p.t₁_lt_t₂.le]
          rw [heq]
          exact hlim2.congr' (Eventually.mono hmem fun s hs ↦ by simp [φ, not_lt.mpr hs.1.le, hs.2])
        have hright : Tendsto (fun s ↦ φ s i) (𝓝[>] p.t₂) (𝓝 (φ p.t₂ i)) := by
          have heq : φ p.t₂ i = -(p.c)⁻¹ • gradient (f i) (globalMinimizer f) := by
            simp [φ, not_lt.mpr p.t₁_lt_t₂.le]
          rw [heq]
          exact (tendsto_const_nhds
            (x := -(p.c)⁻¹ • gradient (f i) (globalMinimizer f))).congr'
            (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
              simp [φ, not_lt.mpr (p.t₁_lt_t₂.le.trans (le_of_lt hs)), not_lt.mpr (le_of_lt hs)])
        exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
      · have hnhds : Ioi p.t₂ ∈ 𝓝[Ici p.t₀] t := nhdsWithin_le_nhds (Ioi_mem_nhds hgt2)
        exact (continuousWithinAt_const
          (b := -(p.c)⁻¹ • gradient (f i) (globalMinimizer f))).congr_of_eventuallyEq
          (Eventually.mono hnhds fun s hs ↦ by
            simp [φ, not_lt.mpr (p.t₁_lt_t₂.le.trans hs.le), not_lt.mpr hs.le])
          (by simp [φ, not_lt.mpr (p.t₁_lt_t₂.le.trans hgt2.le), not_lt.mpr hgt2.le])
  have hx_init : x p.t₀ = x₀ := by
    ext i
    simp [x, p.t₀_lt_t₁, z₁, prescribedTimeScale_self p.hT₁,
      invGradient_gradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)]
  have hφ_init : φ p.t₀ = 0 := by
    ext i; simp [φ, p.t₀_lt_t₁]
  have hx_deriv : ∀ t ∈ Ici p.t₀, ∀ i,
      HasDerivWithinAt (fun r ↦ x r i) (msPTZGSStateRHS A f p t (x t) (φ t) i) (Ici t) t := by
    intro t ht i
    by_cases ht1 : t < p.t₁
    · have hmem : Ico t p.t₁ ∈ 𝓝[Ici t] t := by
        rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht1)
      have hfd := hasFDerivAt_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)
        (z₁ t i)
      have hz_d := hz₁_deriv t ⟨ht, ht1⟩ i
      have hcomp := hfd.comp_hasDerivWithinAt t hz_d
      have hcongr : HasDerivWithinAt (fun r ↦ x r i)
          ((hessianInv (f i) (invGradient (f i) (z₁ t i)))
            (-((p.κ₁ + prescribedTimeLogRate p.t₀ p.T₁ p.h₁ t) • z₁ t i))) (Ici t) t :=
        hcomp.congr_of_eventuallyEq
          (Eventually.mono hmem fun s hs ↦ by simp only [x, hs.2, ↓reduceIte]; rfl)
          (by simp only [x, ht1, ↓reduceIte]; rfl)
      refine hcongr.congr_deriv ?_
      have hrate2 : prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t = 0 :=
        prescribedTimeLogRate_apply_of_notMem fun hmem' ↦ (not_le_of_gt ht1) hmem'.1
      have hx_eq : x t = fun j ↦ invGradient (f j) (z₁ t j) := by
        ext j k; simp [x, ht1]
      have hs_eq : msPTZGSSlidingSurface f p.c (x t) (φ t) i = z₁ t i := by
        simp [msPTZGSSlidingSurface_apply, x, φ, ht1,
          gradient_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)]
      rw [msPTZGSStateRHS_def, hrate2, mul_zero, zero_smul, sub_zero, hs_eq, hx_eq]
    · push Not at ht1
      by_cases ht2 : t < p.t₂
      · have hmem : Ico t p.t₂ ∈ 𝓝[Ici t] t := by
          rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht2)
        have hcomp_z : HasDerivWithinAt (fun r ↦ z₂ (u₂ r) i)
            ((prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • F₂ (u₂ t) (z₂ (u₂ t)) i) (Ici t) t := by
          have hz_at := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n)) i).hasFDerivAt.comp_hasDerivWithinAt
            (u₂ t) (hz₂_sol.hasDerivWithinAt (hu₂_nn t)))
          have hu_d := hu₂_deriv t ⟨ht1, ht2⟩
          have hmaps : MapsTo u₂ (Ico t p.t₂) (Ici (0 : ℝ)) := fun r _ ↦ hu₂_nn r
          have hc : HasDerivWithinAt (fun r ↦ z₂ (u₂ r) i)
              ((prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • F₂ (u₂ t) (z₂ (u₂ t)) i) (Ico t p.t₂) t :=
            (hz_at.scomp t (hu_d.mono Ico_subset_Ici_self) hmaps).congr_deriv rfl
          exact hc.mono_of_mem_nhdsWithin hmem
        have hfd := hasFDerivAt_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i)
          (z₂ (u₂ t) i)
        have hcomp_x := hfd.comp_hasDerivWithinAt t hcomp_z
        have hcongr : HasDerivWithinAt (fun r ↦ x r i)
            ((hessianInv (f i) (invGradient (f i) (z₂ (u₂ t) i)))
              ((prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • F₂ (u₂ t) (z₂ (u₂ t)) i)) (Ici t) t :=
          hcomp_x.congr_of_eventuallyEq
            (Eventually.mono hmem fun s hs ↦ by
              simp only [x, not_lt.mpr (ht1.trans hs.1), hs.2, ↓reduceIte, y₂, invG]; rfl)
            (by simp only [x, not_lt.mpr ht1, ht2, ↓reduceIte, y₂, invG]; rfl)
        refine hcongr.congr_deriv ?_
        have hs_eq : msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0 := by
          have hpc : p.c ≠ 0 := p.hc.ne'
          simp [msPTZGSSlidingSurface_apply, x, φ, y₂, invG, not_lt.mpr ht1, ht2,
            gradient_invGradient (hf.contDiff i) (hf.gamma_pos i) (hf.hessian_ge i),
            smul_smul, mul_inv_cancel₀ hpc]
        have hx_eq : x t = y₂ (u₂ t) := by
          ext j k; simp [x, not_lt.mpr ht1, ht2]
        rw [msPTZGSStateRHS_def, hs_eq, smul_zero, neg_zero, zero_sub, hx_eq]
        simp only [y₂, invG]
        congr 1
        dsimp [F₂, y₂]
        rw [← neg_smul, smul_smul]
        congr 1
        ring
      · push Not at ht2
        have hmem : Ici t ∈ 𝓝[Ici t] t := self_mem_nhdsWithin
        have hcongr : HasDerivWithinAt (fun r ↦ x r i) 0 (Ici t) t :=
          (hasDerivWithinAt_const t (Ici t) (globalMinimizer f)).congr_of_eventuallyEq
            (Eventually.mono hmem fun s hs ↦ by
              simp only [x, not_lt.mpr (ht1.trans hs), not_lt.mpr (ht2.trans hs), ↓reduceIte])
            (by simp only [x, not_lt.mpr ht1, not_lt.mpr ht2, ↓reduceIte])
        refine hcongr.congr_deriv ?_
        have hs_eq : msPTZGSSlidingSurface f p.c (x t) (φ t) i = 0 := by
          have hpc : p.c ≠ 0 := p.hc.ne'
          simp [msPTZGSSlidingSurface_apply, x, φ, not_lt.mpr ht1, not_lt.mpr ht2,
            smul_smul, mul_inv_cancel₀ hpc]
        have hrate2 : prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t = 0 :=
          prescribedTimeLogRate_apply_of_notMem fun hmem' ↦ (not_lt_of_ge ht2) hmem'.2
        have hlap0 : weightedVecLap A (x t) i = 0 := by
          have hx_const : x t = fun _ ↦ globalMinimizer f := by
            ext j k; simp [x, not_lt.mpr ht1, not_lt.mpr ht2]
          simp [hx_const, weightedVecLap_apply]
        rw [msPTZGSStateRHS_def, hs_eq, hrate2, hlap0, smul_zero, neg_zero, smul_zero, sub_zero,
          map_zero]
  have hφ_deriv : ∀ t ∈ Ici p.t₀, ∀ i,
      HasDerivWithinAt (fun r ↦ φ r i) (msPTZGSPhiRHS A p t (x t) i) (Ici t) t := by
    intro t ht i
    by_cases ht1 : t < p.t₁
    · have hmem : Ico t p.t₁ ∈ 𝓝[Ici t] t := by
        rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht1)
      have hcongr : HasDerivWithinAt (fun r ↦ φ r i) 0 (Ici t) t :=
        (hasDerivWithinAt_const t (Ici t) (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq
          (Eventually.mono hmem fun s hs ↦ by simp only [φ, hs.2, ↓reduceIte])
          (by simp only [φ, ht1, ↓reduceIte])
      refine hcongr.congr_deriv ?_
      have hrate2 : prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t = 0 :=
        prescribedTimeLogRate_apply_of_notMem fun hmem' ↦ (not_le_of_gt ht1) hmem'.1
      simp [msPTZGSPhiRHS_def, hrate2]
    · push Not at ht1
      by_cases ht2 : t < p.t₂
      · have hmem : Ico t p.t₂ ∈ 𝓝[Ici t] t := by
          rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht2)
        have hcomp_z : HasDerivWithinAt (fun r ↦ z₂ (u₂ r) i)
            ((prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • F₂ (u₂ t) (z₂ (u₂ t)) i) (Ici t) t := by
          have hz_at := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin n)) i).hasFDerivAt.comp_hasDerivWithinAt
            (u₂ t) (hz₂_sol.hasDerivWithinAt (hu₂_nn t)))
          have hu_d := hu₂_deriv t ⟨ht1, ht2⟩
          have hmaps : MapsTo u₂ (Ico t p.t₂) (Ici (0 : ℝ)) := fun r _ ↦ hu₂_nn r
          have hc : HasDerivWithinAt (fun r ↦ z₂ (u₂ r) i)
              ((prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • F₂ (u₂ t) (z₂ (u₂ t)) i) (Ico t p.t₂) t :=
            (hz_at.scomp t (hu_d.mono Ico_subset_Ici_self) hmaps).congr_deriv rfl
          exact hc.mono_of_mem_nhdsWithin hmem
        have hcongr : HasDerivWithinAt (fun r ↦ φ r i)
            (-(p.c)⁻¹ • ((prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t) • F₂ (u₂ t) (z₂ (u₂ t)) i))
            (Ici t) t :=
          (hcomp_z.const_smul (-(p.c)⁻¹)).congr_of_eventuallyEq
            (Eventually.mono hmem fun s hs ↦ by
              simp only [φ, not_lt.mpr (ht1.trans hs.1), hs.2, ↓reduceIte]; rfl)
            (by simp only [φ, not_lt.mpr ht1, ht2, ↓reduceIte]; rfl)
        refine hcongr.congr_deriv ?_
        have hx_eq : x t = y₂ (u₂ t) := by
          ext j k; simp [x, not_lt.mpr ht1, ht2]
        rw [msPTZGSPhiRHS_def, hx_eq]
        dsimp [F₂, y₂]
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [p.hc.ne']
      · push Not at ht2
        have hmem : Ici t ∈ 𝓝[Ici t] t := self_mem_nhdsWithin
        have hcongr : HasDerivWithinAt (fun r ↦ φ r i) 0 (Ici t) t :=
          (hasDerivWithinAt_const t (Ici t)
              (-(p.c)⁻¹ • gradient (f i) (globalMinimizer f))).congr_of_eventuallyEq
            (Eventually.mono hmem fun s hs ↦ by
              simp only [φ, not_lt.mpr (ht1.trans hs), not_lt.mpr (ht2.trans hs), ↓reduceIte])
            (by simp only [φ, not_lt.mpr ht1, not_lt.mpr ht2, ↓reduceIte])
        refine hcongr.congr_deriv ?_
        have hrate2 : prescribedTimeLogRate p.t₁ p.T₂ p.h₂ t = 0 :=
          prescribedTimeLogRate_apply_of_notMem fun hmem' ↦ (not_lt_of_ge ht2) hmem'.2
        simp [msPTZGSPhiRHS_def, hrate2]
  exact ⟨x, φ, hx_cont, hφ_cont, hx_init, hφ_init, hx_deriv, hφ_deriv⟩

/-- End-to-end multi-stage prescribed-time global optimization: for any connected undirected
weighted graph `A`, local objectives `f` satisfying `LocalObjectiveAssumptions`, tuning parameters
`p : MSPTZGSParams`, and arbitrary initial states `x₀`, there exists a global MS-PTZGS trajectory
`(x, φ)` starting at `(x₀, 0)` such that every agent's state `x t i` converges to the unique global
minimizer `globalMinimizer f` of `globalObjective f` as `t → (t₀ + T₁ + T₂)⁻` and equals
`globalMinimizer f` for all `t ≥ t₀ + T₁ + T₂`. -/
theorem exists_msPTZGS_convergent_trajectory {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (hf : LocalObjectiveAssumptions f γ ψ Γ) (p : MSPTZGSParams)
    (x₀ : V → EuclideanSpace ℝ (Fin n)) :
    ∃ x φ : ℝ → V → EuclideanSpace ℝ (Fin n),
      IsMSPTZGSTrajectory A f p x₀ x φ ∧
      IsMinOn (globalObjective f) univ (globalMinimizer f) ∧
      ∀ i : V,
        Tendsto (fun t ↦ x t i) (𝓝[<] p.t₂) (𝓝 (globalMinimizer f)) ∧
        ∀ t ∈ Ici p.t₂, x t i = globalMinimizer f := by
  have : Nonempty V := hG.nonempty
  obtain ⟨x, φ, htraj⟩ := exists_msPTZGSTrajectory hG hf p x₀
  exact ⟨x, φ, htraj, (globalMinimizer_spec hf).1, fun i ↦
    msPTZGS_prescribedTime_convergence hG hf htraj i⟩

end GlobalExistence

end Papers.arxiv_2310_18915
