module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.FlowUniqueness

/-!
# Abstract Nonlinear-to-Linear Flow-Conjugacy Mapping on `ℝ⁺`

This module proves `flowConj_maps_nonlin_to_lin` for any map conjugated from `yFlow` to `phiExt`
at `t = 0` and locally Lipschitz at `t = 0`, for Álvaro Castañeda and Fernanda Torres, *A
nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.flowConj_maps_nonlin_to_lin`: abstract nonlinear-to-linear solution
  mapping on `ℝ⁺`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma phiExt_apply_inv_nonlin {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    phiExt A α ε t s (phiExt A α ε s t ξ) = ξ := by
  have h1 := congr_arg (fun L : LinOp n ↦ L ξ) (phiExt_comp (α := α) hA hε t s t)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1, phiExt_self hA hε t, ContinuousLinearMap.id_apply]

/-- Any map `G` intertwined with `yFlow` and `phiExt` from `t = 0` that is locally Lipschitz at
`t = 0` sends nonlinear solutions on `ℝ⁺` to linear solutions on `ℝ⁺`. -/
theorem flowConj_maps_nonlin_to_lin {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε γ₀ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hα : 0 < α) (hε : 0 < ε) {G : ℝ → Vec n → Vec n}
    (hG_conj : ∀ s : ℝ, ∀ y : Vec n, G s (yFlow A f₀ α ε s 0 y) = phiExt A α ε s 0 (G 0 y))
    (hG_lip : ∀ y₀ : Vec n, ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ y : Vec n, ‖y - y₀‖ < r →
      ‖G 0 y - G 0 y₀‖ ≤ L * ‖y - y₀‖) :
    MapsSolutions A f₀ (fun _ _ ↦ 0) G := by
  have hγ₀ := ((satisfiesP2_iff f₀ γ₀).mp hP2).2.1
  have hMα : 0 ≤ max M α := le_trans hα.le (le_max_right M α)
  refine (mapsSolutions_iff _ _ _ _).mpr fun y hy t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · set z : ℝ → Vec n := fun s ↦ y s - yFlow A f₀ α ε s 0 (y 0)
    have hz0 : z 0 = 0 := by simp [z]
    have hz_deriv : HasDerivAt z 0 0 := by
      have hd_y := hasDerivAt_yFlow (α := α) hA.continuous_A.continuousOn hP2 hε 0 0 (y 0)
      rw [extA_of_nonneg A α ε le_rfl, extF_of_nonneg f₀ ε le_rfl, yFlow_self] at hd_y
      exact ((hy 0 le_rfl).fun_sub hd_y).congr_deriv (sub_self _)
    obtain ⟨r, hr, L, hL, hlip⟩ := hG_lip (y 0)
    let E₂ : ℝ := Real.exp (max M α + γ₀)
    set e : ℝ → Vec n := fun s ↦ G s (y s) - phiExt A α ε s 0 (G 0 (y 0))
    have he_deriv : HasDerivAt e 0 0 := by
      refine hasDerivAt_zero_of_norm_le (C := Real.exp (max M α) * (L * E₂))
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg hL (Real.exp_pos _).le))
        hz0 hz_deriv (by simp [e, phiExt_self hA.continuous_A.continuousOn hε 0]) ?_
      have hcont : ContinuousAt (fun s ↦ E₂ * ‖z s‖) 0 :=
        continuousAt_const.mul hz_deriv.continuousAt.norm
      have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ 1 ∧ E₂ * ‖z s‖ < r :=
        (Eventually.mono (Metric.ball_mem_nhds 0 zero_lt_one) fun s hs ↦ by
          rw [Real.dist_eq, sub_zero] at hs; exact hs.le).and
          (Eventually.mono (hcont.tendsto.eventually
            (Iio_mem_nhds (by rw [hz0, norm_zero, mul_zero]; exact hr))) fun s hs ↦ hs)
      filter_upwards [hnear] with s ⟨hs1, hs_lip⟩
      have hys : G s (y s) = phiExt A α ε s 0 (G 0 (yFlow A f₀ α ε 0 s (y s))) := by
        have h := hG_conj s (yFlow A f₀ α ε 0 s (y s))
        rwa [yFlow_comp hA.continuous_A.continuousOn hP2 hε s 0 s (y s), yFlow_self] at h
      have hdw : ‖yFlow A f₀ α ε 0 s (y s) - y 0‖ ≤ E₂ * ‖z s‖ := by
        have hy0 : y 0 = yFlow A f₀ α ε 0 s (yFlow A f₀ α ε s 0 (y 0)) := by
          rw [yFlow_comp hA.continuous_A.continuousOn hP2 hε 0 s 0 (y 0), yFlow_self]
        have hd := dist_yFlow_le_exp hA hP2 hα hε 0 s (y s) (yFlow A f₀ α ε s 0 (y 0))
        have hexp : Real.exp ((max M α + γ₀) * |0 - s|) ≤ E₂ := by
          refine Real.exp_le_exp.mpr ?_
          rw [zero_sub, abs_neg]; exact mul_le_of_le_one_right (add_nonneg hMα hγ₀) hs1
        rw [← hy0] at hd
        exact hd.trans ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hexp1 : Real.exp (max M α * |s - 0|) ≤ Real.exp (max M α) := by
        refine Real.exp_le_exp.mpr ?_
        rw [sub_zero]; exact mul_le_of_le_one_right hMα hs1
      have hphi_bd : ‖phiExt A α ε s 0 (G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0))‖ ≤
          ‖G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0)‖ * Real.exp (max M α * |s - 0|) := by
        have hlow := norm_phiExt_ge_exp hA hα hε 0 s
          (phiExt A α ε s 0 (G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0)))
        rw [phiExt_apply_inv_nonlin hA.continuous_A.continuousOn hε 0 s _, abs_sub_comm] at hlow
        calc ‖phiExt A α ε s 0 _‖
            = (‖phiExt A α ε s 0 _‖ * Real.exp (-(max M α) * |s - 0|)) *
                Real.exp (max M α * |s - 0|) := by rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ ‖G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0)‖ *
                Real.exp (max M α * |s - 0|) :=
              mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le
      rw [show e s = phiExt A α ε s 0 (G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0)) from by
        dsimp [e]; rw [hys, ← map_sub]]
      calc ‖phiExt A α ε s 0 (G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0))‖
          ≤ ‖G 0 (yFlow A f₀ α ε 0 s (y s)) - G 0 (y 0)‖ * Real.exp (max M α * |s - 0|) := hphi_bd
        _ ≤ (L * ‖yFlow A f₀ α ε 0 s (y s) - y 0‖) * Real.exp (max M α) :=
            mul_le_mul (hlip _ (hdw.trans_lt hs_lip)) hexp1 (Real.exp_pos _).le
              (mul_nonneg hL (norm_nonneg _))
        _ ≤ (L * (E₂ * ‖z s‖)) * Real.exp (max M α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdw hL) (Real.exp_pos _).le
        _ = (Real.exp (max M α) * (L * E₂)) * ‖z s - 0‖ := by rw [sub_zero]; ring
    have hd_x := hasDerivAt_phiExt_left (α := α) hA.continuous_A.continuousOn hε 0 0 (G 0 (y 0))
    rw [extA_of_nonneg A α ε le_rfl, phiExt_self hA.continuous_A.continuousOn hε 0,
      ContinuousLinearMap.id_apply] at hd_x
    refine ((he_deriv.add hd_x).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [e])
  · have hd := hasDerivAt_phiExt_left (α := α) hA.continuous_A.continuousOn hε t 0 (G 0 (y 0))
    have heq_t : phiExt A α ε t 0 (G 0 (y 0)) = G t (y t) := by
      rw [← hG_conj t (y 0), ← yFlow_eq_of_hasDerivAt_Ici hA hP2 hε hy ht_pos.le]
    rw [extA_of_nonneg A α ε ht_pos.le, heq_t, ← add_zero (A t (G t (y t)))] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    rw [← hG_conj s (y 0), ← yFlow_eq_of_hasDerivAt_Ici hA hP2 hε hy hs.le]

end Papers.arxiv_2310_09936

end
