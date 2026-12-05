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
# Abstract Flow-Conjugacy Solution Mapping on `ℝ⁺`

This module proves abstract half-line solution-mapping lemmas `flowConj_maps_lin_to_nonlin` and
`flowConj_maps_nonlin_to_lin` for any pair of maps conjugated to `(phiExt, yFlow)` from `t = 0`
and locally Lipschitz at `t = 0`, used by both the crossing-time maps (`crossH`, `crossG`) and the
smoothed `C^r` conjugacy maps in Section 5 of Álvaro Castañeda and Fernanda Torres, *A
nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.flowConj_maps_lin_to_nonlin`: abstract linear-to-nonlinear solution
  mapping on `ℝ⁺`.
* `Papers.arxiv_2310_09936.flowConj_maps_nonlin_to_lin`: abstract nonlinear-to-linear solution
  mapping on `ℝ⁺`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma phiExt_apply_inv_local {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    phiExt A α ε t s (phiExt A α ε s t ξ) = ξ := by
  have h1 := congr_arg (fun L : LinOp n ↦ L ξ) (phiExt_comp (α := α) hA hε t s t)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1, phiExt_self hA hε t, ContinuousLinearMap.id_apply]

/-- Any map `H` intertwined with `phiExt` and `yFlow` from `t = 0` that is locally Lipschitz at
`t = 0` sends linear solutions on `ℝ⁺` to nonlinear solutions on `ℝ⁺`. -/
theorem flowConj_maps_lin_to_nonlin {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε γ₀ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hα : 0 < α) (hε : 0 < ε) {H : ℝ → Vec n → Vec n}
    (hH_conj : ∀ s : ℝ, ∀ x : Vec n, H s (phiExt A α ε s 0 x) = yFlow A f₀ α ε s 0 (H 0 x))
    (hH_lip : ∀ x₀ : Vec n, ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Vec n, ‖x - x₀‖ < r →
      ‖H 0 x - H 0 x₀‖ ≤ L * ‖x - x₀‖) :
    MapsSolutions A (fun _ _ ↦ 0) f₀ H := by
  have hγ₀ := ((satisfiesP2_iff f₀ γ₀).mp hP2).2.1
  have hMα : 0 ≤ max M α := le_trans hα.le (le_max_right M α)
  refine (mapsSolutions_iff _ _ _ _).mpr fun x hx t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · set z : ℝ → Vec n := fun s ↦ phiExt A α ε 0 s (x s)
    have hz0 : z 0 = x 0 := by simp [z, phiExt_self hA.continuous_A.continuousOn hε 0]
    have hz_deriv : HasDerivAt z 0 0 := by
      have hx0 := hx 0 le_rfl; rw [add_zero] at hx0
      refine (hasDerivAt_phiExt_apply_fun hA.continuous_A.continuousOn hε hx0).congr_deriv ?_
      rw [extA_of_nonneg A α ε le_rfl, sub_self, map_zero]
    obtain ⟨r, hr, L, hL, hlip⟩ := hH_lip (x 0)
    set e : ℝ → Vec n := fun s ↦ H s (x s) - yFlow A f₀ α ε s 0 (H 0 (x 0))
    have he_deriv : HasDerivAt e 0 0 := by
      refine hasDerivAt_zero_of_norm_le (C := Real.exp (max M α + γ₀) * L)
        (mul_nonneg (Real.exp_pos _).le hL) hz0 hz_deriv (by simp [e]) ?_
      have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ 1 ∧ ‖z s - x 0‖ < r :=
        (Eventually.mono (Metric.ball_mem_nhds 0 zero_lt_one) fun s hs ↦ by
          rw [Real.dist_eq, sub_zero] at hs; exact hs.le).and
          (Eventually.mono (hz_deriv.continuousAt.tendsto.eventually
            (hz0 ▸ Metric.ball_mem_nhds (x 0) hr)) fun s hs ↦ by
            rw [dist_eq_norm, hz0] at hs; exact hs)
      filter_upwards [hnear] with s ⟨hs1, hs_lip⟩
      have hxs : H s (x s) = yFlow A f₀ α ε s 0 (H 0 (z s)) := by
        have h := hH_conj s (z s)
        rwa [phiExt_apply_inv_local hA.continuous_A.continuousOn hε s 0 (x s)] at h
      have hdy := dist_yFlow_le_exp hA hP2 hα hε s 0 (H 0 (z s)) (H 0 (x 0))
      have hexp : Real.exp ((max M α + γ₀) * |s - 0|) ≤ Real.exp (max M α + γ₀) := by
        refine Real.exp_le_exp.mpr ?_
        rw [sub_zero]; exact mul_le_of_le_one_right (add_nonneg hMα hγ₀) hs1
      rw [show e s = yFlow A f₀ α ε s 0 (H 0 (z s)) - yFlow A f₀ α ε s 0 (H 0 (x 0)) from by
        dsimp [e]; rw [hxs]]
      calc ‖yFlow A f₀ α ε s 0 (H 0 (z s)) - yFlow A f₀ α ε s 0 (H 0 (x 0))‖
          ≤ ‖H 0 (z s) - H 0 (x 0)‖ * Real.exp ((max M α + γ₀) * |s - 0|) := hdy
        _ ≤ (L * ‖z s - x 0‖) * Real.exp (max M α + γ₀) :=
            mul_le_mul (hlip (z s) hs_lip) hexp (Real.exp_pos _).le
              (mul_nonneg hL (norm_nonneg _))
        _ = (Real.exp (max M α + γ₀) * L) * ‖z s - x 0‖ := by ring
    have hd_y := hasDerivAt_yFlow (α := α) hA.continuous_A.continuousOn hP2 hε 0 0 (H 0 (x 0))
    rw [extA_of_nonneg A α ε le_rfl, extF_of_nonneg f₀ ε le_rfl, yFlow_self] at hd_y
    refine ((he_deriv.add hd_y).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [e])
  · have hd := hasDerivAt_yFlow (α := α) hA.continuous_A.continuousOn hP2 hε t 0 (H 0 (x 0))
    have heq_t : yFlow A f₀ α ε t 0 (H 0 (x 0)) = H t (x t) := by
      rw [← hH_conj t (x 0), ← phiExt_eq_of_hasDerivAt_Ici hA.continuous_A.continuousOn hε hx
        ht_pos.le]
    rw [extA_of_nonneg A α ε ht_pos.le, extF_of_nonneg f₀ ε ht_pos.le, heq_t] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    rw [← hH_conj s (x 0), ← phiExt_eq_of_hasDerivAt_Ici hA.continuous_A.continuousOn hε hx hs.le]

end Papers.arxiv_2310_09936

end
