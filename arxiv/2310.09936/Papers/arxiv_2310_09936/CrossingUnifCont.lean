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
public import Papers.arxiv_2310_09936.LyapunovNorm
public import Papers.arxiv_2310_09936.LyapunovDecay
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingBounds
public import Papers.arxiv_2310_09936.CrossingMaps
public import Papers.arxiv_2310_09936.CrossingAsymptotics
public import Papers.arxiv_2310_09936.CrossingLipschitz

/-!
# Uniform-in-Time Continuity of Crossing Maps

This module establishes local uniform-in-time Lipschitz bounds away from zero and global
uniform-in-time continuity for `crossG` and `crossH`, for Álvaro Castañeda and Fernanda Torres,
*A nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.crossH_lipschitz_near`,
  `Papers.arxiv_2310_09936.crossG_lipschitz_near`: uniform-in-time local Lipschitz bounds away
  from zero.
* `Papers.arxiv_2310_09936.crossG_uniformInTimeContinuous`,
  `Papers.arxiv_2310_09936.crossH_uniformInTimeContinuous`: uniform-in-time continuity of
  `crossG` and `crossH`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Uniform-in-time local Lipschitz bound for `crossH` away from `0`. -/
theorem crossH_lipschitz_near {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) {x₀ : Vec n} (hx₀ : x₀ ≠ 0) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, ∀ x : Vec n, ‖x - x₀‖ < r →
      ‖crossH A f₀ α ε δ m t x - crossH A f₀ α ε δ m t x₀‖ ≤ L * ‖x - x₀‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hγ₀ := ((satisfiesP2_iff f₀ γ₀).mp hP2).2.1
  have hMα : 0 ≤ max M α := le_trans hα.le (le_max_right M α)
  exact cross_flow_lipschitz_near hA.continuous_A.continuousOn hε hphi hδα hm
    (crossH A f₀ α ε δ m) (fun u t x ↦ phiExt A α ε u t x) (yFlow A f₀ α ε) (tauX A α ε δ m)
    hMα (add_nonneg hMα hγ₀) (by positivity : 0 < 2 * (m : ℝ) * δ)
    (fun t x hx ↦ crossH_of_ne_zero A f₀ α ε δ m t hx)
    (yFlow_self A f₀ α ε) (yFlow_comp hA.continuous_A.continuousOn hP2 hε)
    (phiExt_norm_le_exp_all hA hα hε)
    (fun u t x₁ x₂ ↦ by rw [← map_sub]; exact phiExt_norm_le_exp_all hA hα hε u t (x₁ - x₂))
    (dist_yFlow_le_exp hA hP2 hα hε) (fun hT ↦ phiExt_sub_time_le hA hα hε hT)
    (fun hT ↦ yFlow_sub_time_le hA hP2 hf0 hα hε hT)
    (fun hr₁ hr₁₂ ↦ tauX_sub_abs_le hA hα hε hphi hδ0 hδα hm hr₁ hr₁₂)
    (fun t _ hx ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hx)
    (fun t x s₁ s₂ hs ↦ by
      simpa [mul_assoc] using
        lyapJ_linear_decay_le hA.continuous_A.continuousOn hε hphi hδα hm hs t x)
    hx₀

/-- Uniform-in-time local Lipschitz bound for `crossG` away from `0`. -/
theorem crossG_lipschitz_near {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    {η₀ : Vec n} (hη₀ : η₀ ≠ 0) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, ∀ η : Vec n, ‖η - η₀‖ < r →
      ‖crossG A f₀ α ε δ m t η - crossG A f₀ α ε δ m t η₀‖ ≤ L * ‖η - η₀‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hγ₀ := ((satisfiesP2_iff f₀ γ₀).mp hP2).2.1
  have hMα : 0 ≤ max M α := le_trans hα.le (le_max_right M α)
  exact cross_flow_lipschitz_near hA.continuous_A.continuousOn hε hphi hδα hm
    (crossG A f₀ α ε δ m) (yFlow A f₀ α ε) (fun s r y ↦ phiExt A α ε s r y) (tauY A f₀ α ε δ m)
    (add_nonneg hMα hγ₀) hMα (mul_pos (by positivity : 0 < 2 * (m : ℝ)) hδm)
    (fun t η hη ↦ crossG_of_ne_zero A f₀ α ε δ m t hη)
    (fun s y ↦ by rw [phiExt_self hA.continuous_A.continuousOn hε s, ContinuousLinearMap.id_apply])
    (fun s r q y ↦ phiExt_apply_comp hA.continuous_A.continuousOn hε s r q y)
    (yFlow_norm_le_exp_all hA hP2 hf0 hα hε) (dist_yFlow_le_exp hA hP2 hα hε)
    (fun s r y₁ y₂ ↦ by rw [← map_sub]; exact phiExt_norm_le_exp_all hA hα hε s r (y₁ - y₂))
    (fun hT ↦ yFlow_sub_time_le hA hP2 hf0 hα hε hT) (fun hT ↦ phiExt_sub_time_le hA hα hε hT)
    (fun hr₁ hr₁₂ ↦ tauY_sub_abs_le hA hP2 hf0 hα hε hphi hδα hm hδm hr₁ hr₁₂)
    (fun t _ hη ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hη)
    (fun t η s₁ s₂ hs ↦ by
      simpa [mul_assoc] using
        lyapJ_nonlinear_decay_le hA hP2 hf0 hα hε hphi hδα hm hs t η)
    hη₀

private lemma unifCont_of_zero_and_lip {n : ℕ} (F : ℝ → Vec n → Vec n) (hF0 : ∀ t : ℝ, F t 0 = 0)
    (htend : ∀ {ρ : ℝ}, 0 < ρ → ∃ r > 0, ∀ x : Vec n, ‖x‖ < r → ∀ t : ℝ, ‖F t x‖ < ρ)
    (hlip : ∀ {x₀ : Vec n}, x₀ ≠ 0 → ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, ∀ x : Vec n,
      ‖x - x₀‖ < r → ‖F t x - F t x₀‖ ≤ L * ‖x - x₀‖) :
    IsUniformInTimeContinuous F := by
  rw [isUniformInTimeContinuous_iff]
  intro x₀ ρ hρ
  by_cases hx₀ : x₀ = 0
  · subst hx₀; obtain ⟨r, hr, hb⟩ := htend hρ
    exact ⟨r, hr, fun x hx t _ ↦ by
      simpa only [sub_zero, hF0 t] using hb x (by simpa only [sub_zero] using hx) t⟩
  · obtain ⟨r, hr, L, hL, hl⟩ := hlip hx₀
    refine ⟨min r (ρ / (L + 1)), lt_min hr (div_pos hρ (by positivity)), fun x hx t _ ↦ ?_⟩
    calc ‖F t x - F t x₀‖ ≤ L * ‖x - x₀‖ := hl t x (hx.trans_le (min_le_left _ _))
      _ ≤ (L + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ρ / (L + 1)) :=
          mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) (by positivity)
      _ = ρ := mul_div_cancel₀ ρ (by positivity)

/-- Uniform-in-time continuity of `crossG` at every `η₀ : Vec n`. -/
theorem crossG_uniformInTimeContinuous {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    IsUniformInTimeContinuous (crossG A f₀ α ε δ m) :=
  unifCont_of_zero_and_lip (crossG A f₀ α ε δ m) (crossG_zero A f₀ α ε δ m)
    (fun hρ ↦ crossG_tendsto_zero_unif hA hP2 hf0 hα hε hphi hδα hm hδm hρ)
    (fun hη₀ ↦ crossG_lipschitz_near hA hP2 hf0 hα hε hphi hδα hm hδm hη₀)

/-- Uniform-in-time continuity of `crossH` at every `ξ₀ : Vec n`. -/
theorem crossH_uniformInTimeContinuous {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    IsUniformInTimeContinuous (crossH A f₀ α ε δ m) :=
  unifCont_of_zero_and_lip (crossH A f₀ α ε δ m) (crossH_zero A f₀ α ε δ m)
    (fun hρ ↦ crossH_tendsto_zero_unif hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm hρ)
    (fun hξ₀ ↦ crossH_lipschitz_near hA hP2 hf0 hα hε hphi hδ0 hδα hm hξ₀)

end Papers.arxiv_2310_09936

end
