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

public import Papers.arxiv_2310_09936.CrossingMaps

/-!
# Uniform Convergence at Zero and Coercivity of Crossing Maps

This module proves uniform-in-time convergence to zero and uniform-in-time coercivity for the
crossing homeomorphisms `crossG` and `crossH` for Álvaro Castañeda and Fernanda Torres, *A
nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.crossG_tendsto_zero_unif`,
  `Papers.arxiv_2310_09936.crossH_tendsto_zero_unif`: uniform-in-time continuity at `0`.
* `Papers.arxiv_2310_09936.crossG_coercive_unif`,
  `Papers.arxiv_2310_09936.crossH_coercive_unif`: uniform-in-time coercivity at `∞`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma cross_tendsto_zero_unif {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (F : ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ) (z : ℝ → Vec n → Vec n) {β : ℝ} (hβ : 0 < β)
    (hF0 : ∀ t : ℝ, F t 0 = 0)
    (hF_bd : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → τ t x ≤ t →
      ‖F t x‖ ≤ K_ext * ‖z t x‖ * Real.exp (-β * (t - τ t x)))
    (hz : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (z t x) = 1)
    (hτ : ∀ R : ℝ, ∃ r > 0, ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → ‖x‖ < r → τ t x - t < -R)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ x : Vec n, ‖x‖ < r → ∀ t : ℝ, ‖F t x‖ < ρ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hK1 : 1 ≤ K_ext := one_le_K_ext_of_bound hA hε hphi
  have hMδ : 0 < max M α - δ := by linarith [le_max_right M α]
  let C₁ : ℝ := ((2 * (m : ℝ)) * (max M α - δ)) ^ (1 / (2 * (m : ℝ)))
  have hC1 : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨R, _, hexpR⟩ := exists_exp_neg_mul_lt (A_c := K_ext * C₁)
    (mul_pos (by linarith : 0 < K_ext) hC1) hβ hρ
  obtain ⟨r, hr, hsub⟩ := hτ R
  refine ⟨r, hr, fun x hxr t ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simpa [hF0 t] using hρ
  · have hτR : τ t x - t < -R := hsub t x hx hxr
    have hnorm := norm_le_of_lyapJ_eq_one hA hα hε hphi hδα hm (hz t x hx)
    have hexp_le : Real.exp (-β * (t - τ t x)) ≤ Real.exp (-β * R) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖F t x‖ ≤ K_ext * ‖z t x‖ * Real.exp (-β * (t - τ t x)) := hF_bd t x hx (by linarith)
      _ ≤ K_ext * C₁ * Real.exp (-β * R) := by gcongr
      _ < ρ := hexpR

/-- Uniform-in-time continuity of `crossG` at `0`. -/
theorem crossG_tendsto_zero_unif {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ η : Vec n, ‖η‖ < r → ∀ t : ℝ, ‖crossG A f₀ α ε δ m t η‖ < ρ :=
  cross_tendsto_zero_unif hA hα hε hphi hδα hm (crossG A f₀ α ε δ m) (tauY A f₀ α ε δ m)
    (fun t η ↦ yFlow A f₀ α ε (tauY A f₀ α ε δ m t η) t η) hα (crossG_zero A f₀ α ε δ m)
    (fun t η hη hτ ↦ by
      rw [crossG_of_ne_zero A f₀ α ε δ m t hη]
      calc ‖phiExt A α ε t _ _‖ ≤ ‖phiExt A α ε t (tauY A f₀ α ε δ m t η)‖ * _ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K_ext * Real.exp (-α * (t - tauY A f₀ α ε δ m t η))) * _ :=
            mul_le_mul_of_nonneg_right (hphi t _ hτ) (norm_nonneg _)
        _ = _ := by ring)
    (fun t η hη ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hη)
    (tauY_sub_lt_of_small hA hP2 hf0 hα hε hphi hδα hm hδm) hρ

/-- Uniform-in-time continuity of `crossH` at `0`. -/
theorem crossH_tendsto_zero_unif {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ ξ : Vec n, ‖ξ‖ < r → ∀ t : ℝ, ‖crossH A f₀ α ε δ m t ξ‖ < ρ :=
  cross_tendsto_zero_unif hA hα hε hphi hδα hm (crossH A f₀ α ε δ m) (tauX A α ε δ m)
    (fun t ξ ↦ phiExt A α ε (tauX A α ε δ m t ξ) t ξ)
    (sub_pos.mpr (K_ext_mul_gamma_lt_alpha hδ0 hδα hm hδm).2) (crossH_zero A f₀ α ε δ m)
    (fun t ξ hξ hτ ↦ by
      rw [crossH_of_ne_zero A f₀ α ε δ m t hξ]
      exact yFlow_norm_le_exp_forward hA.continuous_A.continuousOn hP2 hf0 hε hphi hτ _)
    (fun t ξ hξ ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hξ)
    (tauX_sub_lt_of_small hA hα hε hphi hδ0 hδα hm) hρ

private lemma cross_coercive_unif {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (F : ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ) (z : ℝ → Vec n → Vec n) {β : ℝ} (hβ : 0 < β)
    (hF_bd : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → t ≤ τ t x →
      (1 / K_ext) * ‖z t x‖ * Real.exp (β * (τ t x - t)) ≤ ‖F t x‖)
    (hz : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (z t x) = 1)
    (hτ : ∀ R : ℝ, ∃ M_R : ℝ, 0 < M_R ∧ ∀ t : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → R < τ t x - t)
    (R : ℝ) :
    ∃ M_R : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → ∀ t : ℝ, R ≤ ‖F t x‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hK1 : 1 ≤ K_ext := one_le_K_ext_of_bound hA hε hphi
  have hαδ : 0 < α - δ := sub_pos.mpr hδα
  let c₁ : ℝ := ((2 * (m : ℝ)) * (α - δ) / K_ext ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨R₀, _, hexpR⟩ := exists_le_mul_exp (c := (1 / K_ext) * c₁) (by positivity) hβ (R := R)
  obtain ⟨M_R, hMR, hsub⟩ := hτ R₀
  refine ⟨M_R, fun x hxM t ↦ ?_⟩
  have hx : x ≠ 0 := norm_pos_iff.mp (hMR.trans_le hxM)
  have hτR : R₀ < τ t x - t := hsub t x hxM
  have hnorm := le_norm_of_lyapJ_eq_one hA hε hphi hδα hm (hz t x hx)
  have hexp_le : Real.exp (β * R₀) ≤ Real.exp (β * (τ t x - t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hexpR.trans (le_trans (by gcongr) (hF_bd t x hx (by linarith)))

/-- Uniform-in-time coercivity of `crossG`. -/
theorem crossG_coercive_unif {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (R : ℝ) :
    ∃ M_R : ℝ, ∀ η : Vec n, M_R ≤ ‖η‖ → ∀ t : ℝ, R ≤ ‖crossG A f₀ α ε δ m t η‖ :=
  cross_coercive_unif hA hε hphi hδα hm (crossG A f₀ α ε δ m) (tauY A f₀ α ε δ m)
    (fun t η ↦ yFlow A f₀ α ε (tauY A f₀ α ε δ m t η) t η) hα
    (fun t η hη hτ ↦ by
      have hKpos : 0 < K_ext := zero_lt_one.trans_le (one_le_K_ext_of_bound hA hε hphi)
      rw [crossG_of_ne_zero A f₀ α ε δ m t hη]
      exact phiExt_norm_ge_backward hA.continuous_A.continuousOn hε hKpos hphi hτ _)
    (fun t η hη ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hη)
    (tauY_sub_gt_of_large hA hP2 hf0 hα hε hphi hδα hm hδm) R

/-- Uniform-in-time coercivity of `crossH`. -/
theorem crossH_coercive_unif {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (R : ℝ) :
    ∃ M_R : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ → ∀ t : ℝ, R ≤ ‖crossH A f₀ α ε δ m t ξ‖ :=
  cross_coercive_unif hA hε hphi hδα hm (crossH A f₀ α ε δ m) (tauX A α ε δ m)
    (fun t ξ ↦ phiExt A α ε (tauX A α ε δ m t ξ) t ξ)
    (sub_pos.mpr (K_ext_mul_gamma_lt_alpha hδ0 hδα hm hδm).2)
    (fun t ξ hξ hτ ↦ by
      have hKpos : 0 < K_ext := zero_lt_one.trans_le (one_le_K_ext_of_bound hA hε hphi)
      rw [crossH_of_ne_zero A f₀ α ε δ m t hξ]
      exact yFlow_norm_ge_exp_backward hA.continuous_A.continuousOn hP2 hf0 hε hKpos hphi hτ _)
    (fun t ξ hξ ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hξ)
    (tauX_sub_gt_of_large hA hα hε hphi hδ0 hδα hm) R

end Papers.arxiv_2310_09936

end
