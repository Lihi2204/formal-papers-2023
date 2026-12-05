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
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingMaps
public import Papers.arxiv_2310_09936.CrossingUnifCont

/-!
# Local Lipschitz Bounds at `t = 0` for Crossing Maps

This module establishes local Lipschitz continuity at `t = 0` (both at the origin via near-zero
linearizations and away from the origin via `cross_flow_lipschitz_near`) for `crossH` and
`crossG`, for Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence
involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`), using only standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.crossH_lipschitz_at`,
  `Papers.arxiv_2310_09936.crossG_lipschitz_at`: local Lipschitz bounds at `t = 0`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Local Lipschitz bound for `crossH ... 0` at `x₀`. -/
theorem crossH_lipschitz_at {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (x₀ : Vec n) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Vec n, ‖x - x₀‖ < r →
      ‖crossH A f₀ α ε δ m 0 x - crossH A f₀ α ε δ m 0 x₀‖ ≤ L * ‖x - x₀‖ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    obtain ⟨r, hr, heq⟩ := crossH_eq_near_zero hA hP2 hf0 hα hε hphi hδ0 hδα hm
    refine ⟨r, hr, Real.exp ((max M α + γ₀) * ε) * Real.exp (max M α * ε), by positivity,
      fun x hx ↦ ?_⟩
    rw [sub_zero, crossH_zero, sub_zero, heq x (by simpa using hx)]
    have hy := dist_yFlow_le_exp hA hP2 hα hε 0 (-ε) (phiExt A α ε (-ε) 0 x) 0
    rw [yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε 0 (-ε), sub_zero, sub_zero,
      zero_sub, neg_neg, abs_of_pos hε] at hy
    have hxp := phiExt_norm_le_exp_all hA hα hε (-ε) 0 x
    rw [sub_zero, abs_neg, abs_of_pos hε] at hxp
    calc ‖yFlow A f₀ α ε 0 (-ε) (phiExt A α ε (-ε) 0 x)‖
        ≤ ‖phiExt A α ε (-ε) 0 x‖ * Real.exp ((max M α + γ₀) * ε) := hy
      _ ≤ (‖x‖ * Real.exp (max M α * ε)) * Real.exp ((max M α + γ₀) * ε) :=
          mul_le_mul_of_nonneg_right hxp (Real.exp_pos _).le
      _ = _ := by ring
  · obtain ⟨r, hr, L, hL, hlip⟩ := crossH_lipschitz_near hA hP2 hf0 hα hε hphi hδ0 hδα hm hx₀
    exact ⟨r, hr, L, hL, fun x hx ↦ hlip 0 x hx⟩

/-- Local Lipschitz bound for `crossG ... 0` at `η₀`. -/
theorem crossG_lipschitz_at {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (η₀ : Vec n) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ η : Vec n, ‖η - η₀‖ < r →
      ‖crossG A f₀ α ε δ m 0 η - crossG A f₀ α ε δ m 0 η₀‖ ≤ L * ‖η - η₀‖ := by
  by_cases hη₀ : η₀ = 0
  · subst hη₀
    obtain ⟨r, hr, heq⟩ := crossG_eq_near_zero hA hP2 hf0 hα hε hphi hδα hm hδm
    refine ⟨r, hr, Real.exp (max M α * ε) * Real.exp ((max M α + γ₀) * ε), by positivity,
      fun η hη ↦ ?_⟩
    rw [sub_zero, crossG_zero, sub_zero, heq η (by simpa using hη)]
    have hxp := phiExt_norm_le_exp_all hA hα hε 0 (-ε) (yFlow A f₀ α ε (-ε) 0 η)
    have hyp := yFlow_norm_le_exp_all hA hP2 hf0 hα hε (-ε) 0 η
    rw [zero_sub, neg_neg, abs_of_pos hε] at hxp
    rw [sub_zero, abs_neg, abs_of_pos hε] at hyp
    calc ‖phiExt A α ε 0 (-ε) (yFlow A f₀ α ε (-ε) 0 η)‖
        ≤ ‖yFlow A f₀ α ε (-ε) 0 η‖ * Real.exp (max M α * ε) := hxp
      _ ≤ (‖η‖ * Real.exp ((max M α + γ₀) * ε)) * Real.exp (max M α * ε) :=
          mul_le_mul_of_nonneg_right hyp (Real.exp_pos _).le
      _ = _ := by ring
  · obtain ⟨r, hr, L, hL, hlip⟩ := crossG_lipschitz_near hA hP2 hf0 hα hε hphi hδα hm hδm hη₀
    exact ⟨r, hr, L, hL, fun η hη ↦ hlip 0 η hη⟩

end Papers.arxiv_2310_09936

end
