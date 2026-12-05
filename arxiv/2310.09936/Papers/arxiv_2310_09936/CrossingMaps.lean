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
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingBounds

/-!
# Crossing Homeomorphisms `crossG` and `crossH`

This module defines the crossing homeomorphisms `crossG` and `crossH`, proving their global
two-sided inversion laws, flow conjugacies, and near-zero linearizations for Álvaro Castañeda and
Fernanda Torres, *A nonautonomous $C^r-$topological equivalence involving contractions and unbounded
nonlinearities* (`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.crossG`, `Papers.arxiv_2310_09936.crossH`: crossing
  homeomorphisms on `ℝ × Vec n`.
* `Papers.arxiv_2310_09936.crossH_crossG`, `Papers.arxiv_2310_09936.crossG_crossH`:
  exact two-sided inverse identities.
* `Papers.arxiv_2310_09936.crossG_yFlow`, `Papers.arxiv_2310_09936.crossH_phiExt`:
  flow conjugacies.
* `Papers.arxiv_2310_09936.crossG_eq_near_zero`,
  `Papers.arxiv_2310_09936.crossH_eq_near_zero`: near-zero local smooth forms at `t = 0`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Nonlinear-to-linear crossing map
`G_cross(t, η) = Φ_ext(t, τ_y(t, η)) y_ext(τ_y(t, η), t, η)` (and `0` at `η = 0`). -/
def crossG {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ) (m : ℕ)
    (t : ℝ) (η : Vec n) : Vec n :=
  @ite _ (η = 0) (Classical.propDecidable _) 0
    (phiExt A α ε t (tauY A f₀ α ε δ m t η) (yFlow A f₀ α ε (tauY A f₀ α ε δ m t η) t η))

/-- Linear-to-nonlinear crossing map
`H_cross(t, ξ) = y_ext(t, τ_x(t, ξ), Φ_ext(τ_x(t, ξ), t) ξ)` (and `0` at `ξ = 0`). -/
def crossH {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ) (m : ℕ)
    (t : ℝ) (ξ : Vec n) : Vec n :=
  @ite _ (ξ = 0) (Classical.propDecidable _) 0
    (yFlow A f₀ α ε t (tauX A α ε δ m t ξ) (phiExt A α ε (tauX A α ε δ m t ξ) t ξ))

@[simp]
theorem crossG_zero {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ) (m : ℕ)
    (t : ℝ) : crossG A f₀ α ε δ m t 0 = 0 := by simp [crossG]

@[simp]
theorem crossH_zero {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ) (m : ℕ)
    (t : ℝ) : crossH A f₀ α ε δ m t 0 = 0 := by simp [crossH]

theorem crossG_of_ne_zero {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ)
    (m : ℕ) (t : ℝ) {η : Vec n} (hη : η ≠ 0) :
    crossG A f₀ α ε δ m t η =
      phiExt A α ε t (tauY A f₀ α ε δ m t η) (yFlow A f₀ α ε (tauY A f₀ α ε δ m t η) t η) := by
  dsimp [crossG]
  split_ifs with h
  · exact absurd h hη
  · rfl

theorem crossH_of_ne_zero {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ)
    (m : ℕ) (t : ℝ) {ξ : Vec n} (hξ : ξ ≠ 0) :
    crossH A f₀ α ε δ m t ξ =
      yFlow A f₀ α ε t (tauX A α ε δ m t ξ) (phiExt A α ε (tauX A α ε δ m t ξ) t ξ) := by
  dsimp [crossH]
  split_ifs with h
  · exact absurd h hξ
  · rfl

/-- Left inverse relation `crossH ... t (crossG ... t η) = η`. -/
theorem crossH_crossG {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (t : ℝ) (η : Vec n) :
    crossH A f₀ α ε δ m t (crossG A f₀ α ε δ m t η) = η := by
  by_cases hη : η = 0
  · simp [hη]
  · let τ := tauY A f₀ α ε δ m t η
    let yτ := yFlow A f₀ α ε τ t η
    have hyτ : yτ ≠ 0 := yFlow_ne_zero hA.continuous_A.continuousOn hP2 hf0 hε τ t hη
    have hG_eq := crossG_of_ne_zero A f₀ α ε δ m t hη
    have hG_ne : crossG A f₀ α ε δ m t η ≠ 0 := by
      rw [hG_eq]; exact phiExt_ne_zero hA.continuous_A.continuousOn hε t τ hyτ
    have hJ : lyapJ A α ε δ m τ (phiExt A α ε τ τ yτ) = 1 := by
      rw [phiExt_self hA.continuous_A.continuousOn hε τ, ContinuousLinearMap.id_apply]
      exact tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hη
    have hτX : tauX A α ε δ m t (crossG A f₀ α ε δ m t η) = τ := by
      rw [hG_eq, tauX_phiExt hA hα hε hphi hδ0 hδα hm t τ hyτ]
      exact (tauX_unique hA hα hε hphi hδ0 hδα hm hJ).symm
    rw [crossH_of_ne_zero A f₀ α ε δ m t hG_ne, hτX, hG_eq,
      phiExt_apply_inv hA.continuous_A.continuousOn hε τ t yτ]
    dsimp [yτ]; rw [yFlow_comp hA.continuous_A.continuousOn hP2 hε t τ t η, yFlow_self]

/-- Right inverse relation `crossG ... t (crossH ... t ξ) = ξ`. -/
theorem crossG_crossH {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (t : ℝ) (ξ : Vec n) :
    crossG A f₀ α ε δ m t (crossH A f₀ α ε δ m t ξ) = ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · let τ := tauX A α ε δ m t ξ
    let xτ := phiExt A α ε τ t ξ
    have hxτ : xτ ≠ 0 := phiExt_ne_zero hA.continuous_A.continuousOn hε τ t hξ
    have hH_eq := crossH_of_ne_zero A f₀ α ε δ m t hξ
    have hH_ne : crossH A f₀ α ε δ m t ξ ≠ 0 := by
      rw [hH_eq]; exact yFlow_ne_zero hA.continuous_A.continuousOn hP2 hf0 hε t τ hxτ
    have hJ : lyapJ A α ε δ m τ (yFlow A f₀ α ε τ τ xτ) = 1 := by
      rw [yFlow_self]; exact tauX_spec hA hα hε hphi hδ0 hδα hm t hξ
    have hτY : tauY A f₀ α ε δ m t (crossH A f₀ α ε δ m t ξ) = τ := by
      rw [hH_eq, tauY_yFlow hA hP2 hf0 hα hε hphi hδα hm hδm t τ hxτ]
      exact (tauY_unique hA hP2 hf0 hα hε hphi hδα hm hδm hJ).symm
    rw [crossG_of_ne_zero A f₀ α ε δ m t hH_ne, hτY, hH_eq,
      yFlow_comp hA.continuous_A.continuousOn hP2 hε τ t τ xτ, yFlow_self]
    exact phiExt_apply_inv hA.continuous_A.continuousOn hε t τ ξ

/-- Flow conjugacy `crossG ... s (yFlow ... s t η) = phiExt ... s t (crossG ... t η)`. -/
theorem crossG_yFlow {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (s t : ℝ) (η : Vec n) :
    crossG A f₀ α ε δ m s (yFlow A f₀ α ε s t η) =
      phiExt A α ε s t (crossG A f₀ α ε δ m t η) := by
  by_cases hη : η = 0
  · subst hη
    rw [yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε s t, crossG_zero, crossG_zero, map_zero]
  · have hys := yFlow_ne_zero (α := α) hA.continuous_A.continuousOn hP2 hf0 hε s t hη
    rw [crossG_of_ne_zero A f₀ α ε δ m s hys, crossG_of_ne_zero A f₀ α ε δ m t hη,
      tauY_yFlow hA hP2 hf0 hα hε hphi hδα hm hδm s t hη,
      yFlow_comp hA.continuous_A.continuousOn hP2 hε _ s t η,
      phiExt_apply_comp hA.continuous_A.continuousOn hε s t]

/-- Flow conjugacy `crossH ... s (phiExt ... s t ξ) = yFlow ... s t (crossH ... t ξ)`. -/
theorem crossH_phiExt {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (s t : ℝ) (ξ : Vec n) :
    crossH A f₀ α ε δ m s (phiExt A α ε s t ξ) =
      yFlow A f₀ α ε s t (crossH A f₀ α ε δ m t ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [map_zero, crossH_zero, crossH_zero, yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε s t]
  · have hxs := phiExt_ne_zero (α := α) hA.continuous_A.continuousOn hε s t hξ
    rw [crossH_of_ne_zero A f₀ α ε δ m s hxs, crossH_of_ne_zero A f₀ α ε δ m t hξ,
      tauX_phiExt hA hα hε hphi hδ0 hδα hm s t hξ,
      phiExt_apply_comp hA.continuous_A.continuousOn hε _ s t ξ,
      yFlow_comp hA.continuous_A.continuousOn hP2 hε s t]

/-- Near `0`, `crossG ... 0 η` simplifies to `phiExt 0 (-ε) (yFlow (-ε) 0 η)`. -/
theorem crossG_eq_near_zero {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    ∃ r > 0, ∀ η : Vec n, ‖η‖ < r →
      crossG A f₀ α ε δ m 0 η = phiExt A α ε 0 (-ε) (yFlow A f₀ α ε (-ε) 0 η) := by
  obtain ⟨r, hr, hlt⟩ := tauY_lt_neg_eps_near_zero hA hP2 hf0 hα hε hphi hδα hm hδm
  refine ⟨r, hr, fun η hηr ↦ ?_⟩
  by_cases hη : η = 0
  · subst hη
    rw [crossG_zero, yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε (-ε) 0, map_zero]
  · have hτ : tauY A f₀ α ε δ m 0 η ≤ -ε := (hlt η hη hηr).le
    rw [crossG_of_ne_zero A f₀ α ε δ m 0 hη]
    change phiExt A α ε 0 (tauY A f₀ α ε δ m 0 η) (yFlow A f₀ α ε (tauY A f₀ α ε δ m 0 η) 0 η) = _
    rw [← phiExt_apply_comp hA.continuous_A.continuousOn hε 0 (-ε) (tauY A f₀ α ε δ m 0 η),
      ← yFlow_comp hA.continuous_A.continuousOn hP2 hε (tauY A f₀ α ε δ m 0 η) (-ε) 0 η,
      yFlow_eq_exp_of_le_neg_eps hA.continuous_A.continuousOn hP2 hε hτ le_rfl,
      phiExt_eq_exp_of_le_neg_eps hA.continuous_A.continuousOn hε le_rfl hτ,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, map_smul, smul_smul, ← Real.exp_add,
      show -α * (-ε - tauY A f₀ α ε δ m 0 η) + -α * (tauY A f₀ α ε δ m 0 η - -ε) = 0 by ring,
      Real.exp_zero, one_smul]

/-- Near `0`, `crossH ... 0 ξ` simplifies to `yFlow 0 (-ε) (phiExt (-ε) 0 ξ)`. -/
theorem crossH_eq_near_zero {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) :
    ∃ r > 0, ∀ ξ : Vec n, ‖ξ‖ < r →
      crossH A f₀ α ε δ m 0 ξ = yFlow A f₀ α ε 0 (-ε) (phiExt A α ε (-ε) 0 ξ) := by
  obtain ⟨r, hr, hlt⟩ := tauX_lt_neg_eps_near_zero hA hα hε hphi hδ0 hδα hm
  refine ⟨r, hr, fun ξ hξr ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    rw [crossH_zero, map_zero, yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε 0 (-ε)]
  · have hτ : tauX A α ε δ m 0 ξ ≤ -ε := (hlt ξ hξ hξr).le
    rw [crossH_of_ne_zero A f₀ α ε δ m 0 hξ]
    change yFlow A f₀ α ε 0 (tauX A α ε δ m 0 ξ) (phiExt A α ε (tauX A α ε δ m 0 ξ) 0 ξ) = _
    rw [← yFlow_comp hA.continuous_A.continuousOn hP2 hε 0 (-ε) (tauX A α ε δ m 0 ξ),
      ← phiExt_apply_comp hA.continuous_A.continuousOn hε (tauX A α ε δ m 0 ξ) (-ε) 0 ξ,
      phiExt_eq_exp_of_le_neg_eps hA.continuous_A.continuousOn hε hτ le_rfl,
      smul_apply, ContinuousLinearMap.id_apply,
      yFlow_eq_exp_of_le_neg_eps hA.continuous_A.continuousOn hP2 hε le_rfl hτ,
      smul_smul, ← Real.exp_add,
      show -α * (-ε - tauX A α ε δ m 0 ξ) + -α * (tauX A α ε δ m 0 ξ - -ε) = 0 by ring,
      Real.exp_zero, one_smul]

end Papers.arxiv_2310_09936

end
