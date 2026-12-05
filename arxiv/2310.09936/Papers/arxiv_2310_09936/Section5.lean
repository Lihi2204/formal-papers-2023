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
public import Papers.arxiv_2310_09936.Counterexamples
import Papers.arxiv_2310_09936.LyapunovEquivalence
import Papers.arxiv_2310_09936.CrossingDiffeo
import Papers.arxiv_2310_09936.SmoothConjugacy

/-!
# Theorem 5.2: $C^r$-Continuous Topological Equivalence and Model Instantiations

This module proves Theorem 5.2 (`theorem_5_2`) and its sharp form without **(P4)** or **(N)**
(`theorem_5_2_general`), together with concrete non-vacuous instantiations on the model system
`(modelA n, modelF n)` from `Counterexamples` (`n > 0`, `r ≥ 1`), for Álvaro Castañeda and Fernanda
Torres, *A nonautonomous $C^r-$topological equivalence involving contractions and unbounded
nonlinearities* (`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.theorem_5_2_general`: sharp Theorem 5.2 without **(P4)** or **(N)**.
* `Papers.arxiv_2310_09936.theorem_5_2`: **Theorem 5.2** (`\label{teorema 3}`, `main.tex:886`).
* `Papers.arxiv_2310_09936.model_areRPlusTopologicallyEquivalent`,
  `Papers.arxiv_2310_09936.model_areRPlusContinuouslyTopologicallyEquivalent`, and
  `Papers.arxiv_2310_09936.model_areCrContinuouslyTopologicallyEquivalent`: non-vacuous model
  system witnesses of Definitions 3.1, 4.1, and 5.1.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Theorem 5.2 -/

/-- Sharp **Theorem 5.2** without hypotheses **(P4)** or **(N)**: under `(2.3)`, **(P1)--(P3)**,
**(P5)** (`r ≥ 1`), and `K * γ < α`, systems (2.1) and (2.2) are `C^r`-continuously topologically
equivalent on `ℝ⁺`. -/
theorem theorem_5_2_general {n r : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hP5 : SatisfiesP5 f r) (hsmall : K * γ < α) :
    AreCrContinuouslyTopologicallyEquivalent A f r := by
  obtain ⟨_, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  obtain ⟨_, hγ, _⟩ := (satisfiesP2_iff f γ).mp hP2
  obtain ⟨hr, _, _, _⟩ := (satisfiesP5_iff f r).mp hP5
  have hK1 : 1 ≤ K := one_le_K_of_satisfiesP1 hΦ hA hP1
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨y0, hy0_deriv, ⟨C, _, hy0_bound⟩, hy0_cont⟩ :=
    exists_bounded_sol_from_zero hΦ hA hP1 hP2 hP3 hsmall
  let f₀ := shiftedF y0 f
  have hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0 := fun u _ ↦ shiftedF_zero y0 f u
  have hP2_f₀ : SatisfiesP2 f₀ γ := satisfiesP2_shiftedF hy0_cont hP2
  have hP5_f₀ : SatisfiesP5 f₀ r := satisfiesP5_shiftedF hy0_cont hP5
  obtain ⟨ε, hε, hKexpγ⟩ := exists_eps_phiExt_small M hKpos hα hγ hsmall
  let K_ext : ℝ := K * Real.exp ((max M α + α) * ε)
  have hC1 : 1 ≤ Real.exp ((max M α + α) * ε) := Real.one_le_exp (by positivity)
  have hK_ext1 : 1 ≤ K_ext := one_le_mul_of_one_le_of_one_le hK1 hC1
  have hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)) :=
    fun s r hrs ↦ norm_phiExt_le_explicit hΦ hA hP1 hε hrs
  let γ₀ : ℝ := max γ (α / (2 * K_ext))
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hP2_0 : SatisfiesP2 f₀ γ₀ := by
    obtain ⟨hc, _, hlip⟩ := (satisfiesP2_iff f₀ γ).mp hP2_f₀
    exact (satisfiesP2_iff f₀ γ₀).mpr ⟨hc, hγ₀_pos.le, fun t ht y₁ y₂ ↦
      (hlip t ht y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have hsmall_0 : K_ext * γ₀ < α := by
    rcases le_total γ (α / (2 * K_ext)) with hle | hle
    · rw [show γ₀ = α / (2 * K_ext) from max_eq_right hle,
        show K_ext * (α / (2 * K_ext)) = α / 2 by field_simp]
      exact half_lt_self hα
    · simpa only [γ₀, max_eq_left hle, K_ext] using hKexpγ
  obtain ⟨hKγδ, hδα, _, m, hm, hδ_lt⟩ := exists_even_lyap_order M hK_ext1 hα hγ₀_pos hsmall_0
  let δ : ℝ := (K_ext * γ₀ + α) / 2
  have hδ0 : 0 < δ := lt_trans (mul_pos (zero_lt_one.trans_le hK_ext1) hγ₀_pos) hKγδ
  have hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))) :=
    sub_pos.mpr hδ_lt
  have hBase := crossG_isRPlusContinuouslyTopologicallyEquivalent hA hP2_0 hf0 hα hε hphi
    hδ0 hδα hm hδm
  have hH0_cd : ContDiff ℝ 1 (crossH A f₀ α ε δ m 0) :=
    contDiff_one_crossH_zero hA hP2_0 hP5_f₀ hr hf0 hα hε hphi hδ0 hδα hm
  have hG0_cd : ContDiff ℝ 1 (crossG A f₀ α ε δ m 0) :=
    contDiff_one_crossG_zero hA hP2_0 hP5_f₀ hr hf0 hα hε hphi hδα hm hδm
  have hH_conj : ∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
      crossH A f₀ α ε δ m t ξ =
        yFlow A f₀ α ε t 0 (crossH A f₀ α ε δ m 0 (phiExt A α ε 0 t ξ)) := fun t _ ξ ↦ by
    simpa only [phiExt_apply_inv hA.continuous_A.continuousOn hε t 0 ξ] using
      crossH_phiExt hA hP2_0 hf0 hα hε hphi hδ0 hδα hm t 0 (phiExt A α ε 0 t ξ)
  have hG_conj : ∀ t : ℝ, 0 ≤ t → ∀ η : Vec n,
      crossG A f₀ α ε δ m t η =
        phiExt A α ε t 0 (crossG A f₀ α ε δ m 0 (yFlow A f₀ α ε 0 t η)) := fun t _ η ↦ by
    simpa only [yFlow_comp hA.continuous_A.continuousOn hP2_0 hε t 0 t η, yFlow_self] using
      crossG_yFlow hA hP2_0 hf0 hα hε hphi hδα hm hδm t 0 (yFlow A f₀ α ε 0 t η)
  obtain ⟨H₀, G₀, hCr₀⟩ := (areCrContinuouslyTopologicallyEquivalent_iff A f₀ r).mp
    (exists_isCr_of_contDiff_one_equiv hA hP2_0 hP5_f₀ hr hf0 hα hε hphi hsmall_0 hBase
      hH0_cd hG0_cd hH_conj hG_conj)
  exact (areCrContinuouslyTopologicallyEquivalent_iff A f r).mpr
    ⟨_, _, isCrContinuouslyTopologicallyEquivalent_of_shifted hy0_deriv ⟨C, hy0_bound⟩ hCr₀⟩

/-- **Theorem 5.2** (`\label{teorema 3}`, `main.tex:886-887`): under `(2.3)`, **(P1)--(P5)**,
**(N)**, and `K * γ < α`, systems (2.1) and (2.2) are `C^r`-continuously topologically equivalent
on `ℝ⁺`. -/
theorem theorem_5_2 {n r : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (_hP4 : SatisfiesP4 f) (hP5 : SatisfiesP5 f r) (_hN : SatisfiesN Φ f)
    (hsmall : K * γ < α) :
    AreCrContinuouslyTopologicallyEquivalent A f r :=
  theorem_5_2_general hΦ hA hP1 hP2 hP3 hP5 hsmall

/-! ### 2. Non-Vacuous Model System Instantiations -/

/-- Non-vacuous witness of **Theorem 3.6** on `(modelA n, modelF n)` (`n > 0`). -/
theorem model_areRPlusTopologicallyEquivalent {n : ℕ} (hn : 0 < n) :
    AreRPlusTopologicallyEquivalent (modelA n) (modelF n) := by
  obtain ⟨hΦ, hA, _, hP1, _, hP2, hP3, hP4, _, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n 1 hn le_rfl
  exact theorem_3_6 hΦ hA hP1 hP2 hP3 hP4 hN hsmall

/-- Non-vacuous witness of **Theorem 4.2** on `(modelA n, modelF n)` (`n > 0`). -/
theorem model_areRPlusContinuouslyTopologicallyEquivalent {n : ℕ} (hn : 0 < n) :
    AreRPlusContinuouslyTopologicallyEquivalent (modelA n) (modelF n) := by
  obtain ⟨hΦ, hA, _, hP1, _, hP2, hP3, hP4, _, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n 1 hn le_rfl
  exact theorem_4_2 hΦ hA hP1 hP2 hP3 hP4 hN hsmall

/-- Non-vacuous witness of **Theorem 5.2** on `(modelA n, modelF n)` (`n > 0`, `r ≥ 1`). -/
theorem model_areCrContinuouslyTopologicallyEquivalent {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    AreCrContinuouslyTopologicallyEquivalent (modelA n) (modelF n) r := by
  obtain ⟨hΦ, hA, _, hP1, _, hP2, hP3, hP4, hP5, hN, hsmall⟩ :=
    joint_standing_hypotheses_nonvacuous n r hn hr
  exact theorem_5_2 hΦ hA hP1 hP2 hP3 hP4 hP5 hN hsmall

end Papers.arxiv_2310_09936

end
