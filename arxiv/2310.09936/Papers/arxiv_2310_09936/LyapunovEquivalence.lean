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
public import Papers.arxiv_2310_09936.ShiftReduction
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.LyapunovNorm
public import Papers.arxiv_2310_09936.LyapunovDeriv
public import Papers.arxiv_2310_09936.LyapunovDecay
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingBounds
public import Papers.arxiv_2310_09936.CrossingMaps
public import Papers.arxiv_2310_09936.CrossingAsymptotics
public import Papers.arxiv_2310_09936.CrossingUnifCont
public import Papers.arxiv_2310_09936.CrossingContinuity
public import Papers.arxiv_2310_09936.CrossingZeroLip
public import Papers.arxiv_2310_09936.FlowUniqueness
public import Papers.arxiv_2310_09936.CrossingConjugacy

/-!
# Theorems 3.6 and 4.2 via Crossing-Time Equivalence

This module proves Theorems 3.6 (`theorem_3_6`) and 4.2 (`theorem_4_2`), together with their
sharp generalizations (`theorem_3_6_general`, `theorem_4_2_general`) via the crossing-time
equivalence witness, for Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological
equivalence involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`), using
only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.crossG_isRPlusContinuouslyTopologicallyEquivalent`: crossing-time
  witness of Definition 4.1 when `f₀(u, 0) = 0`.
* `Papers.arxiv_2310_09936.theorem_3_6_general`, `Papers.arxiv_2310_09936.theorem_3_6`,
  `Papers.arxiv_2310_09936.theorem_4_2_general`, and
  `Papers.arxiv_2310_09936.theorem_4_2`: headline `ℝ⁺`-topological and
  `ℝ⁺`-continuous topological equivalence theorems on `ℝ⁺`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Theorems 3.6 and 4.2 -/

/-- `crossH` and `crossG` witness `IsRPlusContinuouslyTopologicallyEquivalent` for `(A, f₀)` when
`f₀(u, 0) = 0`. -/
theorem crossG_isRPlusContinuouslyTopologicallyEquivalent {n : ℕ} {A : ℝ → LinOp n}
    {f₀ : ℝ → Vec n → Vec n} {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    IsRPlusContinuouslyTopologicallyEquivalent A f₀
      (crossH A f₀ α ε δ m) (crossG A f₀ α ε δ m) :=
  { toTopEq :=
      { maps_lin_to_nonlin := crossH_mapsSolutions hA hP2 hf0 hα hε hphi hδ0 hδα hm
        maps_nonlin_to_lin := crossG_mapsSolutions hA hP2 hf0 hα hε hphi hδα hm hδm
        uniform_cont_H := crossH_uniformInTimeContinuous hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm
        uniform_cont_G := crossG_uniformInTimeContinuous hA hP2 hf0 hα hε hphi hδα hm hδm
        coercive_H := (isUniformInTimeCoercive_iff _).mpr fun R ↦
          let ⟨M_R, hM⟩ :=
            crossH_coercive_unif hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm R
          ⟨M_R, fun x hx t _ ↦ hM x hx t⟩
        coercive_G := (isUniformInTimeCoercive_iff _).mpr fun R ↦
          let ⟨M_R, hM⟩ :=
            crossG_coercive_unif hA hP2 hf0 hα hε hphi hδα hm hδm R
          ⟨M_R, fun η hη t _ ↦ hM η hη t⟩
        spatial_homeo := (isSpatialHomeomorphismPair_iff _ _).mpr fun τ hτ ↦
          ⟨continuous_of_unifCont (crossH_uniformInTimeContinuous hA hP2 hf0 hα hε hphi hδ0
              hδα hm hδm) τ hτ,
            continuous_of_unifCont (crossG_uniformInTimeContinuous hA hP2 hf0 hα hε hphi hδα
              hm hδm) τ hτ,
            crossG_crossH hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm τ,
            crossH_crossG hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm τ⟩ }
    continuousOn_H := (continuous_crossH hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm).continuousOn
    continuousOn_G := (continuous_crossG hA hP2 hf0 hα hε hphi hδα hm hδm).continuousOn }

/-- Sharp **Theorem 4.2** without hypotheses **(P4)** or **(N)**: systems (2.1) and (2.2) are
`ℝ⁺`-continuously topologically equivalent under `(2.3)`, **(P1)--(P3)**, and `K * γ < α`. -/
theorem theorem_4_2_general {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    AreRPlusContinuouslyTopologicallyEquivalent A f := by
  obtain ⟨_, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  obtain ⟨_, hγ, _⟩ := (satisfiesP2_iff f γ).mp hP2
  have hK1 : 1 ≤ K := one_le_K_of_satisfiesP1 hΦ hA hP1
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨y0, hy0_deriv, ⟨C, _, hy0_bound⟩, hy0_cont⟩ :=
    exists_bounded_sol_from_zero hΦ hA hP1 hP2 hP3 hsmall
  let f₀ := shiftedF y0 f
  have hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0 := fun u _ ↦ shiftedF_zero y0 f u
  have hP2_f₀ : SatisfiesP2 f₀ γ := satisfiesP2_shiftedF hy0_cont hP2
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
  have heq0 := crossG_isRPlusContinuouslyTopologicallyEquivalent hA hP2_0 hf0 hα hε hphi
    hδ0 hδα hm (sub_pos.mpr hδ_lt)
  exact (areRPlusContinuouslyTopologicallyEquivalent_iff A f).mpr
    ⟨_, _, isRPlusContinuouslyTopologicallyEquivalent_of_shifted hy0_deriv ⟨C, hy0_bound⟩ heq0⟩

/-- Sharp **Theorem 3.6** without hypotheses **(P4)** or **(N)**: systems (2.1) and (2.2) are
`ℝ⁺`-topologically equivalent under `(2.3)`, **(P1)--(P3)**, and `K * γ < α`. -/
theorem theorem_3_6_general {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    AreRPlusTopologicallyEquivalent A f :=
  let ⟨H, G, h⟩ := (areRPlusContinuouslyTopologicallyEquivalent_iff A f).mp
    (theorem_4_2_general hΦ hA hP1 hP2 hP3 hsmall)
  (areRPlusTopologicallyEquivalent_iff A f).mpr ⟨H, G, h.toTopEq⟩

/-- **Theorem 3.6** (`\label{teorema1}`, `main.tex:611-615`): under `(2.3)`, **(P1)--(P4)**,
**(N)**, and `K * γ < α`, systems (2.1) and (2.2) are `ℝ⁺`-topologically equivalent. -/
theorem theorem_3_6 {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (_hP4 : SatisfiesP4 f) (_hN : SatisfiesN Φ f) (hsmall : K * γ < α) :
    AreRPlusTopologicallyEquivalent A f :=
  theorem_3_6_general hΦ hA hP1 hP2 hP3 hsmall

/-- **Theorem 4.2** (`main.tex:774-776`): under `(2.3)`, **(P1)--(P4)**, **(N)**, and
`K * γ < α`, systems (2.1) and (2.2) are `ℝ⁺`-continuously topologically equivalent. -/
theorem theorem_4_2 {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (_hP4 : SatisfiesP4 f) (_hN : SatisfiesN Φ f) (hsmall : K * γ < α) :
    AreRPlusContinuouslyTopologicallyEquivalent A f :=
  theorem_4_2_general hΦ hA hP1 hP2 hP3 hsmall

end Papers.arxiv_2310_09936

end
