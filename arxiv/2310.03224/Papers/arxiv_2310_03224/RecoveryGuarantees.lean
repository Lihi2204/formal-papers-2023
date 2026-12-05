module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_03224.CoveringAndRates

/-!
# Consistent and Inconsistent One-Bit Matrix Recovery Guarantees (Theorems 1 and 2)

Formalization of Section IV.A Theorems 1 and 2 and
Appendices A (`\label{Stephania_1}`, `\eqref{a_33}`–`\eqref{a_12}`) and B (`\label{proof_thr_2}`,
`\eqref{p_1}`–`\eqref{p_9}`) of Arian Eamaz, Farhang Yeganegi, and Mojtaba Soltanalian,
*"Matrix Completion from One-Bit Dither Samples"* (`arXiv:2310.03224v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Midpoint identities and Frobenius parallelogram law**:
  `Papers.arxiv_2310_03224.abs_midpoint_sub_eq_of_oneBitSign_eq`,
  `Papers.arxiv_2310_03224.abs_midpoint_sub_eq_of_oneBitSign_ne`,
  `Papers.arxiv_2310_03224.avgDitherDist_midpoint_eq_of_isConsistentReconstruction`,
  `Papers.arxiv_2310_03224.IsSampleConsistentReconstruction`,
  `Papers.arxiv_2310_03224.sampleAvgDitherDist_midpoint_eq_of_isSampleConsistentReconstruction`,
  `Papers.arxiv_2310_03224.sq_frobeniusNorm_sub_add_sq_frobeniusNorm_add`,
  `Papers.arxiv_2310_03224.sq_frobeniusNorm_midpoint`.
- **Theorem 1**:
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_sq_bound`,
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_bound`,
  `Papers.arxiv_2310_03224.theorem1_sample_consistent_recovery_sq_bound`,
  `Papers.arxiv_2310_03224.theorem1_sample_consistent_recovery_bound`,
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_prob_le_univ`,
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_prob_le_jointSample`,
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_prob_le_jointSample_of_poly`,
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_prob_le_jointSample_of_poly_rate`,
  `Papers.arxiv_2310_03224.theorem1_consistent_recovery_prob_le_jointSample_sqrt_log_rate`.
- **Theorem 2 (`\label{thr_2}`, Appendix B `\label{p_1}`–`\label{p_9}`)**:
  `Papers.arxiv_2310_03224.disagreementResidual`,
  `Papers.arxiv_2310_03224.avgDitherDist_midpoint_eq_sub_disagreementResidual`,
  `Papers.arxiv_2310_03224.min_abs_sub_le_of_oneBitSign_ne`,
  `Papers.arxiv_2310_03224.disagreementResidual_le_mul_normalizedHammingDist`,
  `Papers.arxiv_2310_03224.theorem2_inconsistent_recovery_sq_bound_of_residual`,
  `Papers.arxiv_2310_03224.theorem2_inconsistent_recovery_bound`,
  `Papers.arxiv_2310_03224.sampleDisagreementResidual`,
  `Papers.arxiv_2310_03224.sampleAvgDitherDist_midpoint_eq_sub_sampleDisagreementResidual`,
  `Papers.arxiv_2310_03224.sampleDisagreementResidual_le_mul_normalizedHammingDist`,
  `Papers.arxiv_2310_03224.theorem2_sample_inconsistent_recovery_sq_bound_of_residual`,
  `Papers.arxiv_2310_03224.theorem2_sample_inconsistent_recovery_bound`,
  `Papers.arxiv_2310_03224.theorem2_inconsistent_recovery_prob_le_univ`,
  `Papers.arxiv_2310_03224.theorem2_inconsistent_recovery_prob_le_jointSample`.
- **Joint `2 × 2` intended-domain non-vacuity (`recoveryGuarantees_twoByTwo_nonvacuity`)**.

## Source correspondence

- `OB-MC-ver02.tex`:
  - Section IV.A.
  - Appendix A.
  - Appendix B.

## Formalization Notes

- Appendix A (`\label{Stephania_1}`, line 1311, `\eqref{a_10}`): the midpoint `(1/2)(X + X̄)` of
  `X, X̄ ∈ K_r` lies in `K_{2r}` rather than `K_r` (`exists_midpoint_not_mem_lowRankMaxBall`).
  The unconditional high-probability forms of Theorems 1 and 2 invoke Lemma 2
  (`lemma2_uniform_concentration_fixedMask_univ` and `lemma2_uniform_concentration_jointSample`)
  at rank `2 * r`, covering `X`, `X̄`, and `(1/2)(X + X̄)` simultaneously.
- Section IV.A (`\label{samplereq}` at lines 795–796 and `\label{col_1}` at lines 800–808) and
  Appendix A (lines 1281–1308, 1352–1354): the `ε`-independent bound `\label{samplereq}` fails
  at small `ε` (`forall_samplereq_exists_prob_bound_gt_one`), and `\label{col_1}` inherits the
  missing `√r` factor and `ρ = 4 √(ε α n₁ n₂)` error (`exists_paper_coveringRadius_trivial_cover`,
  `exists_paper_corollary1_threshold_lt_lemma2_hsample`). The repaired unconditional Corollary 1
  rates (`O((m m')^{-1/3})` polynomial and `Õ((m m')^{-1/2})` sharp logarithmic) are wired at
  rank `2 * r` via `theorem1_consistent_recovery_prob_le_jointSample_of_poly_rate` and
  `theorem1_consistent_recovery_prob_le_jointSample_sqrt_log_rate` (`Õ((m m')^{-1/4})` recovery).
-/

public section

namespace Papers.arxiv_2310_03224

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal

/-! ### 1. Midpoint Identities and Frobenius Parallelogram Law -/

section MidpointAndParallelogram

variable {I J : Type*} {m m' : ℕ}

/-- Scalar midpoint identity under sign consistency:
when `oneBitSign (x - τ) = oneBitSign (xbar - τ)`,
`|(x + xbar) / 2 - τ| = (|x - τ| + |xbar - τ|) / 2`. -/
theorem abs_midpoint_sub_eq_of_oneBitSign_eq {x xbar τ : ℝ}
    (h : oneBitSign (x - τ) = oneBitSign (xbar - τ)) :
    |(1 / 2 : ℝ) * (x + xbar) - τ| = (1 / 2 : ℝ) * (|x - τ| + |xbar - τ|) := by
  have hmid : (1 / 2 : ℝ) * (x + xbar) - τ = (1 / 2 : ℝ) * ((x - τ) + (xbar - τ)) := by ring
  rw [hmid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  rw [oneBitSign_eq_iff] at h
  by_cases h1 : 0 ≤ x - τ
  · have h2 : 0 ≤ xbar - τ := h.mp h1
    rw [abs_of_nonneg (add_nonneg h1 h2), abs_of_nonneg h1, abs_of_nonneg h2]
  · have h2 : ¬ 0 ≤ xbar - τ := fun h2 ↦ h1 (h.mpr h2)
    have h1' : x - τ < 0 := not_le.mp h1
    have h2' : xbar - τ < 0 := not_le.mp h2
    rw [abs_of_neg (add_neg h1' h2'), abs_of_neg h1', abs_of_neg h2']
    ring

/-- Scalar midpoint identity under sign disagreement:
when `oneBitSign (x - τ) ≠ oneBitSign (xbar - τ)`,
`|(x + xbar) / 2 - τ| = (|x - τ| + |xbar - τ|) / 2 - min |x - τ| |xbar - τ|`. -/
theorem abs_midpoint_sub_eq_of_oneBitSign_ne {x xbar τ : ℝ}
    (h : oneBitSign (x - τ) ≠ oneBitSign (xbar - τ)) :
    |(1 / 2 : ℝ) * (x + xbar) - τ| =
      (1 / 2 : ℝ) * (|x - τ| + |xbar - τ|) - min |x - τ| |xbar - τ| := by
  have hmid : (1 / 2 : ℝ) * (x + xbar) - τ = (1 / 2 : ℝ) * ((x - τ) + (xbar - τ)) := by ring
  rw [hmid]
  rw [ne_eq, oneBitSign_eq_iff] at h
  by_cases h1 : 0 ≤ x - τ
  · have h2 : xbar - τ < 0 := not_le.mp fun h2 ↦ h ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    rw [abs_of_nonneg h1, abs_of_neg h2]
    rcases le_total (x - τ) (-(xbar - τ)) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; ring
  · have h1' : x - τ < 0 := not_le.mp h1
    have h2 : 0 ≤ xbar - τ := by
      by_contra h2
      exact h ⟨fun hx ↦ (h1 hx).elim, fun hxbar ↦ (h2 hxbar).elim⟩
    rw [abs_of_neg h1', abs_of_nonneg h2]
    rcases le_total (-(x - τ)) (xbar - τ) with hle | hle
    · rw [min_eq_left hle, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonpos (by linarith)]; ring

/-- Under `IsConsistentReconstruction Ω Γ X Xbar`, `avgDitherDist` at `(1/2) • (X + Xbar)`
equals `(1/2) * (avgDitherDist Ω Γ X + avgDitherDist Ω Γ Xbar)`. -/
theorem avgDitherDist_midpoint_eq_of_isConsistentReconstruction
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) (X Xbar : Matrix I J ℝ)
    (hcons : IsConsistentReconstruction Ω Γ X Xbar) :
    avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) =
      (1 / 2 : ℝ) * (avgDitherDist Ω Γ X + avgDitherDist Ω Γ Xbar) := by
  simp only [avgDitherDist_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hsum :
      (∑ p : Fin m × Ω, |(1 / 2 : ℝ) * (X p.2.1.1 p.2.1.2 + Xbar p.2.1.1 p.2.1.2) -
          Γ p.1 p.2.1.1 p.2.1.2|) =
        (1 / 2 : ℝ) *
          ((∑ p : Fin m × Ω, |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|) +
            (∑ p : Fin m × Ω, |Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦
      abs_midpoint_sub_eq_of_oneBitSign_eq
        ((isConsistentReconstruction_iff Ω Γ X Xbar).mp hcons p.1 p.2)
  rw [hsum]; ring

/-- Consistent reconstruction property for jointly sampled `(loc, τ)` measurements: `X` and `Xbar`
agree in `oneBitSign` across all `p : Fin m × Fin m'`. -/
def IsSampleConsistentReconstruction (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) : Prop :=
  ∀ p : Fin m × Fin m',
    oneBitSign (X (loc p).1 (loc p).2 - τ p) = oneBitSign (Xbar (loc p).1 (loc p).2 - τ p)

/-- Definitional expansion of `IsSampleConsistentReconstruction`. -/
theorem isSampleConsistentReconstruction_def (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) :
    IsSampleConsistentReconstruction loc τ X Xbar ↔
      ∀ p : Fin m × Fin m',
        oneBitSign (X (loc p).1 (loc p).2 - τ p) =
          oneBitSign (Xbar (loc p).1 (loc p).2 - τ p) := by rfl

/-- Simp characterization of `IsSampleConsistentReconstruction`. -/
@[simp, grind =]
theorem isSampleConsistentReconstruction_iff (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) :
    IsSampleConsistentReconstruction loc τ X Xbar ↔
      ∀ p : Fin m × Fin m',
        oneBitSign (X (loc p).1 (loc p).2 - τ p) =
          oneBitSign (Xbar (loc p).1 (loc p).2 - τ p) := by rfl

/-- Equivalence between `IsSampleConsistentReconstruction` and vanishing `normalizedHammingDist`
for nonempty `Fin m × Fin m'`. -/
theorem isSampleConsistentReconstruction_iff_normalizedHammingDist_eq_zero
    (hm : 0 < m) (hm' : 0 < m') (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ)
    (X Xbar : Matrix I J ℝ) :
    IsSampleConsistentReconstruction loc τ X Xbar ↔
      normalizedHammingDist
        (fun p : Fin m × Fin m' ↦ oneBitSign (X (loc p).1 (loc p).2 - τ p))
        (fun p : Fin m × Fin m' ↦ oneBitSign (Xbar (loc p).1 (loc p).2 - τ p)) = 0 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin m') := Fin.pos_iff_nonempty.mp hm'
  rw [normalizedHammingDist_eq_zero_iff, funext_iff, isSampleConsistentReconstruction_iff]

/-- Under `IsSampleConsistentReconstruction loc τ X Xbar`, `sampleAvgDitherDist` at
`(1/2) • (X + Xbar)` equals the average of `sampleAvgDitherDist loc τ X` and
`sampleAvgDitherDist loc τ Xbar`. -/
theorem sampleAvgDitherDist_midpoint_eq_of_isSampleConsistentReconstruction
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ)
    (hcons : IsSampleConsistentReconstruction loc τ X Xbar) :
    sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) =
      (1 / 2 : ℝ) * (sampleAvgDitherDist loc τ X + sampleAvgDitherDist loc τ Xbar) := by
  simp only [sampleAvgDitherDist_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hsum :
      (∑ p : Fin m × Fin m', |(1 / 2 : ℝ) * (X (loc p).1 (loc p).2 + Xbar (loc p).1 (loc p).2) -
          τ p|) =
        (1 / 2 : ℝ) *
          ((∑ p : Fin m × Fin m', |X (loc p).1 (loc p).2 - τ p|) +
            (∑ p : Fin m × Fin m', |Xbar (loc p).1 (loc p).2 - τ p|)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ abs_midpoint_sub_eq_of_oneBitSign_eq (hcons p)
  rw [hsum]; ring

open scoped Matrix.Norms.Frobenius in
/-- Parallelogram identity for the Frobenius norm:
`‖X - Xbar‖_F² + ‖X + Xbar‖_F² = 2 (‖X‖_F² + ‖Xbar‖_F²)`. -/
theorem sq_frobeniusNorm_sub_add_sq_frobeniusNorm_add [Fintype I] [Fintype J]
    (X Xbar : Matrix I J ℝ) :
    ‖X - Xbar‖ ^ 2 + ‖X + Xbar‖ ^ 2 = 2 * (‖X‖ ^ 2 + ‖Xbar‖ ^ 2) := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    ← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    Matrix.frobeniusBilin_symm Xbar X]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of the midpoint: `‖(1/2) • (X + Xbar)‖_F² = (1/4) ‖X + Xbar‖_F²`. -/
theorem sq_frobeniusNorm_midpoint [Fintype I] [Fintype J] (X Xbar : Matrix I J ℝ) :
    ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 = (1 / 4 : ℝ) * ‖X + Xbar‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]; ring

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobeniusNorm_sub_le_of_midpoint_concentration [Fintype I] [Fintype J]
    (F : Matrix I J ℝ → ℝ) {α ε R : ℝ} (hα : 0 < α) (_hR : 0 ≤ R)
    (X Xbar : Matrix I J ℝ)
    (hmid : F ((1 / 2 : ℝ) • (X + Xbar)) = (1 / 2 : ℝ) * (F X + F Xbar) - R)
    (hconcX :
      |F X - (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |F Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |F ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ^ 2 ≤
      8 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * R +
        16 * ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) := by
  set N : ℝ := (Fintype.card I : ℝ) * (Fintype.card J : ℝ)
  by_cases hN : N = 0
  · have hcard0 : Fintype.card I = 0 ∨ Fintype.card J = 0 := by simpa [N] using hN
    have hsub0 : X - Xbar = 0 := by
      rcases hcard0 with hI | hJ
      · have := Fintype.card_eq_zero_iff.mp hI; ext i; exact isEmptyElim i
      · have := Fintype.card_eq_zero_iff.mp hJ; ext _ j; exact isEmptyElim j
    rw [hsub0, hN, norm_zero]; norm_num
  have hN_pos : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm hN)
  have hX_lb : ‖X‖ ^ 2 / (2 * α * N) + α / 2 - ε ≤ F X := by linarith [(abs_le.mp hconcX).1]
  have hXbar_lb : ‖Xbar‖ ^ 2 / (2 * α * N) + α / 2 - ε ≤ F Xbar := by
    linarith [(abs_le.mp hconcXbar).1]
  have hMid_lb :
      F ((1 / 2 : ℝ) • (X + Xbar)) - α / 2 - ε ≤
        ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 / (2 * α * N) := by
    linarith [(abs_le.mp hconcMid).2]
  rw [hmid, sq_frobeniusNorm_midpoint] at hMid_lb
  have hcomb :
      (‖X‖ ^ 2 + ‖Xbar‖ ^ 2) / (4 * α * N) - R - 2 * ε ≤
        ((1 / 4 : ℝ) * ‖X + Xbar‖ ^ 2) / (2 * α * N) := by
    have h1 : (‖X‖ ^ 2 / (2 * α * N) + α / 2 - ε +
        (‖Xbar‖ ^ 2 / (2 * α * N) + α / 2 - ε)) / 2 - R - α / 2 - ε ≤
        ((1 / 4 : ℝ) * ‖X + Xbar‖ ^ 2) / (2 * α * N) := by linarith
    refine le_trans ?_ h1; ring_nf; rfl
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 8 * α * N)
  have h1 :
      8 * α * N * ((‖X‖ ^ 2 + ‖Xbar‖ ^ 2) / (4 * α * N) - R - 2 * ε) =
        2 * (‖X‖ ^ 2 + ‖Xbar‖ ^ 2) - 8 * α * N * R - 16 * ε * α * N := by
    field_simp [hα.ne', hN_pos.ne']; ring
  have h2 :
      8 * α * N * (((1 / 4 : ℝ) * ‖X + Xbar‖ ^ 2) / (2 * α * N)) = ‖X + Xbar‖ ^ 2 := by
    field_simp [hα.ne', hN_pos.ne']; ring
  have hadd : 2 * (‖X‖ ^ 2 + ‖Xbar‖ ^ 2) - 8 * α * N * R - 16 * ε * α * N ≤ ‖X + Xbar‖ ^ 2 := by
    linarith
  have hpar := sq_frobeniusNorm_sub_add_sq_frobeniusNorm_add X Xbar
  linarith

private lemma sqrt_sixteen_mul (ε α N : ℝ) :
    Real.sqrt (16 * ε * α * N) = 4 * Real.sqrt (ε * α * N) := by
  have h16 : 16 * ε * α * N = (4 : ℝ) ^ 2 * (ε * α * N) := by ring
  rw [h16, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end MidpointAndParallelogram

/-! ### 2. Theorem 1: Consistent One-Bit Matrix Recovery -/

section Theorem1ConsistentRecovery

variable {I J : Type*} {m m' : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius recovery bound of **Theorem 1** (`\label{thr_1}`,
`\eqref{a_9}`–`\eqref{a_12}`) for fixed-mask `avgDitherDist`: `‖X - Xbar‖_F² ≤ 16 ε α |I| |J|`. -/
theorem theorem1_consistent_recovery_sq_bound [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) {α ε : ℝ} (hα : 0 < α)
    (X Xbar : Matrix I J ℝ) (hcons : IsConsistentReconstruction Ω Γ X Xbar)
    (hconcX :
      |avgDitherDist Ω Γ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |avgDitherDist Ω Γ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ^ 2 ≤ 16 * ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) := by
  have hmid : avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) =
      (1 / 2 : ℝ) * (avgDitherDist Ω Γ X + avgDitherDist Ω Γ Xbar) - 0 := by
    rw [sub_zero]
    exact avgDitherDist_midpoint_eq_of_isConsistentReconstruction Ω Γ X Xbar hcons
  simpa using sq_frobeniusNorm_sub_le_of_midpoint_concentration
    (avgDitherDist Ω Γ) hα le_rfl X Xbar hmid hconcX hconcXbar hconcMid

open scoped Matrix.Norms.Frobenius in
/-- Deterministic **Theorem 1** (`\label{thr_1}`, equation `\eqref{a_5}`) for `avgDitherDist`:
`‖X - Xbar‖_F ≤ 4 √(ε α |I| |J|)`. -/
theorem theorem1_consistent_recovery_bound [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) {α ε : ℝ} (hα : 0 < α)
    (X Xbar : Matrix I J ℝ) (hcons : IsConsistentReconstruction Ω Γ X Xbar)
    (hconcX :
      |avgDitherDist Ω Γ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |avgDitherDist Ω Γ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ≤
      4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) := by
  have hsq := theorem1_consistent_recovery_sq_bound Ω Γ hα X Xbar hcons
    hconcX hconcXbar hconcMid
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), sqrt_sixteen_mul] at hsqrt
  exact hsqrt

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius recovery bound of **Theorem 1** in the joint
random-sampling model `sampleAvgDitherDist`: `‖X - Xbar‖_F² ≤ 16 ε α |I| |J|`. -/
theorem theorem1_sample_consistent_recovery_sq_bound [Fintype I] [Fintype J]
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) {α ε : ℝ} (hα : 0 < α)
    (X Xbar : Matrix I J ℝ) (hcons : IsSampleConsistentReconstruction loc τ X Xbar)
    (hconcX :
      |sampleAvgDitherDist loc τ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |sampleAvgDitherDist loc τ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ^ 2 ≤ 16 * ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) := by
  have hmid : sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) =
      (1 / 2 : ℝ) * (sampleAvgDitherDist loc τ X + sampleAvgDitherDist loc τ Xbar) - 0 := by
    rw [sub_zero]
    exact sampleAvgDitherDist_midpoint_eq_of_isSampleConsistentReconstruction loc τ X Xbar hcons
  simpa using sq_frobeniusNorm_sub_le_of_midpoint_concentration
    (sampleAvgDitherDist loc τ) hα le_rfl X Xbar hmid hconcX hconcXbar hconcMid

open scoped Matrix.Norms.Frobenius in
/-- Deterministic **Theorem 1** (`\label{thr_1}`, equation `\eqref{a_5}`) in the joint
random-sampling model: `‖X - Xbar‖_F ≤ 4 √(ε α |I| |J|)`. -/
theorem theorem1_sample_consistent_recovery_bound [Fintype I] [Fintype J]
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) {α ε : ℝ} (hα : 0 < α)
    (X Xbar : Matrix I J ℝ) (hcons : IsSampleConsistentReconstruction loc τ X Xbar)
    (hconcX :
      |sampleAvgDitherDist loc τ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |sampleAvgDitherDist loc τ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ≤
      4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) := by
  have hsq := theorem1_sample_consistent_recovery_sq_bound loc τ hα X Xbar hcons
    hconcX hconcXbar hconcMid
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), sqrt_sixteen_mul] at hsqrt
  exact hsqrt

open scoped Matrix.Norms.Frobenius in
/-- Unconditional high-probability **Theorem 1** (`\label{thr_1}`, `\eqref{a_5}`) for full-mask
independent uniform dithers `Γ`: with zero callback hypotheses, the uniform consistent recovery
bound holds simultaneously for all `X, Xbar ∈ K_r` with failure probability at most
`2 exp(-ε² m |I| |J| / (4 α²))`. -/
theorem theorem1_consistent_recovery_prob_le_univ {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {m : ℕ} (hm : 0 < m) (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hindep : iIndepFun (fun (p : Fin m × (Finset.univ : Finset (I × J))) ω ↦
      Γ ω p.1 p.2.1.1 p.2.1.2) μ)
    (hlaw : ∀ (ℓ : Fin m) (i : I) (j : J),
      HasLaw (fun ω ↦ Γ ω ℓ i j) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt ((2 * r : ℕ) : ℝ) / ε) ≤
        ε ^ 2 * ((m : ℝ) * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
        IsConsistentReconstruction Finset.univ (Γ ω) X Xbar →
        ‖X - Xbar‖ ≤
          4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) /
        (4 * α ^ 2)) := by
  have hlem2 := lemma2_uniform_concentration_fixedMask_univ hm (2 * r) hα hε Γ hindep hlaw hsample
  refine (measureReal_mono ?_).trans hlem2
  intro ω hnot hconc
  apply hnot
  intro X hX Xbar hXbar hcons
  have hmono := lowRankMaxBall_mono_rank (I := I) (J := J) (by omega : r ≤ 2 * r) α
  exact theorem1_consistent_recovery_bound Finset.univ (Γ ω) hα X Xbar hcons
    (hconc X (hmono hX)) (hconc Xbar (hmono hXbar))
    (hconc ((1 / 2 : ℝ) • (X + Xbar)) (midpoint_mem_lowRankMaxBall hX hXbar))

open scoped Matrix.Norms.Frobenius in
/-- Unconditional high-probability **Theorem 1** (`\label{thr_1}`, `\eqref{a_5}`) in the joint
random-sampling model: for uniformly sampled entry locations `loc` and independent uniform dithers
`τ ~ U(-α, α]`, the uniform consistent recovery bound holds simultaneously for all `X, Xbar ∈ K_r`
with failure probability at most `2 exp(-ε² m m' / (4 α²))`. -/
theorem theorem1_consistent_recovery_prob_le_jointSample {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt ((2 * r : ℕ) : ℝ) / ε) ≤ ε ^ 2 * ((m : ℝ) * (m' : ℝ))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
        IsSampleConsistentReconstruction (loc ω) (τ ω) X Xbar →
        ‖X - Xbar‖ ≤
          4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) := by
  have hlem2 := lemma2_uniform_concentration_jointSample hm hm' (2 * r) hα hε loc τ
    hindep hloc hτ hindep_pair hsample
  refine (measureReal_mono ?_).trans hlem2
  intro ω hnot hconc
  apply hnot
  intro X hX Xbar hXbar hcons
  have hmono := lowRankMaxBall_mono_rank (I := I) (J := J) (by omega : r ≤ 2 * r) α
  exact theorem1_sample_consistent_recovery_bound (loc ω) (τ ω) hα X Xbar hcons
    (hconc X (hmono hX)) (hconc Xbar (hmono hXbar))
    (hconc ((1 / 2 : ℝ) • (X + Xbar)) (midpoint_mem_lowRankMaxBall hX hXbar))

open scoped Matrix.Norms.Frobenius in
/-- Polynomial sample-complexity variant of `theorem1_consistent_recovery_prob_le_jointSample`
via `sampleComplexity_log_le_of_poly`. -/
theorem theorem1_consistent_recovery_prob_le_jointSample_of_poly {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (hpoly :
      2048 * α ^ 3 * ((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ) *
        Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt ((2 * r : ℕ) : ℝ) / ε ^ 3 ≤ (m : ℝ) * (m' : ℝ)) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
        IsSampleConsistentReconstruction (loc ω) (τ ω) X Xbar →
        ‖X - Xbar‖ ≤
          4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) :=
  theorem1_consistent_recovery_prob_le_jointSample hm hm' r hα hε loc τ
    hindep hloc hτ hindep_pair
    (sampleComplexity_log_le_of_poly (Fintype.card I) (Fintype.card J) (2 * r) hα.le hε hpoly)

open scoped Matrix.Norms.Frobenius in
/-- Repaired polynomial `O((m m')^{-1/3})` Corollary 1 variant of
`theorem1_consistent_recovery_prob_le_jointSample` via `corollary1_poly_rate_iff` at rank
`2 * r`. -/
theorem theorem1_consistent_recovery_prob_le_jointSample_of_poly_rate {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (hrate :
      (2048 * α ^ 3 * ((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ) *
        Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt ((2 * r : ℕ) : ℝ) / ((m : ℝ) * (m' : ℝ))) ^ ((1 : ℝ) / 3) ≤ ε) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
        IsSampleConsistentReconstruction (loc ω) (τ ω) X Xbar →
        ‖X - Xbar‖ ≤
          4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) :=
  theorem1_consistent_recovery_prob_le_jointSample_of_poly hm hm' r hα hε loc τ
    hindep hloc hτ hindep_pair ((corollary1_poly_rate_iff hm hm' hα.le hε).mpr hrate)

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Theorem 1 at the sharp `Õ((m m')^{-1/2})`
concentration rate (`Õ((m m')^{-1/4})` recovery error), wired directly from
`sampleComplexity_log_le_sqrt_log` at rank `2 * r`. -/
theorem theorem1_consistent_recovery_prob_le_jointSample_sqrt_log_rate {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) (hr : 0 < r) {α : ℝ} (hα : 0 < α)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ) :
    let A : ℝ :=
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ))
    let K : ℝ :=
      64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
        Real.sqrt ((2 * r : ℕ) : ℝ)
    let B : ℝ := max 3 (1 + K / Real.sqrt A)
    let ε : ℝ := Real.sqrt (A * Real.log (B * ((m : ℝ) * (m' : ℝ))) / ((m : ℝ) * (m' : ℝ)))
    0 < ε ∧
      μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
        ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
          IsSampleConsistentReconstruction (loc ω) (τ ω) X Xbar →
          ‖X - Xbar‖ ≤
            4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))} ≤
        2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) := by
  obtain ⟨hε, hsample⟩ :=
    sampleComplexity_log_le_sqrt_log (Fintype.card I) (Fintype.card J) (2 * r) m m'
      Fintype.card_pos Fintype.card_pos (Nat.mul_pos (by decide) hr) hm hm' hα
  exact ⟨hε, theorem1_consistent_recovery_prob_le_jointSample hm hm' r hα hε loc τ
    hindep hloc hτ hindep_pair hsample⟩

end Theorem1ConsistentRecovery

/-! ### 3. Theorem 2: Inconsistent One-Bit Matrix Recovery -/

section Theorem2InconsistentRecovery

variable {I J : Type*} {m m' : ℕ}

/-- Sign-disagreement penalty `R` from Appendix B:
`R = (1 / (m |Ω|)) ∑_{(i,j,ℓ) ∈ G} min(|X_{i,j} - τ_{i,j}^{(ℓ)}|, |Xbar_{i,j} - τ_{i,j}^{(ℓ)}|)`
over the disagreement set `G`. -/
noncomputable def disagreementResidual (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Xbar : Matrix I J ℝ) : ℝ := by
  classical
  exact (1 / ((m : ℝ) * (Ω.card : ℝ))) *
    ∑ p : Fin m × Ω,
      if oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) ≠
          oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) then
        min |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|
          |Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|
      else 0

/-- Definitional expansion of `disagreementResidual`. -/
theorem disagreementResidual_def (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Xbar : Matrix I J ℝ) :
    disagreementResidual Ω Γ X Xbar =
      (by
        classical
        exact (1 / ((m : ℝ) * (Ω.card : ℝ))) *
          ∑ p : Fin m × Ω,
            if oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) ≠
                oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) then
              min |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|
                |Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|
            else 0) := by rfl

/-- `disagreementResidual` is always nonnegative. -/
theorem disagreementResidual_nonneg (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Xbar : Matrix I J ℝ) : 0 ≤ disagreementResidual Ω Γ X Xbar := by
  classical
  rw [disagreementResidual_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Exact midpoint decomposition of `avgDitherDist` (`\label{p_4}` in Appendix B):
`T_ave((1/2)(X + Xbar)) = (1/2)(T_ave(X) + T_ave(Xbar)) - R`. -/
theorem avgDitherDist_midpoint_eq_sub_disagreementResidual
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) (X Xbar : Matrix I J ℝ) :
    avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) =
      (1 / 2 : ℝ) * (avgDitherDist Ω Γ X + avgDitherDist Ω Γ Xbar) -
        disagreementResidual Ω Γ X Xbar := by
  classical
  simp only [avgDitherDist_def, disagreementResidual_def, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  have hsum :
      (∑ p : Fin m × Ω, |(1 / 2 : ℝ) * (X p.2.1.1 p.2.1.2 + Xbar p.2.1.1 p.2.1.2) -
          Γ p.1 p.2.1.1 p.2.1.2|) =
        (1 / 2 : ℝ) *
          ((∑ p : Fin m × Ω, |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|) +
            (∑ p : Fin m × Ω, |Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|)) -
        ∑ p : Fin m × Ω,
          if oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) ≠
              oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) then
            min |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|
              |Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|
          else 0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h :
        oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) =
          oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2)
    · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte, sub_zero]
      exact abs_midpoint_sub_eq_of_oneBitSign_eq h
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact abs_midpoint_sub_eq_of_oneBitSign_ne h
  rw [hsum]; ring

/-- When `|x| ≤ α`, `|xbar| ≤ α`, and `oneBitSign (x - τ) ≠ oneBitSign (xbar - τ)`,
`min |x - τ| |xbar - τ| ≤ α`. -/
theorem min_abs_sub_le_of_oneBitSign_ne {x xbar τ α : ℝ}
    (hx : |x| ≤ α) (hxbar : |xbar| ≤ α)
    (hne : oneBitSign (x - τ) ≠ oneBitSign (xbar - τ)) :
    min |x - τ| |xbar - τ| ≤ α := by
  have hx_b := abs_le.mp hx
  have hxbar_b := abs_le.mp hxbar
  have hmin_le : 2 * min |x - τ| |xbar - τ| ≤ |x - τ| + |xbar - τ| := by
    linarith [min_le_left |x - τ| |xbar - τ|, min_le_right |x - τ| |xbar - τ|]
  have hsum_le : |x - τ| + |xbar - τ| ≤ 2 * α := by
    rw [ne_eq, oneBitSign_eq_iff] at hne
    by_cases h1 : 0 ≤ x - τ
    · have h2 : xbar - τ < 0 := not_le.mp fun h2 ↦ hne ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      rw [abs_of_nonneg h1, abs_of_neg h2]; linarith
    · have h1' : x - τ < 0 := not_le.mp h1
      have h2 : 0 ≤ xbar - τ := by
        by_contra h2; exact hne ⟨fun hx' ↦ (h1 hx').elim, fun hxbar' ↦ (h2 hxbar').elim⟩
      rw [abs_of_neg h1', abs_of_nonneg h2]; linarith
  linarith

/-- Upper bound `R ≤ α * normalizedHammingDist vec(R) vec(Rbar)`. -/
theorem disagreementResidual_le_mul_normalizedHammingDist
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) {α : ℝ} (X Xbar : Matrix I J ℝ)
    (hX : ∀ ω ∈ Ω, |X ω.1 ω.2| ≤ α) (hXbar : ∀ ω ∈ Ω, |Xbar ω.1 ω.2| ≤ α) :
    disagreementResidual Ω Γ X Xbar ≤
      α * normalizedHammingDist
        (fun p : Fin m × Ω ↦ oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2))
        (fun p : Fin m × Ω ↦ oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2)) := by
  classical
  rw [disagreementResidual_def, normalizedHammingDist_eq_sum_ite]
  have hcard : ((Fintype.card (Fin m × Ω) : ℝ)⁻¹) = 1 / ((m : ℝ) * (Ω.card : ℝ)) := by
    simp [Fintype.card_prod, Nat.cast_mul, one_div]
  rw [mul_left_comm, hcard]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp :
      oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) =
        oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2)
  · simp only [ne_eq, hp, not_true_eq_false, ↓reduceIte, mul_zero, le_rfl]
  · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte, mul_one]
    exact min_abs_sub_le_of_oneBitSign_ne (hX p.2.1 p.2.2) (hXbar p.2.1 p.2.2) hp

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius recovery bound of Appendix B:
`‖X - Xbar‖_F² ≤ 8 α |I| |J| R + 16 ε α |I| |J|`. -/
theorem theorem2_inconsistent_recovery_sq_bound_of_residual [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) {α ε : ℝ} (hα : 0 < α)
    (X Xbar : Matrix I J ℝ)
    (hconcX :
      |avgDitherDist Ω Γ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |avgDitherDist Ω Γ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ^ 2 ≤
      8 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
        disagreementResidual Ω Γ X Xbar +
      16 * ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) :=
  sq_frobeniusNorm_sub_le_of_midpoint_concentration (avgDitherDist Ω Γ) hα
    (disagreementResidual_nonneg Ω Γ X Xbar) X Xbar
    (avgDitherDist_midpoint_eq_sub_disagreementResidual Ω Γ X Xbar)
    hconcX hconcXbar hconcMid

open scoped Matrix.Norms.Frobenius in
private lemma norm_sub_le_of_residual_bound [Fintype I] [Fintype J]
    {α ε R dH : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hdH : 0 ≤ dH)
    (X Xbar : Matrix I J ℝ)
    (hsq1 : ‖X - Xbar‖ ^ 2 ≤
      8 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * R +
        16 * ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))
    (hR : R ≤ α * dH) :
    ‖X - Xbar‖ ≤
      4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) +
        2 * α * Real.sqrt (2 * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * dH) := by
  set N : ℝ := (Fintype.card I : ℝ) * (Fintype.card J : ℝ)
  have ha_nn : 0 ≤ ε * α * N := by positivity
  have hb_nn : 0 ≤ 2 * N * dH := by positivity
  have hcross :
      0 ≤ 2 * (4 * Real.sqrt (ε * α * N)) * (2 * α * Real.sqrt (2 * N * dH)) := by
    positivity
  have hsum_sq :
      16 * ε * α * N + 8 * α ^ 2 * N * dH =
        (4 * Real.sqrt (ε * α * N)) ^ 2 + (2 * α * Real.sqrt (2 * N * dH)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; ring
  have hsq2 :
      ‖X - Xbar‖ ^ 2 ≤
        (4 * Real.sqrt (ε * α * N) + 2 * α * Real.sqrt (2 * N * dH)) ^ 2 :=
    calc ‖X - Xbar‖ ^ 2
        ≤ 8 * α * N * R + 16 * ε * α * N := hsq1
      _ ≤ 8 * α * N * (α * dH) + 16 * ε * α * N := by gcongr
      _ = 16 * ε * α * N + 8 * α ^ 2 * N * dH := by ring
      _ = (4 * Real.sqrt (ε * α * N)) ^ 2 + (2 * α * Real.sqrt (2 * N * dH)) ^ 2 := hsum_sq
      _ ≤ (4 * Real.sqrt (ε * α * N) + 2 * α * Real.sqrt (2 * N * dH)) ^ 2 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hsq2
  have hrhs_nn : 0 ≤ 4 * Real.sqrt (ε * α * N) + 2 * α * Real.sqrt (2 * N * dH) := by positivity
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt

open scoped Matrix.Norms.Frobenius in
/-- Deterministic **Theorem 2** (`\label{thr_2}`, equation `\eqref{noc}`) for `avgDitherDist`:
`‖X - Xbar‖_F ≤ 4 √(ε α |I| |J|) + 2 α √(2 |I| |J| d_H(vec(R), vec(Rbar)))`. -/
theorem theorem2_inconsistent_recovery_bound [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (X Xbar : Matrix I J ℝ)
    (hX : ∀ ω ∈ Ω, |X ω.1 ω.2| ≤ α) (hXbar : ∀ ω ∈ Ω, |Xbar ω.1 ω.2| ≤ α)
    (hconcX :
      |avgDitherDist Ω Γ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |avgDitherDist Ω Γ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |avgDitherDist Ω Γ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    let rVec : Fin m × Ω → ℝ :=
      fun p ↦ oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2)
    let rbarVec : Fin m × Ω → ℝ :=
      fun p ↦ oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2)
    ‖X - Xbar‖ ≤
      4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) +
        2 * α * Real.sqrt (2 * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          normalizedHammingDist rVec rbarVec) :=
  norm_sub_le_of_residual_bound hα.le hε (normalizedHammingDist_nonneg _ _) X Xbar
    (theorem2_inconsistent_recovery_sq_bound_of_residual Ω Γ hα X Xbar hconcX hconcXbar hconcMid)
    (disagreementResidual_le_mul_normalizedHammingDist Ω Γ X Xbar hX hXbar)

/-- Sign-disagreement penalty `R` in the joint random-sampling model `(loc, τ)`. -/
noncomputable def sampleDisagreementResidual (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) : ℝ := by
  classical
  exact (1 / ((m : ℝ) * (m' : ℝ))) *
    ∑ p : Fin m × Fin m',
      if oneBitSign (X (loc p).1 (loc p).2 - τ p) ≠
          oneBitSign (Xbar (loc p).1 (loc p).2 - τ p) then
        min |X (loc p).1 (loc p).2 - τ p| |Xbar (loc p).1 (loc p).2 - τ p|
      else 0

/-- Definitional expansion of `sampleDisagreementResidual`. -/
theorem sampleDisagreementResidual_def (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) :
    sampleDisagreementResidual loc τ X Xbar =
      (by
        classical
        exact (1 / ((m : ℝ) * (m' : ℝ))) *
          ∑ p : Fin m × Fin m',
            if oneBitSign (X (loc p).1 (loc p).2 - τ p) ≠
                oneBitSign (Xbar (loc p).1 (loc p).2 - τ p) then
              min |X (loc p).1 (loc p).2 - τ p| |Xbar (loc p).1 (loc p).2 - τ p|
            else 0) := by rfl

/-- `sampleDisagreementResidual` is always nonnegative. -/
theorem sampleDisagreementResidual_nonneg (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) :
    0 ≤ sampleDisagreementResidual loc τ X Xbar := by
  classical
  rw [sampleDisagreementResidual_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Exact midpoint decomposition of `sampleAvgDitherDist` in the joint random-sampling model. -/
theorem sampleAvgDitherDist_midpoint_eq_sub_sampleDisagreementResidual
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) (X Xbar : Matrix I J ℝ) :
    sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) =
      (1 / 2 : ℝ) * (sampleAvgDitherDist loc τ X + sampleAvgDitherDist loc τ Xbar) -
        sampleDisagreementResidual loc τ X Xbar := by
  classical
  simp only [sampleAvgDitherDist_def, sampleDisagreementResidual_def, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  have hsum :
      (∑ p : Fin m × Fin m',
          |(1 / 2 : ℝ) * (X (loc p).1 (loc p).2 + Xbar (loc p).1 (loc p).2) - τ p|) =
        (1 / 2 : ℝ) *
          ((∑ p : Fin m × Fin m', |X (loc p).1 (loc p).2 - τ p|) +
            (∑ p : Fin m × Fin m', |Xbar (loc p).1 (loc p).2 - τ p|)) -
        ∑ p : Fin m × Fin m',
          if oneBitSign (X (loc p).1 (loc p).2 - τ p) ≠
              oneBitSign (Xbar (loc p).1 (loc p).2 - τ p) then
            min |X (loc p).1 (loc p).2 - τ p| |Xbar (loc p).1 (loc p).2 - τ p|
          else 0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h :
        oneBitSign (X (loc p).1 (loc p).2 - τ p) =
          oneBitSign (Xbar (loc p).1 (loc p).2 - τ p)
    · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte, sub_zero]
      exact abs_midpoint_sub_eq_of_oneBitSign_eq h
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact abs_midpoint_sub_eq_of_oneBitSign_ne h
  rw [hsum]; ring

/-- Upper bound `sampleDisagreementResidual ≤ α * normalizedHammingDist vec(R) vec(Rbar)`. -/
theorem sampleDisagreementResidual_le_mul_normalizedHammingDist
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) {α : ℝ}
    (X Xbar : Matrix I J ℝ)
    (hX : ∀ i j, |X i j| ≤ α) (hXbar : ∀ i j, |Xbar i j| ≤ α) :
    sampleDisagreementResidual loc τ X Xbar ≤
      α * normalizedHammingDist
        (fun p : Fin m × Fin m' ↦ oneBitSign (X (loc p).1 (loc p).2 - τ p))
        (fun p : Fin m × Fin m' ↦ oneBitSign (Xbar (loc p).1 (loc p).2 - τ p)) := by
  classical
  rw [sampleDisagreementResidual_def, normalizedHammingDist_eq_sum_ite]
  have hcard : ((Fintype.card (Fin m × Fin m') : ℝ)⁻¹) = 1 / ((m : ℝ) * (m' : ℝ)) := by
    simp [Fintype.card_prod, Nat.cast_mul, one_div]
  rw [mul_left_comm, hcard]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp :
      oneBitSign (X (loc p).1 (loc p).2 - τ p) =
        oneBitSign (Xbar (loc p).1 (loc p).2 - τ p)
  · simp only [ne_eq, hp, not_true_eq_false, ↓reduceIte, mul_zero, le_rfl]
  · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte, mul_one]
    exact min_abs_sub_le_of_oneBitSign_ne (hX (loc p).1 (loc p).2) (hXbar (loc p).1 (loc p).2) hp

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius recovery bound of Appendix B in the joint random-sampling
model: `‖X - Xbar‖_F² ≤ 8 α |I| |J| R + 16 ε α |I| |J|`. -/
theorem theorem2_sample_inconsistent_recovery_sq_bound_of_residual [Fintype I] [Fintype J]
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) {α ε : ℝ} (hα : 0 < α)
    (X Xbar : Matrix I J ℝ)
    (hconcX :
      |sampleAvgDitherDist loc τ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |sampleAvgDitherDist loc τ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    ‖X - Xbar‖ ^ 2 ≤
      8 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
        sampleDisagreementResidual loc τ X Xbar +
      16 * ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) :=
  sq_frobeniusNorm_sub_le_of_midpoint_concentration (sampleAvgDitherDist loc τ) hα
    (sampleDisagreementResidual_nonneg loc τ X Xbar) X Xbar
    (sampleAvgDitherDist_midpoint_eq_sub_sampleDisagreementResidual loc τ X Xbar)
    hconcX hconcXbar hconcMid

open scoped Matrix.Norms.Frobenius in
/-- Deterministic **Theorem 2** (`\label{thr_2}`, `\eqref{noc}`) in the joint random-sampling
model: `‖X - Xbar‖_F ≤ 4 √(ε α |I| |J|) + 2 α √(2 |I| |J| d_H(vec(R), vec(Rbar)))`. -/
theorem theorem2_sample_inconsistent_recovery_bound [Fintype I] [Fintype J]
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (X Xbar : Matrix I J ℝ)
    (hX : ∀ i j, |X i j| ≤ α) (hXbar : ∀ i j, |Xbar i j| ≤ α)
    (hconcX :
      |sampleAvgDitherDist loc τ X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcXbar :
      |sampleAvgDitherDist loc τ Xbar -
        (α / 2 + ‖Xbar‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε)
    (hconcMid :
      |sampleAvgDitherDist loc τ ((1 / 2 : ℝ) • (X + Xbar)) -
        (α / 2 + ‖(1 / 2 : ℝ) • (X + Xbar)‖ ^ 2 /
          (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε) :
    let rVec : Fin m × Fin m' → ℝ :=
      fun p ↦ oneBitSign (X (loc p).1 (loc p).2 - τ p)
    let rbarVec : Fin m × Fin m' → ℝ :=
      fun p ↦ oneBitSign (Xbar (loc p).1 (loc p).2 - τ p)
    ‖X - Xbar‖ ≤
      4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) +
        2 * α * Real.sqrt (2 * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          normalizedHammingDist rVec rbarVec) :=
  norm_sub_le_of_residual_bound hα.le hε (normalizedHammingDist_nonneg _ _) X Xbar
    (theorem2_sample_inconsistent_recovery_sq_bound_of_residual loc τ hα X Xbar
      hconcX hconcXbar hconcMid)
    (sampleDisagreementResidual_le_mul_normalizedHammingDist loc τ X Xbar hX hXbar)

open scoped Matrix.Norms.Frobenius in
/-- Unconditional high-probability **Theorem 2** (`\label{thr_2}`, `\eqref{noc}`) for full-mask
independent uniform dithers `Γ`: with zero callback hypotheses, the Hamming-penalized recovery
bound holds simultaneously for all `X, Xbar ∈ K_r` with failure probability at most
`2 exp(-ε² m |I| |J| / (4 α²))`. -/
theorem theorem2_inconsistent_recovery_prob_le_univ {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {m : ℕ} (hm : 0 < m) (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hindep : iIndepFun (fun (p : Fin m × (Finset.univ : Finset (I × J))) ω ↦
      Γ ω p.1 p.2.1.1 p.2.1.2) μ)
    (hlaw : ∀ (ℓ : Fin m) (i : I) (j : J),
      HasLaw (fun ω ↦ Γ ω ℓ i j) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt ((2 * r : ℕ) : ℝ) / ε) ≤
        ε ^ 2 * ((m : ℝ) * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
        ‖X - Xbar‖ ≤
          4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) +
            2 * α * Real.sqrt (2 * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
              normalizedHammingDist
                (fun p : Fin m × (Finset.univ : Finset (I × J)) ↦
                  oneBitSign (X p.2.1.1 p.2.1.2 - Γ ω p.1 p.2.1.1 p.2.1.2))
                (fun p : Fin m × (Finset.univ : Finset (I × J)) ↦
                  oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ ω p.1 p.2.1.1 p.2.1.2)))} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) /
        (4 * α ^ 2)) := by
  have hlem2 := lemma2_uniform_concentration_fixedMask_univ hm (2 * r) hα hε Γ hindep hlaw hsample
  refine (measureReal_mono ?_).trans hlem2
  intro ω hnot hconc
  apply hnot
  intro X hX Xbar hXbar
  have hmono := lowRankMaxBall_mono_rank (I := I) (J := J) (by omega : r ≤ 2 * r) α
  exact theorem2_inconsistent_recovery_bound Finset.univ (Γ ω) hα hε.le X Xbar
    (fun p _ ↦ ((mem_lowRankMaxBall_iff r α X).mp hX).2 p.1 p.2)
    (fun p _ ↦ ((mem_lowRankMaxBall_iff r α Xbar).mp hXbar).2 p.1 p.2)
    (hconc X (hmono hX)) (hconc Xbar (hmono hXbar))
    (hconc ((1 / 2 : ℝ) • (X + Xbar)) (midpoint_mem_lowRankMaxBall hX hXbar))

open scoped Matrix.Norms.Frobenius in
/-- Unconditional high-probability **Theorem 2** (`\label{thr_2}`, `\eqref{noc}`) in the joint
random-sampling model: for uniformly sampled entry locations `loc` and independent uniform dithers
`τ ~ U(-α, α]`, the Hamming-penalized recovery bound holds simultaneously for all `X, Xbar ∈ K_r`
with failure probability at most `2 exp(-ε² m m' / (4 α²))`. -/
theorem theorem2_inconsistent_recovery_prob_le_jointSample {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * ((2 * r : ℕ) : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt ((2 * r : ℕ) : ℝ) / ε) ≤ ε ^ 2 * ((m : ℝ) * (m' : ℝ))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Xbar ∈ lowRankMaxBall (I := I) (J := J) r α,
        ‖X - Xbar‖ ≤
          4 * Real.sqrt (ε * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) +
            2 * α * Real.sqrt (2 * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
              normalizedHammingDist
                (fun p : Fin m × Fin m' ↦ oneBitSign (X (loc ω p).1 (loc ω p).2 - τ ω p))
                (fun p : Fin m × Fin m' ↦ oneBitSign (Xbar (loc ω p).1 (loc ω p).2 - τ ω p)))} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) := by
  have hlem2 := lemma2_uniform_concentration_jointSample hm hm' (2 * r) hα hε loc τ
    hindep hloc hτ hindep_pair hsample
  refine (measureReal_mono ?_).trans hlem2
  intro ω hnot hconc
  apply hnot
  intro X hX Xbar hXbar
  have hmono := lowRankMaxBall_mono_rank (I := I) (J := J) (by omega : r ≤ 2 * r) α
  exact theorem2_sample_inconsistent_recovery_bound (loc ω) (τ ω) hα hε.le X Xbar
    (fun i j ↦ ((mem_lowRankMaxBall_iff r α X).mp hX).2 i j)
    (fun i j ↦ ((mem_lowRankMaxBall_iff r α Xbar).mp hXbar).2 i j)
    (hconc X (hmono hX)) (hconc Xbar (hmono hXbar))
    (hconc ((1 / 2 : ℝ) • (X + Xbar)) (midpoint_mem_lowRankMaxBall hX hXbar))

end Theorem2InconsistentRecovery

/-! ### 4. Joint `2 × 2` Intended-Domain Non-Vacuity Witness -/

section NonVacuity

open scoped Matrix.Norms.Frobenius in
/-- Joint `2 × 2` intended-domain non-vacuity witness for Theorems 1 and 2: exhibits two rank-`1`
matrices `X, Xbar ∈ K_1` (`α = 1`) and a concrete product uniform-dither probability space with
`m = 20000` sequences satisfying every hypothesis of `theorem1_consistent_recovery_prob_le_univ`
and `theorem2_inconsistent_recovery_prob_le_univ` with non-trivial failure bound `< 1`. -/
theorem recoveryGuarantees_twoByTwo_nonvacuity :
    ∃ (X Xbar : Matrix (Fin 2) (Fin 2) ℝ)
      (μ : Measure (Fin 20000 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ))
      (Γ : (Fin 20000 × (Finset.univ : Finset (Fin 2 × Fin 2)) → ℝ) →
        Fin 20000 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧
      X.rank = 1 ∧ X ∈ lowRankMaxBall 1 1 ∧ Xbar ∈ lowRankMaxBall 1 1 ∧ X ≠ Xbar ∧
      iIndepFun (fun (p : Fin 20000 × (Finset.univ : Finset (Fin 2 × Fin 2))) ω ↦
        Γ ω p.1 p.2.1.1 p.2.1.2) μ ∧
      (∀ (ℓ : Fin 20000) (i j : Fin 2),
        HasLaw (fun ω ↦ Γ ω ℓ i j) (TauCeti.Probability.uniformMeasure (-1) 1) μ) ∧
      32 * (1 : ℝ) ^ 2 *
          (((Fintype.card (Fin 2) : ℝ) + (Fintype.card (Fin 2) : ℝ)) * ((2 * 1 : ℕ) : ℝ)) *
          Real.log (1 + 64 * 1 *
            Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) *
            Real.sqrt ((2 * 1 : ℕ) : ℝ) / 1) ≤
        (1 : ℝ) ^ 2 *
          ((20000 : ℝ) * ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ))) ∧
      2 * Real.exp (-(1 : ℝ) ^ 2 *
          ((20000 : ℝ) * ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ))) /
          (4 * (1 : ℝ) ^ 2)) < 1 := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let μ : Measure (Fin 20000 × Ω → ℝ) := Measure.pi fun _ ↦ ν
  let Γ : (Fin 20000 × Ω → ℝ) → Fin 20000 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ℓ ↦ Matrix.of fun i j ↦ ω (ℓ, ⟨(i, j), Finset.mem_univ _⟩)
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Xbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 0]
  have rank_diag : ∀ c : ℝ, c ≠ 0 → (Matrix.diagonal ![c, (0 : ℝ)]).rank = 1 := fun c hc ↦ by
    rw [Matrix.rank_diagonal, Fintype.card_subtype, show (Finset.univ.filter fun i : Fin 2 ↦
      (![c, 0] : Fin 2 → ℝ) i ≠ 0) = {(0 : Fin 2)} from by ext i; fin_cases i <;> simp [hc]]; rfl
  have hX_rank : X.rank = 1 := rank_diag 1 one_ne_zero
  have hX_ball : X ∈ lowRankMaxBall 1 1 := (mem_lowRankMaxBall_iff 1 1 X).mpr
    ⟨hX_rank.le, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [X]⟩
  have hXbar_ball : Xbar ∈ lowRankMaxBall 1 1 := (mem_lowRankMaxBall_iff 1 1 Xbar).mpr
    ⟨(rank_diag (1 / 2) (by norm_num)).le,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Xbar]⟩
  have hsample :
      32 * (1 : ℝ) ^ 2 *
          (((Fintype.card (Fin 2) : ℝ) + (Fintype.card (Fin 2) : ℝ)) * ((2 * 1 : ℕ) : ℝ)) *
          Real.log (1 + 64 * 1 *
            Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) *
            Real.sqrt ((2 * 1 : ℕ) : ℝ) / 1) ≤
        (1 : ℝ) ^ 2 *
          ((20000 : ℝ) * ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ))) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt4 : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have harg : 0 < 1 + 64 * 1 *
        Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) *
        Real.sqrt ((2 * 1 : ℕ) : ℝ) / 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos harg
    rw [hsqrt4] at hlog ⊢
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one, div_one, one_pow] at hlog ⊢
    have hlog2 : Real.log (1 + 64 * 2 * Real.sqrt 2) ≤ 256 := by linarith
    linarith
  have hexp_lt :
      2 * Real.exp (-(1 : ℝ) ^ 2 *
          ((20000 : ℝ) * ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ))) /
          (4 * (1 : ℝ) ^ 2)) < 1 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_pow, mul_one]
    have hexp : Real.exp (20000 : ℝ) > 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (20000 : ℝ) ≠ 0)]
    rw [show (-1 : ℝ) * (20000 * (2 * 2)) / 4 = -(20000 : ℝ) by norm_num, Real.exp_neg,
      ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hexp
  refine ⟨X, Xbar, μ, Γ, inferInstance, hX_rank, hX_ball, hXbar_ball, ?_, ?_, ?_, hsample, hexp_lt⟩
  · intro heq; have h00 := congrFun (congrFun heq 0) 0; norm_num [X, Xbar] at h00
  · exact iIndepFun_pi (μ := fun _ ↦ ν) fun _ ↦ aemeasurable_id
  · intro ℓ i j
    exact (measurePreserving_eval (fun _ ↦ ν) (ℓ, (⟨(i, j), Finset.mem_univ _⟩ : Ω))).hasLaw

end NonVacuity

end Papers.arxiv_2310_03224
