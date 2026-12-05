module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.EigenvectorRecurrence
public import Papers.arxiv_2308_06124.GaugeSpectrum

/-!
# Eigenvector Stability and Persistence of the Non-Hermitian Skin Effect (Section 4, Part II)

This module completes the proof of Theorem 4.1 from
Section 4 of Ammari, Barandun, Davies, Hiltunen, and Liu
(`arXiv:2308.06124v1`):

- `Papers.arxiv_2308_06124.majorantSeq_eq_closed_form`: closed-form solution
  `M_j = a_+ * r_{k, +}^j + a_- * r_{k, -}^j - ζ` of the
  three-term majorant recurrence in terms of the characteristic roots `r_{k, ±}`.
- `Papers.arxiv_2308_06124.abs_scaled_perturbedEigvecDelta_le`: fixed-eigenvalue majorant bound
  `|(√(η / β))^j * δ_j(λ_k)| ≤ ζ_{k, j} * ε`.
- `Papers.arxiv_2308_06124.eigenvector_exponential_decay_of_root_lt_one`: exponential spatial
  decay of `\widehat{\mathbf{x}}_k` when `|modeDecayRate N η β ε k| < 1`.
- `Papers.arxiv_2308_06124.eigenvector_stability_gauge`: wired Theorem 4.1, matching every
  nontrivial unperturbed mode via Theorem 3.5 to an actual nonzero eigenpair
  `(\widehat{λ}_{π(k)}, \widehat{\mathbf{x}}_k)` of `\widehat{T}_N^{(η, β)}` and proving
  `\label{equ:eigenvectorstability1}`, and `\label{equ:eigenvectorstability3}`.
- `Papers.arxiv_2308_06124.exists_const_exponential_decay_all_modes`: uniform small-disorder
  skin stability for `√(η / β) < √2 - 1` and `ε < c / N^2` across all `N - 1` nontrivial
  eigenpairs of `\widehat{T}_N^{(η, β)}`.
- `Papers.arxiv_2308_06124.modeDecayRate_lt_of_abs_lt` and
  `Papers.arxiv_2308_06124.exists_larger_disorder_exponential_decay`: strict monotonicity in
  `√(η / β)` and persistence of exponential decay at strictly larger disorder strengths `ε_2 > ε_1`
  when `√(η / β)` is made smaller (Theorem 4.1, final sentence).

## Source correspondence

- `\label{equ:rpmformula1}`, `\label{equ:proofvectorstablity2}`: `one_le_charRootPlus`,
  `charRootPlus_mul_charRootMinus`, `charRootPlus_sq`, `charRootMinus_sq`,
  `majorantSeq_eq_closed_form`.
- `\label{thm:eigenvectorstability1}`,
  `\label{equ:eigenvectorstability3}`: `abs_scaled_perturbedEigvecDelta_le`,
  `eigenvector_exponential_decay_of_root_lt_one`, `eigenvector_stability_gauge`,
  `exists_const_exponential_decay_all_modes`, `modeDecayRate_lt_of_abs_lt`,
  `exists_larger_disorder_exponential_decay`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_06124

/-! ### 1. Characteristic Roots and Closed-Form Solution of `M_j` -/

section CharacteristicRoots

/-- The positive characteristic root `r_{k, +}` satisfies `1 ≤ r_{k, +}` when `0 < η * β` and
`0 ≤ ε`. -/
theorem one_le_charRootPlus (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) (k : Fin N) :
    1 ≤ charRootPlus N η β ε k := by
  rw [charRootPlus_def]
  have hb := recurrenceHalfCoeff_nonneg N hηβ hε k
  have h1 : (1 : ℝ) ≤ Real.sqrt (recurrenceHalfCoeff N η β ε k ^ 2 + 1) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- The positive characteristic root `r_{k, +}` is strictly positive when `0 < η * β` and
`0 ≤ ε`. -/
theorem charRootPlus_pos (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) (k : Fin N) :
    0 < charRootPlus N η β ε k :=
  lt_of_lt_of_le zero_lt_one (one_le_charRootPlus N hηβ hε k)

/-- Vieta's product identity `r_{k, +} * r_{k, -} = -1`. -/
theorem charRootPlus_mul_charRootMinus (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    charRootPlus N η β ε k * charRootMinus N η β ε k = -1 := by
  rw [charRootPlus_def, charRootMinus_def]
  set b := recurrenceHalfCoeff N η β ε k
  have hsq : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  calc (b + Real.sqrt (b ^ 2 + 1)) * (b - Real.sqrt (b ^ 2 + 1))
      = b ^ 2 - Real.sqrt (b ^ 2 + 1) ^ 2 := by ring
    _ = b ^ 2 - (b ^ 2 + 1) := by rw [hsq]
    _ = -1 := by ring

/-- The negative characteristic root satisfies `|r_{k, -}| ≤ 1` when `0 < η * β` and `0 ≤ ε`. -/
theorem abs_charRootMinus_le_one (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 ≤ ε) (k : Fin N) :
    |charRootMinus N η β ε k| ≤ 1 := by
  have hrp := one_le_charRootPlus N hηβ hε k
  have hrp_pos : 0 < charRootPlus N η β ε k := lt_of_lt_of_le zero_lt_one hrp
  have hprod := congrArg abs (charRootPlus_mul_charRootMinus N η β ε k)
  rw [abs_mul, abs_of_pos hrp_pos, abs_neg, abs_one] at hprod
  have hrm_eq : |charRootMinus N η β ε k| = 1 / charRootPlus N η β ε k :=
    eq_div_of_mul_eq (ne_of_gt hrp_pos) (by linarith)
  rw [hrm_eq, div_le_one hrp_pos]
  exact hrp

/-- Characteristic quadratic identity `r_{k, +}^2 = 2 * B_k * r_{k, +} + 1`. -/
theorem charRootPlus_sq (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    charRootPlus N η β ε k ^ 2 =
      2 * recurrenceHalfCoeff N η β ε k * charRootPlus N η β ε k + 1 := by
  rw [charRootPlus_def]
  set b := recurrenceHalfCoeff N η β ε k
  have hsq : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  calc (b + Real.sqrt (b ^ 2 + 1)) ^ 2
      = b ^ 2 + 2 * b * Real.sqrt (b ^ 2 + 1) + Real.sqrt (b ^ 2 + 1) ^ 2 := by ring
    _ = b ^ 2 + 2 * b * Real.sqrt (b ^ 2 + 1) + (b ^ 2 + 1) := by rw [hsq]
    _ = 2 * b * (b + Real.sqrt (b ^ 2 + 1)) + 1 := by ring

/-- Characteristic quadratic identity `r_{k, -}^2 = 2 * B_k * r_{k, -} + 1`. -/
theorem charRootMinus_sq (N : ℕ) (η β ε : ℝ) (k : Fin N) :
    charRootMinus N η β ε k ^ 2 =
      2 * recurrenceHalfCoeff N η β ε k * charRootMinus N η β ε k + 1 := by
  rw [charRootMinus_def]
  set b := recurrenceHalfCoeff N η β ε k
  have hsq : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  calc (b - Real.sqrt (b ^ 2 + 1)) ^ 2
      = b ^ 2 - 2 * b * Real.sqrt (b ^ 2 + 1) + Real.sqrt (b ^ 2 + 1) ^ 2 := by ring
    _ = b ^ 2 - 2 * b * Real.sqrt (b ^ 2 + 1) + (b ^ 2 + 1) := by rw [hsq]
    _ = 2 * b * (b - Real.sqrt (b ^ 2 + 1)) + 1 := by ring

/-- Closed-form solution `M_j = a_+ * r_{k, +}^j + a_- * r_{k, -}^j - ζ` for `0 < η * β` and
`0 < ε`. -/
theorem majorantSeq_eq_closed_form (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε : 0 < ε)
    (k : Fin N) (j : ℕ) :
    majorantSeq N η β ε k j =
      recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
        recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
        recurrenceShiftZeta N η β ε k := by
  set b := recurrenceHalfCoeff N η β ε k
  set rp := charRootPlus N η β ε k
  set rm := charRootMinus N η β ε k
  set z := recurrenceShiftZeta N η β ε k
  set ap := recurrenceConstAPlus N η β ε k
  set am := recurrenceConstAMinus N η β ε k
  have hb_pos : 0 < b := by
    dsimp [b]; rw [recurrenceHalfCoeff_def]
    have hc2 := one_le_eigvecStabConstTwo hηβ (le_of_lt hε)
    have h1 : 0 ≤ |Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| := abs_nonneg _
    have h2 : 0 < eigvecStabConstTwo η β ε * ε / Real.sqrt (η * β) := by positivity
    linarith
  have hdiff_ne : rp - rm ≠ 0 := by
    have hdiff_eq : rp - rm = 2 * Real.sqrt (b ^ 2 + 1) := by
      dsimp [rp, rm]; rw [charRootPlus_def, charRootMinus_def]; ring
    rw [hdiff_eq]
    positivity
  have hzeta_eq : 2 * b * z = eigvecStabConstThree η β ε := by
    dsimp [z, b]; rw [recurrenceShiftZeta_def]
    exact mul_div_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * recurrenceHalfCoeff N η β ε k))
  have hshift : ∀ m : ℕ, majorantSeq N η β ε k m + z = ap * rp ^ m + am * rm ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | r
      · rw [majorantSeq_zero, pow_zero, pow_zero, mul_one, mul_one]
        dsimp [ap, am]
        rw [recurrenceConstAPlus_def, recurrenceConstAMinus_def]
        change 1 + z =
          ((recurrenceInitOne N η β ε k + z) - rm * (1 + z)) / (rp - rm) +
            (rp * (1 + z) - (recurrenceInitOne N η β ε k + z)) / (rp - rm)
        field_simp
        ring
      · rw [majorantSeq_one, pow_one, pow_one]
        dsimp [ap, am]
        rw [recurrenceConstAPlus_def, recurrenceConstAMinus_def]
        change recurrenceInitOne N η β ε k + z =
          ((recurrenceInitOne N η β ε k + z) - rm * (1 + z)) / (rp - rm) * rp +
            (rp * (1 + z) - (recurrenceInitOne N η β ε k + z)) / (rp - rm) * rm
        field_simp
        ring
      · rw [majorantSeq_succ_succ]
        have ih1 := ih (r + 1) (by omega)
        have ih0 := ih r (by omega)
        have hrp_sq : rp ^ 2 = 2 * b * rp + 1 := charRootPlus_sq N η β ε k
        have hrm_sq : rm ^ 2 = 2 * b * rm + 1 := charRootMinus_sq N η β ε k
        have hrp_pow1 : rp ^ (r + 1) = rp ^ r * rp := pow_succ rp r
        have hrp_pow2 : rp ^ (r + 2) = rp ^ r * rp ^ 2 := by rw [pow_succ, pow_succ]; ring
        have hrm_pow1 : rm ^ (r + 1) = rm ^ r * rm := pow_succ rm r
        have hrm_pow2 : rm ^ (r + 2) = rm ^ r * rm ^ 2 := by rw [pow_succ, pow_succ]; ring
        calc 2 * b * majorantSeq N η β ε k (r + 1) + majorantSeq N η β ε k r +
                eigvecStabConstThree η β ε + z
            = 2 * b * (majorantSeq N η β ε k (r + 1) + z) +
                (majorantSeq N η β ε k r + z) + (eigvecStabConstThree η β ε - 2 * b * z) := by
              ring
          _ = 2 * b * (ap * rp ^ (r + 1) + am * rm ^ (r + 1)) +
                (ap * rp ^ r + am * rm ^ r) := by
              rw [ih1, ih0, hzeta_eq, sub_self, add_zero]
          _ = ap * rp ^ r * (2 * b * rp + 1) + am * rm ^ r * (2 * b * rm + 1) := by
              rw [hrp_pow1, hrm_pow1]; ring
          _ = ap * rp ^ (r + 2) + am * rm ^ (r + 2) := by
              rw [← hrp_sq, ← hrm_sq, hrp_pow2, hrm_pow2]; ring
  linarith [hshift j]

end CharacteristicRoots

/-! ### 2. Perturbed Eigenvector Bounds and Theorem 4.1 -/

section EigenvectorStabilityTheorems

/-- Fixed-eigenvalue perturbation bound: for `0 < η * β`,
`ε < min |β| |η|`, `1 ≤ k ≤ N - 1`, and any `lamHat` satisfying the eigenvalue estimate,
`|(√(η / β))^j * δ_j(λ_k)| ≤ ζ_{k, j} * ε` for all `j = 0, ..., N - 1`. -/
theorem abs_scaled_perturbedEigvecDelta_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hηβ : 0 < η * β) {εη εα εβ : Fin N → ℝ}
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    {k : Fin N} (hk : k.1 ≠ 0) {lamHat : ℝ}
    (heig : |lamHat - signedUnperturbedEig N η α β k| ≤
      eigvecStabConstTwo η β (perturbationLevel εη εα εβ) * perturbationLevel εη εα εβ)
    (j : Fin N) :
    |Real.sqrt (η / β) ^ j.1 * perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1| ≤
      eigvecBoundFactor N η β (perturbationLevel εη εα εβ) k j.1 *
        perturbationLevel εη εα εβ := by
  set ε := perturbationLevel εη εα εβ
  have hε_nn : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
  have hδ := abs_perturbedEigvecDelta_le_majorantSeq hN hηβ hε_lt hk heig j.1 j.2
  dsimp only at hδ
  change |perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1| ≤
    (|β| * (|η| + ε) / ((|β| - ε) * |η|)) ^ j.1 * majorantSeq N η β ε k j.1 * ε at hδ
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) j.1)]
  rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
  · rw [← hε0, mul_zero] at hδ ⊢
    have h0 : perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1 = 0 :=
      abs_nonpos_iff.mp hδ
    rw [h0, abs_zero, mul_zero]
  · rw [majorantSeq_eq_closed_form N hηβ hε_pos k j.1] at hδ
    rw [eigvecBoundFactor_def, mul_pow]
    have hs_nn : 0 ≤ Real.sqrt (η / β) ^ j.1 := pow_nonneg (Real.sqrt_nonneg _) j.1
    calc Real.sqrt (η / β) ^ j.1 *
            |perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1|
        ≤ Real.sqrt (η / β) ^ j.1 *
            ((|β| * (|η| + ε) / ((|β| - ε) * |η|)) ^ j.1 *
              (recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j.1 +
                recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j.1 -
                recurrenceShiftZeta N η β ε k) * ε) :=
          mul_le_mul_of_nonneg_left hδ hs_nn
      _ = _ := by ring

/-- `modeDecayRate` is strictly positive whenever `0 < η * β` and `0 ≤ ε < min |β| |η|`. -/
theorem modeDecayRate_pos (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε_nn : 0 ≤ ε)
    (hε_lt : ε < min |β| |η|) (k : Fin N) :
    0 < modeDecayRate N η β ε k := by
  rw [modeDecayRate_def]
  have hs_pos : 0 < Real.sqrt (η / β) := by
    refine Real.sqrt_pos.mpr ?_
    rcases mul_pos_iff.mp hηβ with ⟨hηp, hβp⟩ | ⟨hηn, hβn⟩
    · exact div_pos hηp hβp
    · exact div_pos_of_neg_of_neg hηn hβn
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_pos : 0 < |β| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_sub : 0 < |β| - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hrp := charRootPlus_pos N hηβ hε_nn k
  positivity

/-- `√(η / β) ≤ modeDecayRate N η β ε k` whenever `0 < η * β` and `0 ≤ ε < min |β| |η|`. -/
theorem sqrt_div_le_modeDecayRate (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε_nn : 0 ≤ ε)
    (hε_lt : ε < min |β| |η|) (k : Fin N) :
    Real.sqrt (η / β) ≤ modeDecayRate N η β ε k := by
  rw [modeDecayRate_def]
  have hs_nn : 0 ≤ Real.sqrt (η / β) := Real.sqrt_nonneg _
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_pos : 0 < |β| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_sub : 0 < |β| - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hρ_ge : 1 ≤ |β| * (|η| + ε) / ((|β| - ε) * |η|) := by
    rw [le_div_iff₀ (mul_pos hβ_sub hη_pos), one_mul]
    nlinarith
  have hrp_ge := one_le_charRootPlus N hηβ hε_nn k
  calc Real.sqrt (η / β)
      = Real.sqrt (η / β) * 1 * 1 := by ring
    _ ≤ Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|)) * charRootPlus N η β ε k := by
        gcongr

/-- Upper bound `ζ_{k, j} ≤ (|a_+| + |a_-| + |ζ|) * modeDecayRate^j`. -/
theorem eigvecBoundFactor_le_const_mul_pow (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β) (hε_nn : 0 ≤ ε)
    (hε_lt : ε < min |β| |η|) (k : Fin N) (j : ℕ) :
    eigvecBoundFactor N η β ε k j ≤
      (|recurrenceConstAPlus N η β ε k| + |recurrenceConstAMinus N η β ε k| +
        |recurrenceShiftZeta N η β ε k|) * modeDecayRate N η β ε k ^ j := by
  rw [eigvecBoundFactor_def, modeDecayRate_def]
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_pos : 0 < |β| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_sub : 0 < |β| - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hpre_nn : 0 ≤ (Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|))) ^ j :=
    pow_nonneg (by positivity) j
  have hrp_ge := one_le_charRootPlus N hηβ hε_nn k
  have hrp_nn : 0 ≤ charRootPlus N η β ε k := le_trans zero_le_one hrp_ge
  have hrm_le : |charRootMinus N η β ε k| ≤ charRootPlus N η β ε k :=
    le_trans (abs_charRootMinus_le_one N hηβ hε_nn k) hrp_ge
  have hrp_pow_ge : 1 ≤ charRootPlus N η β ε k ^ j := one_le_pow₀ hrp_ge
  have hinner :
      recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
        recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
        recurrenceShiftZeta N η β ε k ≤
      (|recurrenceConstAPlus N η β ε k| + |recurrenceConstAMinus N η β ε k| +
        |recurrenceShiftZeta N η β ε k|) * charRootPlus N η β ε k ^ j := by
    calc recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
            recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
            recurrenceShiftZeta N η β ε k
        ≤ |recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
            recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
            recurrenceShiftZeta N η β ε k| := le_abs_self _
      _ ≤ |recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
            recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j| +
            |recurrenceShiftZeta N η β ε k| := abs_sub _ _
      _ ≤ |recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j| +
            |recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j| +
            |recurrenceShiftZeta N η β ε k| := by gcongr; exact abs_add_le _ _
      _ = |recurrenceConstAPlus N η β ε k| * charRootPlus N η β ε k ^ j +
            |recurrenceConstAMinus N η β ε k| * |charRootMinus N η β ε k| ^ j +
            |recurrenceShiftZeta N η β ε k| * 1 := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hrp_nn, mul_one]
      _ ≤ |recurrenceConstAPlus N η β ε k| * charRootPlus N η β ε k ^ j +
            |recurrenceConstAMinus N η β ε k| * charRootPlus N η β ε k ^ j +
            |recurrenceShiftZeta N η β ε k| * charRootPlus N η β ε k ^ j := by
          gcongr
      _ = _ := by ring
  calc (Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|))) ^ j *
          (recurrenceConstAPlus N η β ε k * charRootPlus N η β ε k ^ j +
            recurrenceConstAMinus N η β ε k * charRootMinus N η β ε k ^ j -
            recurrenceShiftZeta N η β ε k)
      ≤ (Real.sqrt (η / β) * (|β| * (|η| + ε) / ((|β| - ε) * |η|))) ^ j *
          ((|recurrenceConstAPlus N η β ε k| + |recurrenceConstAMinus N η β ε k| +
            |recurrenceShiftZeta N η β ε k|) * charRootPlus N η β ε k ^ j) :=
        mul_le_mul_of_nonneg_left hinner hpre_nn
    _ = _ := by nth_rw 2 [mul_pow]; ring

/-- Exponential decay of the perturbed eigenvector `\widehat{\mathbf{x}}_k` for a given
eigenvalue `lamHat` satisfying the stability estimate when `|modeDecayRate N η β ε k| < 1`. -/
theorem eigenvector_exponential_decay_of_root_lt_one {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hηβ : 0 < η * β) {εη εα εβ : Fin N → ℝ}
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|)
    {k : Fin N} (hk : k.1 ≠ 0) {lamHat : ℝ}
    (heig : |lamHat - signedUnperturbedEig N η α β k| ≤
      eigvecStabConstTwo η β (perturbationLevel εη εα εβ) * perturbationLevel εη εα εβ)
    (hdecay : |modeDecayRate N η β (perturbationLevel εη εα εβ) k| < 1) :
    let ε := perturbationLevel εη εα εβ
    let q := modeDecayRate N η β ε k
    let C := |η| * (1 + Real.sqrt (η / β)) +
      (|recurrenceConstAPlus N η β ε k| + |recurrenceConstAMinus N η β ε k| +
        |recurrenceShiftZeta N η β ε k|) * ε
    (0 < q ∧ q < 1) ∧ 0 ≤ C ∧
      ∀ j : Fin N,
        |perturbedEigvec N η α β εη εα εβ k lamHat j| ≤ C * q ^ j.1 := by
  dsimp only
  set ε := perturbationLevel εη εα εβ
  set q := modeDecayRate N η β ε k
  set camp := |recurrenceConstAPlus N η β ε k| + |recurrenceConstAMinus N η β ε k| +
    |recurrenceShiftZeta N η β ε k|
  have hε_nn : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
  have hq_pos : 0 < q := modeDecayRate_pos N hηβ hε_nn hε_lt k
  have hq_lt_one : q < 1 := by
    rwa [abs_of_pos hq_pos] at hdecay
  have hcamp_nn : 0 ≤ camp := by dsimp [camp]; positivity
  have hC_nn : 0 ≤ |η| * (1 + Real.sqrt (η / β)) + camp * ε := by positivity
  refine ⟨⟨hq_pos, hq_lt_one⟩, hC_nn, fun j ↦ ?_⟩
  have hunp_bound : |Real.sqrt (η / β) ^ j.1 * eigPolyFactor N η β k j.1| ≤
      |η| * (1 + Real.sqrt (η / β)) * q ^ j.1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) j.1)]
    have hp := abs_eigPolyFactor_le N η β k j.1
    have hsq_le : Real.sqrt (η / β) ^ j.1 ≤ q ^ j.1 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_div_le_modeDecayRate N hηβ hε_nn hε_lt k) j.1
    calc Real.sqrt (η / β) ^ j.1 * |eigPolyFactor N η β k j.1|
        ≤ Real.sqrt (η / β) ^ j.1 * (|η| * (1 + Real.sqrt (η / β))) :=
          mul_le_mul_of_nonneg_left hp (pow_nonneg (Real.sqrt_nonneg _) j.1)
      _ ≤ q ^ j.1 * (|η| * (1 + Real.sqrt (η / β))) :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ = |η| * (1 + Real.sqrt (η / β)) * q ^ j.1 := by ring
  have hpert_bound : |Real.sqrt (η / β) ^ j.1 *
        perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1| ≤
      camp * ε * q ^ j.1 := by
    calc |Real.sqrt (η / β) ^ j.1 * perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1|
        ≤ eigvecBoundFactor N η β ε k j.1 * ε :=
          abs_scaled_perturbedEigvecDelta_le hN hηβ hε_lt hk heig j
      _ ≤ (camp * q ^ j.1) * ε :=
          mul_le_mul_of_nonneg_right (eigvecBoundFactor_le_const_mul_pow N hηβ hε_nn hε_lt k j.1)
            hε_nn
      _ = camp * ε * q ^ j.1 := by ring
  have hsplit : perturbedEigvec N η α β εη εα εβ k lamHat j =
      Real.sqrt (η / β) ^ j.1 * eigPolyFactor N η β k j.1 +
        Real.sqrt (η / β) ^ j.1 * perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1 := by
    rw [perturbedEigvec_apply]; ring
  rw [hsplit]
  calc |Real.sqrt (η / β) ^ j.1 * eigPolyFactor N η β k j.1 +
          Real.sqrt (η / β) ^ j.1 * perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1|
      ≤ |Real.sqrt (η / β) ^ j.1 * eigPolyFactor N η β k j.1| +
          |Real.sqrt (η / β) ^ j.1 * perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1| :=
        abs_add_le _ _
    _ ≤ |η| * (1 + Real.sqrt (η / β)) * q ^ j.1 + camp * ε * q ^ j.1 :=
        add_le_add hunp_bound hpert_bound
    _ = (|η| * (1 + Real.sqrt (η / β)) + camp * ε) * q ^ j.1 := by ring

private lemma det_sub_algebraMap_eq_zero_of_isRoot {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {μ : ℝ} (hroot : M.charpoly.IsRoot μ) :
    (M - algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) μ).det = 0 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
  have hneg : M - algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) μ =
      -(Matrix.scalar (Fin N) μ - M) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  rw [hneg, Matrix.det_neg, hroot, mul_zero]

/-- Perturbed eigenvector stability and skin-effect decay:
for `2 ≤ N`, `η + α + β = 0`, `0 < η * β`, and `ε < min |β| |η|`, the eigenvalue-matching
permutation `π` matches each nontrivial unperturbed mode `k` (`k.1 ≠ 0`) to a genuine eigenpair
`(\widehat{λ}_{π(k)}, \widehat{\mathbf{x}}_k)` of `\widehat{T}_N^{(η, β)}`
(`\widehat{\mathbf{x}}_k ≠ 0`,
`\widehat{T}_N^{(η, β)} \widehat{\mathbf{x}}_k = \widehat{λ}_{π(k)} \widehat{\mathbf{x}}_k`)
satisfying the eigenvalue stability bound with `C_2'(η, β, ε)`, the unperturbed and perturbed
component bounds `\label{equ:eigenvectorstability1}` and `\label{equ:eigenvectorstability2}`, and
exponential decay whenever `|modeDecayRate N η β ε k| < 1`. -/
theorem eigenvector_stability_gauge {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β)
    (εη εα εβ : Fin N → ℝ)
    (hε_lt : perturbationLevel εη εα εβ < min |β| |η|) :
    let ε := perturbationLevel εη εα εβ
    let T := perturbedCornerToeplitz N η α β η β εη εα εβ
    let hT := isHermitian_perturbedSymTridiagCorner N η α β η β εη εα εβ
    ∃ π : Equiv.Perm (Fin N), ∀ k : Fin N, k.1 ≠ 0 →
      let lamHat := hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k))
      let xHat := perturbedEigvec N η α β εη εα εβ k lamHat
      xHat ≠ 0 ∧
      T *ᵥ xHat = lamHat • xHat ∧
      |lamHat - signedUnperturbedEig N η α β k| ≤ eigvecStabConstTwo η β ε * ε ∧
      (∀ j : Fin N,
        |(-Real.sqrt (η / β)) ^ j.1 * eigPolyFactor N η β k j.1| ≤
          Real.sqrt (η / β) ^ j.1 * (|η| * (1 + Real.sqrt (η / β)))) ∧
      (∀ j : Fin N,
        |Real.sqrt (η / β) ^ j.1 * perturbedEigvecDelta N η α β εη εα εβ k lamHat j.1| ≤
          eigvecBoundFactor N η β ε k j.1 * ε) ∧
      (|modeDecayRate N η β ε k| < 1 →
        let q := modeDecayRate N η β ε k
        (0 < q ∧ q < 1) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin N, |xHat j| ≤ C * q ^ j.1) := by
  dsimp only
  obtain ⟨-, π, hπ⟩ := eigenvalue_stability_gauge_signed hN hsum hηβ εη εα εβ hε_lt
  have hη_ne : η ≠ 0 := left_ne_zero_of_mul (ne_of_gt hηβ)
  have hpos := perturbed_offdiag_prod_pos hηβ hε_lt
  have hscal : ∀ (lam : ℝ) (v : Fin N → ℝ),
      algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) lam *ᵥ v = lam • v :=
    fun lam v ↦ by ext i; simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  refine ⟨π, fun k hk ↦ ?_⟩
  set lamHat := (isHermitian_perturbedSymTridiagCorner N η α β η β εη εα εβ).eigenvalues₀
    (Fin.cast (@Fintype.card_fin N).symm (π k))
  have heig : |lamHat - signedUnperturbedEig N η α β k| ≤
      eigvecStabConstTwo η β (perturbationLevel εη εα εβ) * perturbationLevel εη εα εβ := by
    rw [eigvecStabConstTwo_def]
    exact hπ k
  have hroot : (perturbedCornerToeplitz N η α β η β εη εα εβ).charpoly.IsRoot lamHat :=
    (isRoot_charpoly_perturbedCornerToeplitz_iff N η α β η β εη εα εβ hpos lamHat).mpr
      ⟨π k, rfl⟩
  have hdet := det_sub_algebraMap_eq_zero_of_isRoot _ hroot
  have hker := perturbedCornerToeplitz_mulVec_perturbedEigvec hN hηβ hε_lt k hdet
  rw [Matrix.sub_mulVec, hscal] at hker
  refine ⟨perturbedEigvec_ne_zero hη_ne εη εα εβ hk lamHat, sub_eq_zero.mp hker, heig,
    fun j ↦ abs_scaled_eigPolyFactor_le N η β k j.1,
    fun j ↦ abs_scaled_perturbedEigvecDelta_le hN hηβ hε_lt hk heig j,
    fun hdecay ↦ ?_⟩
  obtain ⟨hq, hC, hvec⟩ :=
    eigenvector_exponential_decay_of_root_lt_one hN hηβ hε_lt hk heig hdecay
  exact ⟨hq, _, hC, hvec⟩

/-- Uniform small-disorder stability: when `0 < η * β` and
`√(η / β) < √2 - 1`, there exists a constant `c > 0` (depending only on `η, β`) such that for all
`N ≥ 2`, `α` with `η + α + β = 0`, and perturbations with `ε < c / N^2`, there is a permutation
`π` matching every mode `k = 1, ..., N - 1` to an actual eigenpair
`(\widehat{λ}_{π(k)}, \widehat{\mathbf{x}}_k)` of `\widehat{T}_N^{(η, β)}` exhibiting exponential
skin-effect decay. -/
theorem exists_const_exponential_decay_all_modes {η β : ℝ} (hηβ : 0 < η * β)
    (hs_lt : Real.sqrt (η / β) < Real.sqrt 2 - 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) [NeZero N], 2 ≤ N →
        ∀ (α : ℝ), η + α + β = 0 →
        ∀ (εη εα εβ : Fin N → ℝ),
          perturbationLevel εη εα εβ < c / (N : ℝ) ^ 2 →
          let ε := perturbationLevel εη εα εβ
          let T := perturbedCornerToeplitz N η α β η β εη εα εβ
          let hT := isHermitian_perturbedSymTridiagCorner N η α β η β εη εα εβ
          ∃ π : Equiv.Perm (Fin N), ∀ (k : Fin N), k.1 ≠ 0 →
            let lamHat := hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k))
            let xHat := perturbedEigvec N η α β εη εα εβ k lamHat
            let q := modeDecayRate N η β ε k
            xHat ≠ 0 ∧
            T *ᵥ xHat = lamHat • xHat ∧
            |lamHat - signedUnperturbedEig N η α β k| ≤ eigvecStabConstTwo η β ε * ε ∧
            (0 < q ∧ q < 1) ∧
            ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin N, |xHat j| ≤ C * q ^ j.1 := by
  set s := Real.sqrt (η / β)
  have hs_pos : 0 < s := by
    dsimp [s]
    refine Real.sqrt_pos.mpr ?_
    rcases mul_pos_iff.mp hηβ with ⟨hηp, hβp⟩ | ⟨hηn, hβn⟩
    · exact div_pos hηp hβp
    · exact div_pos_of_neg_of_neg hηn hβn
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs_prod : s * (1 + Real.sqrt 2) < 1 := by
    have h1 : s * (1 + Real.sqrt 2) < (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) :=
      mul_lt_mul_of_pos_right hs_lt (by positivity)
    have h2 : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by
      calc (Real.sqrt 2 - 1) * (1 + Real.sqrt 2)
          = Real.sqrt 2 ^ 2 - 1 := by ring
        _ = 1 := by linarith
    linarith
  set u : ℝ := (1 - s * (1 + Real.sqrt 2)) / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  set δ₂ : ℝ := min 1 (u / (6 * s))
  have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (div_pos hu_pos (by positivity))
  have hδ₂_le_one : δ₂ ≤ 1 := min_le_left _ _
  have hδ₂_le_u : δ₂ ≤ u / (6 * s) := min_le_right _ _
  set δ₁ : ℝ := 1 + u / 2
  have hδ₁_gt_one : 1 < δ₁ := by dsimp [δ₁]; linarith
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_pos : 0 < |β| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ))
  have hc2_one_pos : 0 < eigvecStabConstTwo η β 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_eigvecStabConstTwo hηβ zero_le_one)
  let c : ℝ := min (min (|β| / 2) (|η| / 2))
    (min 1 (min (|β| * |η| * (δ₁ - 1) / (|β| + |η| * δ₁))
      (Real.sqrt (η * β) * δ₂ / eigvecStabConstTwo η β 1)))
  have hc_pos : 0 < c := by
    dsimp [c]
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min zero_lt_one (lt_min ?_ ?_))
    · have : 0 < δ₁ - 1 := by linarith
      positivity
    · positivity
  refine ⟨c, hc_pos, fun N _ hN α hsum εη εα εβ hε_N ↦ ?_⟩
  dsimp only
  set ε := perturbationLevel εη εα εβ
  have hε_nn : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
  have hN_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hε_lt_c : ε < c := by
    calc ε < c / (N : ℝ) ^ 2 := hε_N
      _ ≤ c / 1 := div_le_div_of_nonneg_left (le_of_lt hc_pos) zero_lt_one hN_sq
      _ = c := div_one c
  have hc_le_half_β : c ≤ |β| / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le_half_η : c ≤ |η| / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_le_one : c ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_ρ : c ≤ |β| * |η| * (δ₁ - 1) / (|β| + |η| * δ₁) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc_le_b : c ≤ Real.sqrt (η * β) * δ₂ / eigvecStabConstTwo η β 1 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_lt_min : ε < min |β| |η| := by
    refine lt_min ?_ ?_ <;> linarith
  have hβ_sub : 0 < |β| - ε := by linarith
  have hρ_le : |β| * (|η| + ε) / ((|β| - ε) * |η|) ≤ δ₁ := by
    rw [div_le_iff₀ (mul_pos hβ_sub hη_pos)]
    have h1 : (|β| + |η| * δ₁) * ε ≤ |β| * |η| * (δ₁ - 1) := by
      have h2 := le_trans (le_of_lt hε_lt_c) hc_le_ρ
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    linarith
  have hc2_le : eigvecStabConstTwo η β ε ≤ eigvecStabConstTwo η β 1 := by
    rw [eigvecStabConstTwo_def, eigStabConstSharp_def, eigvecStabConstTwo_def,
      eigStabConstSharp_def]
    have : ε ≤ 1 := le_trans (le_of_lt hε_lt_c) hc_le_one
    gcongr
  obtain ⟨π, hπ⟩ := eigenvector_stability_gauge hN hsum hηβ εη εα εβ hε_lt_min
  refine ⟨π, fun k hk ↦ ?_⟩
  obtain ⟨hx_ne, hmv, heig, -, -, hdec⟩ := hπ k hk
  have hb_le : recurrenceHalfCoeff N η β ε k ≤ 1 + δ₂ := by
    rw [recurrenceHalfCoeff_def]
    have hcos : |Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    have h2 : eigvecStabConstTwo η β ε * ε / Real.sqrt (η * β) ≤ δ₂ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hηβ)]
      have h3 := le_trans (le_of_lt hε_lt_c) hc_le_b
      rw [le_div_iff₀ hc2_one_pos] at h3
      calc eigvecStabConstTwo η β ε * ε
          ≤ eigvecStabConstTwo η β 1 * ε := mul_le_mul_of_nonneg_right hc2_le hε_nn
        _ ≤ δ₂ * Real.sqrt (η * β) := by
            linarith [mul_comm (eigvecStabConstTwo η β 1) ε, mul_comm δ₂ (Real.sqrt (η * β))]
    linarith
  have hb_nn := recurrenceHalfCoeff_nonneg N hηβ hε_nn k
  have hsqrt_b : Real.sqrt (recurrenceHalfCoeff N η β ε k ^ 2 + 1) ≤ Real.sqrt 2 + 2 * δ₂ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hb_sq : recurrenceHalfCoeff N η β ε k ^ 2 ≤ (1 + δ₂) ^ 2 :=
      pow_le_pow_left₀ hb_nn hb_le 2
    nlinarith [sq_nonneg δ₂]
  have hrp_le : charRootPlus N η β ε k ≤ 1 + Real.sqrt 2 + 3 * δ₂ := by
    rw [charRootPlus_def]
    linarith
  have hrp_nn : 0 ≤ charRootPlus N η β ε k := le_of_lt (charRootPlus_pos N hηβ hε_nn k)
  have hq_pos := modeDecayRate_pos N hηβ hε_nn hε_lt_min k
  have hq_lt_one : modeDecayRate N η β ε k < 1 := by
    rw [modeDecayRate_def]
    have h1 : s * (|β| * (|η| + ε) / ((|β| - ε) * |η|)) * charRootPlus N η β ε k ≤
        s * δ₁ * (1 + Real.sqrt 2 + 3 * δ₂) := by
      gcongr
    have h2 : s * δ₁ * (1 + Real.sqrt 2 + 3 * δ₂) =
        δ₁ * (s * (1 + Real.sqrt 2) + 3 * s * δ₂) := by ring
    have h3 : 3 * s * δ₂ ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_left hδ₂_le_u (by positivity : 0 ≤ 3 * s)
      have hne : 6 * s ≠ 0 := by positivity
      calc 3 * s * δ₂
          ≤ 3 * s * (u / (6 * s)) := this
        _ = u / 2 := by field_simp; ring
    have h4 : s * (1 + Real.sqrt 2) + 3 * s * δ₂ ≤ 1 - 3 * u / 2 := by
      dsimp [u] at h3 ⊢; linarith
    have h5 : δ₁ * (s * (1 + Real.sqrt 2) + 3 * s * δ₂) ≤ δ₁ * (1 - 3 * u / 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : δ₁ * (1 - 3 * u / 2) = 1 - u - 3 * u ^ 2 / 4 := by
      dsimp [δ₁]; ring
    nlinarith [sq_nonneg u]
  have hdecay : |modeDecayRate N η β ε k| < 1 := by rwa [abs_of_pos hq_pos]
  exact ⟨hx_ne, hmv, heig, hdec hdecay⟩

end EigenvectorStabilityTheorems

/-! ### 3. Monotonicity in `√(η / β)` and Larger Disorder Persistence (Theorem 4.1) -/

section DisorderMonotonicity

private lemma abs_lt_of_sqrt_div_lt {η β₁ β₂ : ℝ} (hη : η ≠ 0) (hηβ₁ : 0 < η * β₁)
    (hηβ₂ : 0 < η * β₂) (hs_lt : Real.sqrt (η / β₂) < Real.sqrt (η / β₁)) :
    |β₁| < |β₂| := by
  have hη_pos : 0 < |η| := abs_pos.mpr hη
  have hβ₁_pos : 0 < |β₁| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ₁))
  have hβ₂_pos : 0 < |β₂| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ₂))
  have hsq : Real.sqrt (η / β₂) ^ 2 < Real.sqrt (η / β₁) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (η / β₂) := Real.sqrt_nonneg _
    nlinarith
  have hd₁ : η / β₁ = |η| / |β₁| := by
    rcases mul_pos_iff.mp hηβ₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2]
    · rw [abs_of_neg h1, abs_of_neg h2, neg_div_neg_eq]
  have hd₂ : η / β₂ = |η| / |β₂| := by
    rcases mul_pos_iff.mp hηβ₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2]
    · rw [abs_of_neg h1, abs_of_neg h2, neg_div_neg_eq]
  rw [Real.sq_sqrt (by rw [hd₂]; positivity), Real.sq_sqrt (by rw [hd₁]; positivity),
    hd₂, hd₁, div_lt_div_iff₀ hβ₂_pos hβ₁_pos] at hsq
  nlinarith

/-- For fixed `η ≠ 0`, making `√(η / β)` strictly smaller (`0 < η * β_1`, `0 < η * β_2`,
`√(η / β_2) < √(η / β_1)`) strictly decreases the decay factor `modeDecayRate` for every
`0 ≤ ε < min |β_1| |η|`. -/
theorem modeDecayRate_lt_of_abs_lt (N : ℕ) {η β₁ β₂ ε : ℝ} (hη : η ≠ 0)
    (hηβ₁ : 0 < η * β₁) (hηβ₂ : 0 < η * β₂)
    (hs_lt : Real.sqrt (η / β₂) < Real.sqrt (η / β₁)) (hε_nn : 0 ≤ ε)
    (hε_lt : ε < min |β₁| |η|) (k : Fin N) :
    ε < min |β₂| |η| ∧ modeDecayRate N η β₂ ε k < modeDecayRate N η β₁ ε k := by
  have hβ_lt : |β₁| < |β₂| := abs_lt_of_sqrt_div_lt hη hηβ₁ hηβ₂ hs_lt
  have hε_lt₂ : ε < min |β₂| |η| :=
    lt_min (lt_trans (lt_of_lt_of_le hε_lt (min_le_left _ _)) hβ_lt)
      (lt_of_lt_of_le hε_lt (min_le_right _ _))
  refine ⟨hε_lt₂, ?_⟩
  have hη_pos : 0 < |η| := abs_pos.mpr hη
  have hβ₁_pos : 0 < |β₁| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ₁))
  have hβ₂_pos : 0 < |β₂| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ₂))
  have hβ₁_sub : 0 < |β₁| - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hβ₂_sub : 0 < |β₂| - ε := by linarith
  have hρ_le :
      |β₂| * (|η| + ε) / ((|β₂| - ε) * |η|) ≤ |β₁| * (|η| + ε) / ((|β₁| - ε) * |η|) := by
    rw [div_le_div_iff₀ (mul_pos hβ₂_sub hη_pos) (mul_pos hβ₁_sub hη_pos)]
    have hdiff :
        |β₁| * (|η| + ε) * ((|β₂| - ε) * |η|) - |β₂| * (|η| + ε) * ((|β₁| - ε) * |η|) =
          (|η| + ε) * |η| * ε * (|β₂| - |β₁|) := by ring
    have hpos : 0 ≤ (|η| + ε) * |η| * ε * (|β₂| - |β₁|) := by
      have : 0 < |β₂| - |β₁| := sub_pos.mpr hβ_lt
      positivity
    linarith
  have hprod_lt : η * β₁ < η * β₂ := by
    have hp1 : η * β₁ = |η| * |β₁| := by
      rw [← abs_mul, abs_of_pos hηβ₁]
    have hp2 : η * β₂ = |η| * |β₂| := by
      rw [← abs_mul, abs_of_pos hηβ₂]
    rw [hp1, hp2]
    exact mul_lt_mul_of_pos_left hβ_lt hη_pos
  have hdiv_le :
      eigvecStabConstTwo η β₂ ε / Real.sqrt (η * β₂) ≤
        eigvecStabConstTwo η β₁ ε / Real.sqrt (η * β₁) := by
    have hrew : ∀ β : ℝ, 0 < η * β →
        eigvecStabConstTwo η β ε / Real.sqrt (η * β) =
          2 / |η| + 2 * (|η| + ε) / (|β| * |η|) + 1 / Real.sqrt (η * β) := fun β h ↦ by
      rw [eigvecStabConstTwo_def, eigStabConstSharp_def]
      have hsq : Real.sqrt (β * η) * Real.sqrt (η * β) = |β| * |η| := by
        rw [mul_comm β η, Real.mul_self_sqrt (le_of_lt h), ← abs_of_pos h, abs_mul,
          mul_comm |η| |β|]
      have hsne : Real.sqrt (η * β) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
      have hbs : Real.sqrt (β * η) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith [mul_comm β η]))
      have hβne : |β| ≠ 0 := ne_of_gt (abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt h)))
      have hηne : |η| ≠ 0 := ne_of_gt hη_pos
      calc (2 * (|β| + |η| + ε) / Real.sqrt (β * η) + 1) / Real.sqrt (η * β)
          = 2 * (|β| + |η| + ε) / (Real.sqrt (β * η) * Real.sqrt (η * β)) +
              1 / Real.sqrt (η * β) := by field_simp
        _ = 2 * (|β| + |η| + ε) / (|β| * |η|) + 1 / Real.sqrt (η * β) := by rw [hsq]
        _ = 2 / |η| + 2 * (|η| + ε) / (|β| * |η|) + 1 / Real.sqrt (η * β) := by
            field_simp [hβne, hηne]; ring
    rw [hrew β₂ hηβ₂, hrew β₁ hηβ₁]
    have hsqrt_lt : Real.sqrt (η * β₁) < Real.sqrt (η * β₂) :=
      Real.sqrt_lt_sqrt (le_of_lt hηβ₁) hprod_lt
    have hs1_pos : 0 < Real.sqrt (η * β₁) := Real.sqrt_pos.mpr hηβ₁
    gcongr
  have hb_le : recurrenceHalfCoeff N η β₂ ε k ≤ recurrenceHalfCoeff N η β₁ ε k := by
    rw [recurrenceHalfCoeff_def, recurrenceHalfCoeff_def]
    simp_rw [mul_div_right_comm]
    gcongr
  have hrp_le : charRootPlus N η β₂ ε k ≤ charRootPlus N η β₁ ε k := by
    rw [charRootPlus_def, charRootPlus_def]
    have hb₂_nn := recurrenceHalfCoeff_nonneg N hηβ₂ hε_nn k
    gcongr
  rw [modeDecayRate_def, modeDecayRate_def]
  have hs₂_pos : 0 < Real.sqrt (η / β₂) := by
    refine Real.sqrt_pos.mpr ?_
    rcases mul_pos_iff.mp hηβ₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2
  have hρ₂_pos : 0 < |β₂| * (|η| + ε) / ((|β₂| - ε) * |η|) := by positivity
  have hrp₂_pos : 0 < charRootPlus N η β₂ ε k := charRootPlus_pos N hηβ₂ hε_nn k
  calc Real.sqrt (η / β₂) * (|β₂| * (|η| + ε) / ((|β₂| - ε) * |η|)) * charRootPlus N η β₂ ε k
      < Real.sqrt (η / β₁) * (|β₂| * (|η| + ε) / ((|β₂| - ε) * |η|)) *
          charRootPlus N η β₂ ε k :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs_lt hρ₂_pos) hrp₂_pos
    _ ≤ Real.sqrt (η / β₁) * (|β₁| * (|η| + ε) / ((|β₁| - ε) * |η|)) *
          charRootPlus N η β₁ ε k := by
        have hs₁_nn : 0 ≤ Real.sqrt (η / β₁) := Real.sqrt_nonneg _
        gcongr

private lemma modeDecayRate_monotoneOn (N : ℕ) {η β : ℝ} (hηβ : 0 < η * β) (k : Fin N) :
    MonotoneOn (fun t : ℝ ↦ modeDecayRate N η β t k) (Set.Ico 0 (min |β| |η|)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_pos : 0 < |β| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ₁ : 0 < |β| - t₁ := by linarith [lt_of_lt_of_le ht₁.2 (min_le_left _ _)]
  have hβ₂ : 0 < |β| - t₂ := by linarith [lt_of_lt_of_le ht₂.2 (min_le_left _ _)]
  have hρ :
      |β| * (|η| + t₁) / ((|β| - t₁) * |η|) ≤ |β| * (|η| + t₂) / ((|β| - t₂) * |η|) := by
    rw [div_le_div_iff₀ (mul_pos hβ₁ hη_pos) (mul_pos hβ₂ hη_pos)]
    have hdiff :
        |β| * (|η| + t₂) * ((|β| - t₁) * |η|) - |β| * (|η| + t₁) * ((|β| - t₂) * |η|) =
          |β| * |η| * (|β| + |η|) * (t₂ - t₁) := by ring
    have hpos : 0 ≤ |β| * |η| * (|β| + |η|) * (t₂ - t₁) := by
      have : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
      positivity
    linarith
  have hc2 : eigvecStabConstTwo η β t₁ ≤ eigvecStabConstTwo η β t₂ := by
    rw [eigvecStabConstTwo_def, eigStabConstSharp_def, eigvecStabConstTwo_def,
      eigStabConstSharp_def]
    gcongr
  have hc2_nn₂ : 0 ≤ eigvecStabConstTwo η β t₂ :=
    le_trans zero_le_one (one_le_eigvecStabConstTwo hηβ ht₂.1)
  have hb : recurrenceHalfCoeff N η β t₁ k ≤ recurrenceHalfCoeff N η β t₂ k := by
    rw [recurrenceHalfCoeff_def, recurrenceHalfCoeff_def]
    have ht1 : 0 ≤ t₁ := ht₁.1
    gcongr
  have hb_nn : 0 ≤ recurrenceHalfCoeff N η β t₁ k :=
    recurrenceHalfCoeff_nonneg N hηβ ht₁.1 k
  have hrp : charRootPlus N η β t₁ k ≤ charRootPlus N η β t₂ k := by
    rw [charRootPlus_def, charRootPlus_def]
    gcongr
  dsimp only
  rw [modeDecayRate_def, modeDecayRate_def]
  have hs_nn : 0 ≤ Real.sqrt (η / β) := Real.sqrt_nonneg _
  have hρ₂_nn : 0 ≤ |β| * (|η| + t₂) / ((|β| - t₂) * |η|) := by
    have : 0 ≤ t₂ := ht₂.1
    positivity
  have hrp_nn : 0 ≤ charRootPlus N η β t₁ k :=
    le_of_lt (charRootPlus_pos N hηβ ht₁.1 k)
  gcongr

private lemma continuousAt_modeDecayRate (N : ℕ) {η β ε : ℝ} (hηβ : 0 < η * β)
    (hε_lt : ε < min |β| |η|) (k : Fin N) :
    ContinuousAt (fun t : ℝ ↦ modeDecayRate N η β t k) ε := by
  have hη_pos : 0 < |η| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_gt hηβ))
  have hβ_sub : 0 < |β| - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hden : (|β| - ε) * |η| ≠ 0 := mul_ne_zero (ne_of_gt hβ_sub) (ne_of_gt hη_pos)
  have hfun : (fun t : ℝ ↦ modeDecayRate N η β t k) =
      fun t : ℝ ↦ Real.sqrt (η / β) * (|β| * (|η| + t) / ((|β| - t) * |η|)) *
        ((|Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| +
          (2 * (|β| + |η| + t) / Real.sqrt (β * η) + 1) * t / Real.sqrt (η * β)) +
          Real.sqrt ((|Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))| +
            (2 * (|β| + |η| + t) / Real.sqrt (β * η) + 1) * t / Real.sqrt (η * β)) ^ 2 + 1)) := by
    ext t
    rw [modeDecayRate_def, charRootPlus_def, recurrenceHalfCoeff_def, eigvecStabConstTwo_def,
      eigStabConstSharp_def]
  rw [hfun]
  fun_prop (disch := exact hden)

/-- Persistence at strictly larger disorder strengths for smaller `√(η / β)`: if
`√(η / β_2) < √(η / β_1)` (same nonzero `η`) and
`modeDecayRate N η β_1 ε_1 k ≤ 1` holds for all `k` at disorder level `ε_1 < min |β_1| |η|`, then
there exists a strictly larger threshold `ε_2 > ε_1` such that for all `α_2` with
`η + α_2 + β_2 = 0` and all perturbations of `\widehat{T}_N^{(η, β_2)}` with amplitude
`≤ ε_2`, all `N - 1` nontrivial eigenvectors retain exponential skin-effect decay. -/
theorem exists_larger_disorder_exponential_decay {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {η β₁ β₂ ε₁ : ℝ} (hη : η ≠ 0) (hηβ₁ : 0 < η * β₁) (hηβ₂ : 0 < η * β₂)
    (hs_lt : Real.sqrt (η / β₂) < Real.sqrt (η / β₁)) (hε₁_nn : 0 ≤ ε₁)
    (hε₁_lt : ε₁ < min |β₁| |η|)
    (hbound : ∀ k : Fin N, modeDecayRate N η β₁ ε₁ k ≤ 1) :
    ∃ ε₂ : ℝ, ε₁ < ε₂ ∧ ε₂ < min |β₂| |η| ∧
      ∀ (α₂ : ℝ), η + α₂ + β₂ = 0 →
      ∀ (εη εα εβ : Fin N → ℝ),
        perturbationLevel εη εα εβ ≤ ε₂ →
        let ε := perturbationLevel εη εα εβ
        let T := perturbedCornerToeplitz N η α₂ β₂ η β₂ εη εα εβ
        let hT := isHermitian_perturbedSymTridiagCorner N η α₂ β₂ η β₂ εη εα εβ
        ∃ π : Equiv.Perm (Fin N), ∀ k : Fin N, k.1 ≠ 0 →
          let lamHat := hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k))
          let xHat := perturbedEigvec N η α₂ β₂ εη εα εβ k lamHat
          let q := modeDecayRate N η β₂ ε k
          xHat ≠ 0 ∧
          T *ᵥ xHat = lamHat • xHat ∧
          (0 < q ∧ q < 1) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin N, |xHat j| ≤ C * q ^ j.1 := by
  have hlt : ∀ k : Fin N, modeDecayRate N η β₂ ε₁ k < 1 := fun k ↦
    lt_of_lt_of_le (modeDecayRate_lt_of_abs_lt N hη hηβ₁ hηβ₂ hs_lt hε₁_nn hε₁_lt k).2
      (hbound k)
  have hε₁_lt₂ : ε₁ < min |β₂| |η| :=
    (modeDecayRate_lt_of_abs_lt N hη hηβ₁ hηβ₂ hs_lt hε₁_nn hε₁_lt ⟨0, NeZero.pos N⟩).1
  have hev : ∀ᶠ t in nhds ε₁, ∀ k : Fin N, modeDecayRate N η β₂ t k < 1 := by
    rw [Filter.eventually_all]
    intro k
    exact (continuousAt_modeDecayRate N hηβ₂ hε₁_lt₂ k).eventually (Iio_mem_nhds (hlt k))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  let ε₂ : ℝ := min ((ε₁ + min |β₂| |η|) / 2) (ε₁ + δ / 2)
  have hε₁_lt_ε₂ : ε₁ < ε₂ := lt_min (by linarith) (by linarith)
  have hε₂_lt : ε₂ < min |β₂| |η| := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε₂_ball : ε₂ ∈ Metric.ball ε₁ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hε₁_lt_ε₂)]
    linarith [min_le_right ((ε₁ + min |β₂| |η|) / 2) (ε₁ + δ / 2)]
  have hε₂_decay : ∀ k : Fin N, modeDecayRate N η β₂ ε₂ k < 1 := hball hε₂_ball
  refine ⟨ε₂, hε₁_lt_ε₂, hε₂_lt, fun α₂ hsum εη εα εβ hε_le ↦ ?_⟩
  set ε := perturbationLevel εη εα εβ
  have hε_nn : 0 ≤ ε := perturbationLevel_nonneg εη εα εβ
  have hε_lt : ε < min |β₂| |η| := lt_of_le_of_lt hε_le hε₂_lt
  obtain ⟨π, hπ⟩ := eigenvector_stability_gauge hN hsum hηβ₂ εη εα εβ hε_lt
  refine ⟨π, fun k hk ↦ ?_⟩
  obtain ⟨hx_ne, hmv, -, -, -, hdec⟩ := hπ k hk
  have hq_le : modeDecayRate N η β₂ ε k ≤ modeDecayRate N η β₂ ε₂ k :=
    modeDecayRate_monotoneOn N hηβ₂ k ⟨hε_nn, hε_lt⟩ ⟨by linarith, hε₂_lt⟩ hε_le
  have hq_pos := modeDecayRate_pos N hηβ₂ hε_nn hε_lt k
  have hq_lt : |modeDecayRate N η β₂ ε k| < 1 := by
    rw [abs_of_pos hq_pos]
    exact lt_of_le_of_lt hq_le (hε₂_decay k)
  exact ⟨hx_ne, hmv, hdec hq_lt⟩

end DisorderMonotonicity

end Papers.arxiv_2308_06124
