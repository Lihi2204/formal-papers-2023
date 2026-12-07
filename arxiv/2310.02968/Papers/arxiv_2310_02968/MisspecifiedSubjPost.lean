module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.Misspecified

/-!
# Subject-Specific Posterior Mean Lower Bounds under Misspecification (Theorem S.1)

Frequentist Sobolev-ball minimax lower bounds for the subject-specific hierarchical Bayes
posterior mean estimator `postMeanF` under misspecified working prior eigenvalues `zeta` and
`tzeta` in `arXiv:2310.02968v3`, covering both `β = α` with arbitrary `βtilde > 0` and
`βtilde = αtilde` with arbitrary `β > 0` across the population-dominated and subject-dominated
regimes, under standard Lean axioms.

## Source correspondence
From `proofs_v5.tex`:
- Theorem S.1 (`proofs_v5.tex:525-625`, Section S.6):
  `misspecified_postMeanF_lower_of_beta_eq_alpha`,
  `misspecified_postMeanF_lower_of_betaTilde_eq_alphaTilde`, and the log-threshold equivalence
  `postMeanF_misspecified_regime_le_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Coordinate noise bounds and exact MSE split for `postMeanF` -/

private lemma summable_sq_of_summable_nnreal' {f : ℕ → ℝ≥0}
    (hf : Summable (fun k : ℕ ↦ (f k : ℝ))) :
    Summable (fun k : ℕ ↦ (f k : ℝ) ^ 2) := by
  let S : ℝ := ∑' j : ℕ, (f j : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hf.mul_left S)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hf.le_tsum k fun _ _ ↦ (f _).coe_nonneg) (f k).coe_nonneg

private lemma summable_postMeanFNoiseTerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {zeta tzeta tlam : ℕ → ℝ≥0} (htlam : Summable (fun k : ℕ ↦ (tlam k : ℝ)))
    (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ)))
    (htzeta : Summable (fun k : ℕ ↦ (tzeta k : ℝ))) :
    Summable (fun k : ℕ ↦ postMeanFNoiseTerm zeta tzeta tlam m n k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w : ℕ → ℝ := fun k ↦ (n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)
  let s : ℕ → ℝ := fun k ↦
    (n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
      ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))
  let v : ℕ → ℝ := fun k ↦ (1 - w k) * s k / (m : ℝ)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hw_le_mul : ∀ k, w k ≤ (n : ℝ) * (tzeta k : ℝ) := fun k ↦ by
    dsimp [w]
    exact div_le_self (by positivity) (by linarith [mul_nonneg hn_pos.le (tzeta k).coe_nonneg])
  have hv_eq : ∀ k, v k =
      (n : ℝ) * (zeta k : ℝ) /
        (((n : ℝ) * (tzeta k : ℝ) + 1) *
          ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) := by
    intro k
    dsimp [v, w, s]
    have hd1 : (n : ℝ) * (tzeta k : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
      positivity
    field_simp [hm_pos.ne', hd1, hd2]
    ring
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ by rw [hv_eq k]; positivity
  have hv_le_mul : ∀ k, v k ≤ (n : ℝ) * (zeta k : ℝ) := fun k ↦ by
    rw [hv_eq k]
    have hd1 : 1 ≤ (n : ℝ) * (tzeta k : ℝ) + 1 := by
      linarith [mul_nonneg hn_pos.le (tzeta k).coe_nonneg]
    have hd2 : 1 ≤ (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) := by
      linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg]
    exact div_le_self (by positivity) (by nlinarith)
  have hw_plus_v_le_one : ∀ k, w k + v k ≤ 1 := by
    intro k
    have hident : 1 - (w k + (m : ℝ) * v k) =
        1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) := by
      dsimp [w, v, s]
      have hd1 : (n : ℝ) * (tzeta k : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
        positivity
      field_simp [hm_pos.ne', hd1, hd2]
      ring
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hv_le : v k ≤ (m : ℝ) * v k := le_mul_of_one_le_left (hv_nonneg k) hm1
    have hpos : 0 ≤ 1 - (w k + (m : ℝ) * v k) := by rw [hident]; positivity
    linarith
  let Tmax : ℝ := ∑' j : ℕ, (tlam j : ℝ)
  have hs2 : Summable (fun k : ℕ ↦ 2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2)) :=
    ((summable_sq_of_summable_nnreal' htzeta).mul_left ((n : ℝ) ^ 2)).mul_left (2 * (n : ℝ)⁻¹)
  have hs3 : Summable (fun k : ℕ ↦
      (2 * (n : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ) * (Tmax + (n : ℝ)⁻¹)) *
        ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2)) :=
    ((summable_sq_of_summable_nnreal' hzeta).mul_left ((n : ℝ) ^ 2)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ by rw [postMeanFNoiseTerm_def]; dsimp only; positivity)
    (fun k ↦ ?_) ((htlam.add hs2).add hs3)
  rw [postMeanFNoiseTerm_def]
  dsimp only
  change (w k + v k - 1) ^ 2 * (tlam k : ℝ) + (w k + v k) ^ 2 * (n : ℝ)⁻¹ +
      ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (tlam k : ℝ) + v k ^ 2 * (n : ℝ)⁻¹) ≤ _
  have h1 : (w k + v k - 1) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ w k + v k := add_nonneg (hw_nonneg k) (hv_nonneg k)
    have hle := hw_plus_v_le_one k
    nlinarith
  have h2 : (w k + v k) ^ 2 ≤ 2 * w k ^ 2 + 2 * v k ^ 2 := by nlinarith [sq_nonneg (w k - v k)]
  have hw_sq : w k ^ 2 ≤ (n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (hw_nonneg k) (hw_le_mul k) 2
    rwa [mul_pow] at hsq
  have hv_sq : v k ^ 2 ≤ (n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (hv_nonneg k) (hv_le_mul k) 2
    rwa [mul_pow] at hsq
  have ht_le : (tlam k : ℝ) ≤ Tmax := htlam.le_tsum k fun j _ ↦ (tlam j).coe_nonneg
  have ht1 : (w k + v k - 1) ^ 2 * (tlam k : ℝ) ≤ (tlam k : ℝ) :=
    mul_le_of_le_one_left (tlam k).coe_nonneg h1
  have ht2 : (w k + v k) ^ 2 * (n : ℝ)⁻¹ ≤
      2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2) +
        2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by
    calc (w k + v k) ^ 2 * (n : ℝ)⁻¹
        ≤ (2 * w k ^ 2 + 2 * v k ^ 2) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * (n : ℝ)⁻¹ * w k ^ 2 + 2 * (n : ℝ)⁻¹ * v k ^ 2 := by ring
      _ ≤ 2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2) +
            2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by gcongr
  have ht3 : ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (tlam k : ℝ) + v k ^ 2 * (n : ℝ)⁻¹) ≤
      ((m - 1 : ℕ) : ℝ) * (Tmax + (n : ℝ)⁻¹) * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by
    calc ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (tlam k : ℝ) + v k ^ 2 * (n : ℝ)⁻¹)
        = ((m - 1 : ℕ) : ℝ) * ((tlam k : ℝ) + (n : ℝ)⁻¹) * v k ^ 2 := by ring
      _ ≤ ((m - 1 : ℕ) : ℝ) * (Tmax + (n : ℝ)⁻¹) * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by gcongr
  linarith

/-- Universal coordinatewise lower bounds on `postMeanFNoiseTerm` when `2 ≤ m` and `1 ≤ n`. -/
theorem postMeanF_noise_lower_universal (zeta tzeta tlam : ℕ → ℝ≥0) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    (1 / 4 : ℝ) *
        (((n : ℝ) * (tzeta k : ℝ) ^ 2 + (tlam k : ℝ)) /
          ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2) ≤
      postMeanFNoiseTerm zeta tzeta tlam m n k ∧
    ((m - 1 : ℕ) : ℝ) *
        (((n : ℝ) * (zeta k : ℝ) /
          (((n : ℝ) * (tzeta k : ℝ) + 1) *
            ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)))) ^ 2 *
          (n : ℝ)⁻¹) ≤
      postMeanFNoiseTerm zeta tzeta tlam m n k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let D₁ : ℝ := (n : ℝ) * (tzeta k : ℝ) + 1
  let D₂ : ℝ := (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 < D₂ := by dsimp [D₂]; positivity
  let w : ℝ := (n : ℝ) * (tzeta k : ℝ) / D₁
  let s : ℝ := (n : ℝ) * (m : ℝ) * (zeta k : ℝ) / D₂
  have hv_eq : (1 - w) * s / (m : ℝ) = (n : ℝ) * (zeta k : ℝ) / (D₁ * D₂) := by
    dsimp only [w, s, D₁, D₂]
    field_simp [hm_pos.ne', hD₁.ne', hD₂.ne']
    ring
  rw [postMeanFNoiseTerm_def]
  dsimp only
  refine ⟨?_, ?_⟩
  · have h1m_eq : 1 - (w + (1 - w) * s / (m : ℝ)) =
        (D₁ + (n : ℝ) * ((m - 1 : ℕ) : ℝ) * (zeta k : ℝ)) / (D₁ * D₂) := by
      rw [hv_eq, hm_sub]
      dsimp only [w, D₁, D₂]
      field_simp [hD₁.ne', hD₂.ne']
      ring
    have hnum_ge : (1 / 2 : ℝ) * D₂ ≤ D₁ + (n : ℝ) * ((m - 1 : ℕ) : ℝ) * (zeta k : ℝ) := by
      have hm_half : (1 / 2 : ℝ) * (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by linarith
      have hd_half : (1 / 2 : ℝ) * D₁ ≤ D₁ := by linarith
      have hnmz : (1 / 2 : ℝ) * ((n : ℝ) * (m : ℝ) * (zeta k : ℝ)) ≤
          (n : ℝ) * ((m - 1 : ℕ) : ℝ) * (zeta k : ℝ) := by
        calc (1 / 2 : ℝ) * ((n : ℝ) * (m : ℝ) * (zeta k : ℝ))
            = (n : ℝ) * ((1 / 2 : ℝ) * (m : ℝ)) * (zeta k : ℝ) := by ring
          _ ≤ (n : ℝ) * ((m - 1 : ℕ) : ℝ) * (zeta k : ℝ) := by gcongr
      calc (1 / 2 : ℝ) * D₂ = (1 / 2 : ℝ) * D₁ + (1 / 2 : ℝ) * ((n : ℝ) * (m : ℝ) * (zeta k : ℝ)) :=
            by dsimp [D₁, D₂]; ring
        _ ≤ D₁ + (n : ℝ) * ((m - 1 : ℕ) : ℝ) * (zeta k : ℝ) := add_le_add hd_half hnmz
    have hinv_ge : 1 / (2 * D₁) ≤ 1 - (w + (1 - w) * s / (m : ℝ)) := by
      rw [h1m_eq]
      calc 1 / (2 * D₁) = ((1 / 2 : ℝ) * D₂) / (D₁ * D₂) := by
            field_simp [hD₁.ne', hD₂.ne']
        _ ≤ (D₁ + (n : ℝ) * ((m - 1 : ℕ) : ℝ) * (zeta k : ℝ)) / (D₁ * D₂) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hsq_tl : (1 / 4 : ℝ) * ((tlam k : ℝ) / D₁ ^ 2) ≤
        (w + (1 - w) * s / (m : ℝ) - 1) ^ 2 * (tlam k : ℝ) := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * D₁)) hinv_ge 2
      have hsq_eq : (w + (1 - w) * s / (m : ℝ) - 1) ^ 2 = (1 - (w + (1 - w) * s / (m : ℝ))) ^ 2 :=
        by ring
      rw [hsq_eq]
      calc (1 / 4 : ℝ) * ((tlam k : ℝ) / D₁ ^ 2) = (1 / (2 * D₁)) ^ 2 * (tlam k : ℝ) := by
            field_simp [hD₁.ne']; ring
        _ ≤ (1 - (w + (1 - w) * s / (m : ℝ))) ^ 2 * (tlam k : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (tlam k).coe_nonneg
    have hw_nn : 0 ≤ w := by dsimp [w]; positivity
    have hw_le_sum : w ≤ w + (1 - w) * s / (m : ℝ) := by
      have h1w : 0 ≤ 1 - w := sub_nonneg.mpr (by dsimp [w]; rw [div_le_one hD₁]; linarith)
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      exact le_add_of_nonneg_right (by positivity)
    have hsq_tz : (1 / 4 : ℝ) * ((n : ℝ) * (tzeta k : ℝ) ^ 2 / D₁ ^ 2) ≤
        (w + (1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹ := by
      have hsq := pow_le_pow_left₀ hw_nn hw_le_sum 2
      have hw_term : w ^ 2 * (n : ℝ)⁻¹ = (n : ℝ) * (tzeta k : ℝ) ^ 2 / D₁ ^ 2 := by
        dsimp only [w]; field_simp [hn_pos.ne', hD₁.ne']
      calc (1 / 4 : ℝ) * ((n : ℝ) * (tzeta k : ℝ) ^ 2 / D₁ ^ 2)
          ≤ 1 * ((n : ℝ) * (tzeta k : ℝ) ^ 2 / D₁ ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = w ^ 2 * (n : ℝ)⁻¹ := by rw [one_mul, hw_term]
        _ ≤ (w + (1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
    have h3_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) *
        (((1 - w) * s / (m : ℝ)) ^ 2 * (tlam k : ℝ) +
          ((1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹) := by positivity
    calc (1 / 4 : ℝ) * (((n : ℝ) * (tzeta k : ℝ) ^ 2 + (tlam k : ℝ)) / D₁ ^ 2)
        = (1 / 4 : ℝ) * ((n : ℝ) * (tzeta k : ℝ) ^ 2 / D₁ ^ 2) +
            (1 / 4 : ℝ) * ((tlam k : ℝ) / D₁ ^ 2) := by ring
      _ ≤ (w + (1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹ +
            (w + (1 - w) * s / (m : ℝ) - 1) ^ 2 * (tlam k : ℝ) +
            ((m - 1 : ℕ) : ℝ) *
              (((1 - w) * s / (m : ℝ)) ^ 2 * (tlam k : ℝ) +
                ((1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹) := by linarith only [hsq_tl, hsq_tz, h3_nn]
      _ = _ := by ring
  · rw [← hv_eq]
    have h12_nn : 0 ≤ (w + (1 - w) * s / (m : ℝ) - 1) ^ 2 * (tlam k : ℝ) +
        (w + (1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹ := by positivity
    have h3_le : ((m - 1 : ℕ) : ℝ) * (((1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹) ≤
        ((m - 1 : ℕ) : ℝ) *
          (((1 - w) * s / (m : ℝ)) ^ 2 * (tlam k : ℝ) +
            ((1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)
    linarith only [h12_nn, h3_le]

/-- Lower bound on the total subject-specific posterior mean noise sum
`∑' k, postMeanFNoiseTerm zeta tzeta M.tlam m n k ≳ n ^ (-2 * min βtilde αtilde / (1 + 2 * βtilde))`
when `2 ≤ m` and `1 ≤ n`. -/
theorem postMeanF_noise_tsum_lower_of_tzeta {βtilde b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hβtilde : 0 < βtilde) (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁)
    {tzeta : ℕ → ℝ≥0} (htzeta : IsPolyDecay tzeta βtilde b₁ b₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P) {zeta : ℕ → ℝ≥0},
      Summable (fun k : ℕ ↦ (zeta k : ℝ)) →
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      C * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) ≤
        ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
  obtain ⟨hb₁_pos, hb₁_le, htzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp htzeta
  have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
  let c_le : ℝ := (1 / 8 : ℝ) * (b₁ / (b₁ + 1)) ^ 2
  let c_gt : ℝ := (1 / 4 : ℝ) / (b₂ + 1) ^ 2 * (d₁ * (2 * αtilde)⁻¹ * (1 + 1 : ℝ) ^ (-2 * αtilde))
  let C : ℝ := min c_le c_gt
  have hc_le_pos : 0 < c_le := by positivity
  have hc_gt_pos : 0 < c_gt := by positivity
  refine ⟨C, lt_min hc_le_pos hc_gt_pos,
    fun {m n Ω _ P} M {zeta} hzeta hαt hd₁_eq hd₂_eq hm hn ↦ ?_⟩
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁_eq, hd₂_eq] using M.htlam
  have hm1 : 1 ≤ m := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hnoise_sum : Summable (fun k : ℕ ↦ postMeanFNoiseTerm zeta tzeta M.tlam m n k) :=
    summable_postMeanFNoiseTerm hm1 hn M.summable_tlam hzeta
      (NNReal.summable_coe.mpr (htzeta.summable hβtilde))
  let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * βtilde))
  have hX₁ : 1 ≤ X₁ := Real.one_le_rpow hn1 (by positivity)
  let K₁ : ℕ := Nat.floor X₁
  obtain ⟨_, hK₁_half, hK₁_le, hX₁_lt, _⟩ := nat_floor_bounds_of_one_le hX₁
  rcases le_or_gt βtilde αtilde with hba | hab
  · rw [min_eq_left hba]
    have hpt : ∀ k ∈ Finset.range K₁,
        (1 / 4 : ℝ) * (b₁ / (b₁ + 1)) ^ 2 * (n : ℝ)⁻¹ ≤
          postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
      intro k hk
      have hk_lt : k < K₁ := Finset.mem_range.mp hk
      have hk1_le : (k + 1 : ℝ) ≤ X₁ := by
        have : (k + 1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hk_lt
        exact this.trans hK₁_le
      have hnt_ge : b₁ ≤ (n : ℝ) * (tzeta k : ℝ) := by
        have h1 : X₁ ^ (-1 - 2 * βtilde) ≤ (k + 1 : ℝ) ^ (-1 - 2 * βtilde) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk1_le (by linarith)
        rw [rpow_one_div_rpow_neg_one_sub_two hn_pos hβtilde] at h1
        calc b₁ = (n : ℝ) * (b₁ * (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * (b₁ * ((k + 1 : ℝ) ^ (-1 - 2 * βtilde))) := by gcongr
          _ ≤ (n : ℝ) * (tzeta k : ℝ) := mul_le_mul_of_nonneg_left (htzeta_b k).1 hn_pos.le
      have hfrac : b₁ / (b₁ + 1) ≤ (n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hfrac_sq := pow_le_pow_left₀ (by positivity) hfrac 2
      have hterm_ge : (1 / 4 : ℝ) * (b₁ / (b₁ + 1)) ^ 2 * (n : ℝ)⁻¹ ≤
          (1 / 4 : ℝ) * (((n : ℝ) * (tzeta k : ℝ) ^ 2 + (M.tlam k : ℝ)) /
            ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2) := by
        have hnt_eq : ((n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)) ^ 2 * (n : ℝ)⁻¹ =
            (n : ℝ) * (tzeta k : ℝ) ^ 2 / ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2 := by
          field_simp [hn_pos.ne']
        have htl_nn : 0 ≤ (1 / 4 : ℝ) * ((M.tlam k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2) :=
          by positivity
        calc (1 / 4 : ℝ) * (b₁ / (b₁ + 1)) ^ 2 * (n : ℝ)⁻¹
            ≤ (1 / 4 : ℝ) * ((n : ℝ) * (tzeta k : ℝ) /
                ((n : ℝ) * (tzeta k : ℝ) + 1)) ^ 2 * (n : ℝ)⁻¹ := by gcongr
          _ = (1 / 4 : ℝ) * ((n : ℝ) * (tzeta k : ℝ) ^ 2 / ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2) := by
              rw [mul_assoc, hnt_eq]
          _ ≤ _ := by rw [add_div, mul_add]; linarith only [htl_nn]
      exact hterm_ge.trans (postMeanF_noise_lower_universal zeta tzeta M.tlam hm hn k).1
    have hsum_range := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_range
    have hsum_le_tsum := hnoise_sum.sum_le_tsum (Finset.range K₁) fun k _ ↦ by
      rw [postMeanFNoiseTerm_def]; dsimp only; positivity
    calc C * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde))
        ≤ c_le * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ((1 / 2 : ℝ) * X₁) * ((1 / 4 : ℝ) * (b₁ / (b₁ + 1)) ^ 2 * (n : ℝ)⁻¹) := by
          dsimp only [c_le, X₁]; rw [← rpow_one_div_mul_inv_gen hn_pos hβtilde]; ring
      _ ≤ (K₁ : ℝ) * ((1 / 4 : ℝ) * (b₁ / (b₁ + 1)) ^ 2 * (n : ℝ)⁻¹) := by gcongr
      _ ≤ ∑ k ∈ Finset.range K₁, postMeanFNoiseTerm zeta tzeta M.tlam m n k := hsum_range
      _ ≤ ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := hsum_le_tsum
  · rw [min_eq_right hab.le]
    have htail_tlam := tsum_tail_isPolyDecay_lower (M := (1 : ℝ)) (N := (n : ℝ)) (δ := βtilde)
      hαtilde zero_lt_one hn1 hβtilde htlam (by simpa only [one_mul] using hK₁_le)
    have hpt : ∀ j : ℕ,
        ((1 / 4 : ℝ) / (b₂ + 1) ^ 2) * (M.tlam (j + K₁) : ℝ) ≤
          postMeanFNoiseTerm zeta tzeta M.tlam m n (j + K₁) := by
      intro j
      let k : ℕ := j + K₁
      have hu_gt : X₁ < (k + 1 : ℝ) := by
        have : (K₁ : ℝ) + 1 ≤ (k + 1 : ℝ) := by dsimp [k]; push_cast; linarith
        linarith only [hX₁_lt, this]
      have hn_tz : (n : ℝ) * (tzeta k : ℝ) ≤ b₂ := by
        have h1 : (k + 1 : ℝ) ^ (-1 - 2 * βtilde) ≤ X₁ ^ (-1 - 2 * βtilde) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_gt.le (by linarith)
        rw [rpow_one_div_rpow_neg_one_sub_two hn_pos hβtilde] at h1
        calc (n : ℝ) * (tzeta k : ℝ)
            ≤ (n : ℝ) * (b₂ * ((k + 1 : ℝ) ^ (-1 - 2 * βtilde))) :=
              mul_le_mul_of_nonneg_left (htzeta_b k).2 hn_pos.le
          _ ≤ (n : ℝ) * (b₂ * (n : ℝ)⁻¹) := by gcongr
          _ = b₂ := by field_simp [hn_pos.ne']
      have hden_sq : ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2 ≤ (b₂ + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hn_tz]) 2
      have hterm_ge : ((1 / 4 : ℝ) / (b₂ + 1) ^ 2) * (M.tlam k : ℝ) ≤
          (1 / 4 : ℝ) * (((n : ℝ) * (tzeta k : ℝ) ^ 2 + (M.tlam k : ℝ)) /
            ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2) := by
        have htl_le : (M.tlam k : ℝ) / (b₂ + 1) ^ 2 ≤
            ((n : ℝ) * (tzeta k : ℝ) ^ 2 + (M.tlam k : ℝ)) / ((n : ℝ) * (tzeta k : ℝ) + 1) ^ 2 :=
          div_le_div₀ (by positivity)
            (le_add_of_nonneg_left (by positivity)) (by positivity) hden_sq
        calc ((1 / 4 : ℝ) / (b₂ + 1) ^ 2) * (M.tlam k : ℝ)
            = (1 / 4 : ℝ) * ((M.tlam k : ℝ) / (b₂ + 1) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htl_le (by norm_num)
      exact hterm_ge.trans (postMeanF_noise_lower_universal zeta tzeta M.tlam hm hn k).1
    have hshift : (∑' j : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n (j + K₁)) ≤
        ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
      rw [← hnoise_sum.sum_add_tsum_nat_add K₁]
      exact le_add_of_nonneg_left
        (Finset.sum_nonneg fun k _ ↦ by rw [postMeanFNoiseTerm_def]; dsimp only; positivity)
    have htsum_j := (((summable_nat_add_iff K₁).mpr M.summable_tlam).mul_left
      ((1 / 4 : ℝ) / (b₂ + 1) ^ 2)).tsum_le_tsum hpt
      ((summable_nat_add_iff K₁).mpr hnoise_sum)
    rw [tsum_mul_left] at htsum_j
    calc C * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde))
        ≤ c_gt * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((1 / 4 : ℝ) / (b₂ + 1) ^ 2) *
            (d₁ * (2 * αtilde)⁻¹ * (1 + 1 : ℝ) ^ (-2 * αtilde) *
              (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde))) := by dsimp only [c_gt]; ring
      _ ≤ ((1 / 4 : ℝ) / (b₂ + 1) ^ 2) * ∑' j : ℕ, (M.tlam (j + K₁) : ℝ) :=
          mul_le_mul_of_nonneg_left htail_tlam (by positivity)
      _ ≤ ∑' j : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n (j + K₁) := htsum_j
      _ ≤ ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := hshift

private lemma postMeanF_mse_decomp_split {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ)))
    (htzeta : Summable (fun k : ℕ ↦ (tzeta k : ℝ))) (gStar : L2Unit) :
    let biasTerm : ℕ → ℝ := fun k ↦
      (1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) ^ 2 *
        ⟪M.ψ k, gStar⟫_ℝ ^ 2
    (∀ k : ℕ, biasTerm k ≤ ⟪M.ψ k, gStar⟫_ℝ ^ 2) ∧
      Summable biasTerm ∧
      Summable (fun k : ℕ ↦ postMeanFNoiseTerm zeta tzeta M.tlam m n k) ∧
      ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 2 ∂P =
        (∑' k : ℕ, biasTerm k) + ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
  intro biasTerm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
      M.ψ.summable_inner_mul_inner gStar gStar
  have hle : ∀ k : ℕ, biasTerm k ≤ ⟪M.ψ k, gStar⟫_ℝ ^ 2 := fun k ↦ by
    have hle1 : 1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr
        (by linarith [mul_nonneg hn_pos.le (tzeta k).coe_nonneg,
          mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg])
    have hsq1 := pow_le_pow_left₀ (by positivity) hle1 2
    rw [one_pow] at hsq1
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hbias_sum : Summable biasTerm := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hg_sum
  have hnoise_sum : Summable (fun k : ℕ ↦ postMeanFNoiseTerm zeta tzeta M.tlam m n k) :=
    summable_postMeanFNoiseTerm hm hn M.summable_tlam hzeta htzeta
  refine ⟨hle, hbias_sum, hnoise_sum, ?_⟩
  rw [(postMeanF_mse M hm hn hzeta htzeta gStar).2]
  exact hbias_sum.tsum_add hnoise_sum

/-- Lower bound on the frequentist MSE of `postMeanF` at `gStar` by a single mode's bias plus
the full noise sum. -/
theorem postMeanF_mse_ge_bias_add_noise {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ)))
    (htzeta : Summable (fun k : ℕ ↦ (tzeta k : ℝ))) (gStar : L2Unit) (k₀ : ℕ) :
    (1 / ((n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ))) ^ 2 *
        ⟪M.ψ k₀, gStar⟫_ℝ ^ 2 +
      ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k ≤
    ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
      M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
  obtain ⟨_, hbias_sum, _, heq⟩ := postMeanF_mse_decomp_split hm hn M hzeta htzeta gStar
  rw [heq]
  exact add_le_add (hbias_sum.le_tsum k₀ fun _ _ ↦ by positivity) le_rfl

/-- Uniform Sobolev-ellipsoid upper bound on the frequentist MSE of `postMeanF`. -/
theorem postMeanF_mse_le_sq_add_noise {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {α R : ℝ} (hα : 0 ≤ α) {zeta tzeta : ℕ → ℝ≥0}
    (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ)))
    (htzeta : Summable (fun k : ℕ ↦ (tzeta k : ℝ))) :
    ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
      ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
        R ^ 2 + ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
  intro gStar hgStar
  obtain ⟨hle, hbias_sum, _, heq⟩ := postMeanF_mse_decomp_split hm hn M hzeta htzeta gStar
  obtain ⟨hg_sum, htsum_g⟩ := tsum_inner_sq_le_sq_of_mem_sobolevEllipsoid hα hgStar
  rw [heq]
  exact add_le_add ((hbias_sum.tsum_le_tsum hle hg_sum).trans htsum_g) le_rfl

/-! ### 2. Regime-1 noise tail, single-mode bias, and log-threshold helpers -/

private lemma postMeanF_noise_tsum_lower_of_zeta_regime1 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {β c₁ c₂ αtilde b₁ b₂ : ℝ} (hβ : 0 < β) (hαtilde : 0 < αtilde)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta β c₁ c₂)
    (htzeta : IsPolyDecay tzeta αtilde b₁ b₂)
    (hreg : (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) :
    (1 / 2 : ℝ) * ((c₂ + b₂ + 1) ^ 4)⁻¹ *
        (c₁ ^ 2 * (1 + 4 * β)⁻¹ * (1 + 1 : ℝ) ^ (-1 - 4 * β)) *
        ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤
      ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
  obtain ⟨hc₁_pos, hc₁_le, hzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp hzeta
  obtain ⟨hb₁_pos, hb₁_le, htzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp htzeta
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le
  have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm1
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hnoise_sum : Summable (fun k : ℕ ↦ postMeanFNoiseTerm zeta tzeta M.tlam m n k) :=
    summable_postMeanFNoiseTerm hm1 hn M.summable_tlam
      (NNReal.summable_coe.mpr (hzeta.summable hβ))
      (NNReal.summable_coe.mpr (htzeta.summable hαtilde))
  let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * αtilde))
  let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))
  have hX₂ : 1 ≤ X₂ := Real.one_le_rpow hN1 (by positivity)
  let K₂ : ℕ := Nat.floor X₂
  obtain ⟨_, _, hK₂_le, hX₂_lt, _⟩ := nat_floor_bounds_of_one_le hX₂
  obtain ⟨hsum_zsq, htail_zsq⟩ := tsum_tail_sq_isPolyDecay_lower hβ zero_lt_one hN1 hzeta
    (by simpa only [one_mul] using hK₂_le)
  let coeff : ℝ := (1 / 2 : ℝ) * ((c₂ + b₂ + 1) ^ 4)⁻¹
  have hpt : ∀ j : ℕ,
      coeff * (((n * m : ℕ) : ℝ) * (zeta (j + K₂) : ℝ) ^ 2) ≤
        postMeanFNoiseTerm zeta tzeta M.tlam m n (j + K₂) := by
    intro j
    let k : ℕ := j + K₂
    have hu_gt : X₂ < (k + 1 : ℝ) := by
      have : (K₂ : ℝ) + 1 ≤ (k + 1 : ℝ) := by dsimp [k]; push_cast; linarith
      linarith only [hX₂_lt, this]
    have hN_zeta : (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≤ c₂ := by
      have h1 : (k + 1 : ℝ) ^ (-1 - 2 * β) ≤ X₂ ^ (-1 - 2 * β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_gt.le (by linarith)
      rw [rpow_one_div_rpow_neg_one_sub_two hN_pos hβ] at h1
      calc (n : ℝ) * (m : ℝ) * (zeta k : ℝ)
          ≤ (n : ℝ) * (m : ℝ) * (c₂ * ((k + 1 : ℝ) ^ (-1 - 2 * β))) :=
            mul_le_mul_of_nonneg_left (hzeta_b k).2 (by positivity)
        _ ≤ (n : ℝ) * (m : ℝ) * (c₂ * ((n * m : ℕ) : ℝ)⁻¹) := by gcongr
        _ = c₂ := by rw [← hN_cast]; field_simp [hN_pos.ne']
    have hn_tzeta : (n : ℝ) * (tzeta k : ℝ) ≤ b₂ := by
      have h1 : (k + 1 : ℝ) ^ (-1 - 2 * αtilde) ≤ X₁ ^ (-1 - 2 * αtilde) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hreg.trans hu_gt.le) (by linarith)
      rw [rpow_one_div_rpow_neg_one_sub_two hn_pos hαtilde] at h1
      calc (n : ℝ) * (tzeta k : ℝ)
          ≤ (n : ℝ) * (b₂ * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) :=
            mul_le_mul_of_nonneg_left (htzeta_b k).2 hn_pos.le
        _ ≤ (n : ℝ) * (b₂ * (n : ℝ)⁻¹) := by gcongr
        _ = b₂ := by field_simp [hn_pos.ne']
    let D₁ : ℝ := (n : ℝ) * (tzeta k : ℝ) + 1
    let D₂ : ℝ := (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)
    have hD₁_le : D₁ ≤ c₂ + b₂ + 1 := by dsimp [D₁]; linarith only [hn_tzeta, hc₂_pos]
    have hD₂_le : D₂ ≤ c₂ + b₂ + 1 := by dsimp [D₂]; linarith only [hN_zeta, hn_tzeta]
    have hD_prod : D₁ * D₂ ≤ (c₂ + b₂ + 1) ^ 2 := by
      calc D₁ * D₂ ≤ (c₂ + b₂ + 1) * (c₂ + b₂ + 1) :=
            mul_le_mul hD₁_le hD₂_le (by dsimp [D₂]; positivity) (by positivity)
        _ = (c₂ + b₂ + 1) ^ 2 := (sq _).symm
    have hD_pow : (D₁ * D₂) ^ 2 ≤ (c₂ + b₂ + 1) ^ 4 := by
      calc (D₁ * D₂) ^ 2 ≤ ((c₂ + b₂ + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hD_prod 2
        _ = (c₂ + b₂ + 1) ^ 4 := by ring
    have hm1_ge : (1 / 2 : ℝ) * (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hterm_eq : coeff * (((n * m : ℕ) : ℝ) * (zeta k : ℝ) ^ 2) ≤
        ((m - 1 : ℕ) : ℝ) * (((n : ℝ) * (zeta k : ℝ) / (D₁ * D₂)) ^ 2 * (n : ℝ)⁻¹) := by
      have hdiv_ge : ((c₂ + b₂ + 1) ^ 4)⁻¹ ≤ ((D₁ * D₂) ^ 2)⁻¹ :=
        inv_anti₀ (by dsimp [D₁, D₂]; positivity) hD_pow
      calc coeff * (((n * m : ℕ) : ℝ) * (zeta k : ℝ) ^ 2)
          = ((1 / 2 : ℝ) * (m : ℝ)) * ((n : ℝ) * (zeta k : ℝ) ^ 2 * ((c₂ + b₂ + 1) ^ 4)⁻¹) := by
            dsimp only [coeff]; rw [hN_cast]; ring
        _ ≤ ((m - 1 : ℕ) : ℝ) * ((n : ℝ) * (zeta k : ℝ) ^ 2 * ((D₁ * D₂) ^ 2)⁻¹) := by
            gcongr
        _ = ((m - 1 : ℕ) : ℝ) * (((n : ℝ) * (zeta k : ℝ) / (D₁ * D₂)) ^ 2 * (n : ℝ)⁻¹) := by
            field_simp [hn_pos.ne']
    exact hterm_eq.trans (postMeanF_noise_lower_universal zeta tzeta M.tlam hm hn k).2
  have hshift : (∑' j : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n (j + K₂)) ≤
      ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
    rw [← hnoise_sum.sum_add_tsum_nat_add K₂]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun k _ ↦ by rw [postMeanFNoiseTerm_def]; dsimp only; positivity)
  have htsum_j := ((((summable_nat_add_iff K₂).mpr hsum_zsq).mul_left
    ((n * m : ℕ) : ℝ)).mul_left coeff).tsum_le_tsum hpt
    ((summable_nat_add_iff K₂).mpr hnoise_sum)
  rw [tsum_mul_left, tsum_mul_left] at htsum_j
  calc coeff * (c₁ ^ 2 * (1 + 4 * β)⁻¹ * (1 + 1 : ℝ) ^ (-1 - 4 * β)) *
        ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))
      = coeff * (c₁ ^ 2 * (1 + 4 * β)⁻¹ * (1 + 1 : ℝ) ^ (-1 - 4 * β) *
          ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) := by ring
    _ ≤ coeff * (((n * m : ℕ) : ℝ) * ∑' j : ℕ, (zeta (j + K₂) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left htail_zsq (by dsimp [coeff]; positivity)
    _ ≤ ∑' j : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n (j + K₂) := htsum_j
    _ ≤ ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := hshift

private lemma postMeanF_bias_lower_single_mode {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {α R β c₁ c₂ βtilde b₁ b₂ N δ : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (hβ : 0 < β)
    (hβtilde : 0 < βtilde) (hN : 1 ≤ N) (hδ : 0 < δ)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta β c₁ c₂)
    (htzeta : IsPolyDecay tzeta βtilde b₁ b₂) {k₀ : ℕ}
    (hX₁ : (n : ℝ) ^ (1 / (1 + 2 * βtilde)) ≤ (k₀ + 1 : ℝ))
    (hX₂ : ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) ≤ (k₀ + 1 : ℝ))
    (hk₀ : (k₀ : ℝ) ≤ 1 * (N ^ (1 / (1 + 2 * δ)))) :
    let gStar : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • M.ψ k₀
    (R ^ 2 * (1 + 1 : ℝ) ^ (-2 * α) / (b₂ + c₂ + 1) ^ 2) * (N ^ (-(2 * α) / (1 + 2 * δ))) ≤
      (1 / ((n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ))) ^ 2 *
        ⟪M.ψ k₀, gStar⟫_ℝ ^ 2 := by
  intro gStar
  obtain ⟨hc₁_pos, hc₁_le, hzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp hzeta
  obtain ⟨hb₁_pos, hb₁_le, htzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp htzeta
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le
  have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hn_tz : (n : ℝ) * (tzeta k₀ : ℝ) ≤ b₂ := by
    have h1 : (k₀ + 1 : ℝ) ^ (-1 - 2 * βtilde) ≤
        ((n : ℝ) ^ (1 / (1 + 2 * βtilde))) ^ (-1 - 2 * βtilde) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX₁ (by linarith)
    rw [rpow_one_div_rpow_neg_one_sub_two hn_pos hβtilde] at h1
    calc (n : ℝ) * (tzeta k₀ : ℝ)
        ≤ (n : ℝ) * (b₂ * ((k₀ + 1 : ℝ) ^ (-1 - 2 * βtilde))) :=
          mul_le_mul_of_nonneg_left (htzeta_b k₀).2 hn_pos.le
      _ ≤ (n : ℝ) * (b₂ * (n : ℝ)⁻¹) := by gcongr
      _ = b₂ := by field_simp [hn_pos.ne']
  have hN_z : (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) ≤ c₂ := by
    have h1 : (k₀ + 1 : ℝ) ^ (-1 - 2 * β) ≤
        (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) ^ (-1 - 2 * β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX₂ (by linarith)
    rw [rpow_one_div_rpow_neg_one_sub_two hN_pos hβ] at h1
    calc (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ)
        ≤ (n : ℝ) * (m : ℝ) * (c₂ * ((k₀ + 1 : ℝ) ^ (-1 - 2 * β))) :=
          mul_le_mul_of_nonneg_left (hzeta_b k₀).2 (by positivity)
      _ ≤ (n : ℝ) * (m : ℝ) * (c₂ * ((n * m : ℕ) : ℝ)⁻¹) := by gcongr
      _ = c₂ := by rw [← hN_cast]; field_simp [hN_pos.ne']
  have hfrac_sq : (1 / (b₂ + c₂ + 1)) ^ 2 ≤
      (1 / ((n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ))) ^ 2 := by
    have hden_le : (n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) ≤
        b₂ + c₂ + 1 := by linarith only [hn_tz, hN_z]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hinner_ge := (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR zero_lt_one hN hδ hk₀).2
  rw [show (R ^ 2 * (1 + 1 : ℝ) ^ (-2 * α) / (b₂ + c₂ + 1) ^ 2) * (N ^ (-(2 * α) / (1 + 2 * δ))) =
      (1 / (b₂ + c₂ + 1)) ^ 2 *
        (R ^ 2 * (1 + 1 : ℝ) ^ (-2 * α) * (N ^ (-(2 * α) / (1 + 2 * δ)))) by
    rw [one_div, inv_pow]; ring]
  exact mul_le_mul hfrac_sq hinner_ge (by positivity) (by positivity)

/-- Log-threshold equivalence for the misspecified subject-specific posterior mean regime switch
when `2 ≤ n` and `1 ≤ m`: `n ^ (1 / (1 + 2 * αtilde)) ≤ (n * m) ^ (1 / (1 + 2 * β))` holds if
and only if `β ≤ αtilde + (Real.log m / Real.log n) * (1 / 2 + αtilde)`. -/
theorem postMeanF_misspecified_regime_le_iff {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {β αtilde : ℝ} (hβ : 0 < β) (hαtilde : 0 < αtilde) :
    (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) ↔
      β ≤ αtilde + (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h12b : 0 < 1 + 2 * β := by linarith
  have h12at : 0 < 1 + 2 * αtilde := by linarith
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hn_pos,
    Real.log_rpow hN_pos, hN_cast, Real.log_mul hn_pos.ne' hm_pos.ne']
  constructor
  · intro hle
    have hmul : (1 + 2 * β) * Real.log (n : ℝ) ≤
        (1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hle (mul_pos h12at h12b).le
      have hl : (1 + 2 * αtilde) * (1 + 2 * β) * (1 / (1 + 2 * αtilde) * Real.log (n : ℝ)) =
          (1 + 2 * β) * Real.log (n : ℝ) := by field_simp [h12at.ne']
      have hr : (1 + 2 * αtilde) * (1 + 2 * β) *
          (1 / (1 + 2 * β) * (Real.log (n : ℝ) + Real.log (m : ℝ))) =
          (1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by field_simp [h12b.ne']
      rwa [hl, hr] at h1
    have hdiff : 2 * (β - αtilde) * Real.log (n : ℝ) ≤ (1 + 2 * αtilde) * Real.log (m : ℝ) := by
      linarith
    have hdiv := (div_le_div_iff_of_pos_right (mul_pos two_pos hlog_n)).mpr hdiff
    have hl : 2 * (β - αtilde) * Real.log (n : ℝ) / (2 * Real.log (n : ℝ)) = β - αtilde := by
      field_simp [hlog_n.ne']
    have hr : (1 + 2 * αtilde) * Real.log (m : ℝ) / (2 * Real.log (n : ℝ)) =
        (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) := by
      field_simp [hlog_n.ne']
    rw [hl, hr] at hdiv
    linarith
  · intro hreg
    have hdiv : β - αtilde ≤ (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) := by
      linarith
    have hl : β - αtilde = 2 * (β - αtilde) * Real.log (n : ℝ) / (2 * Real.log (n : ℝ)) := by
      field_simp [hlog_n.ne']
    have hr : (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) =
        (1 + 2 * αtilde) * Real.log (m : ℝ) / (2 * Real.log (n : ℝ)) := by
      field_simp [hlog_n.ne']
    rw [hl, hr] at hdiv
    have hdiff := (div_le_div_iff_of_pos_right (mul_pos two_pos hlog_n)).mp hdiv
    have hmul : (1 + 2 * β) * Real.log (n : ℝ) ≤
        (1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr (mul_pos h12at h12b)).le
    have hl2 : ((1 + 2 * αtilde) * (1 + 2 * β))⁻¹ * ((1 + 2 * β) * Real.log (n : ℝ)) =
        1 / (1 + 2 * αtilde) * Real.log (n : ℝ) := by field_simp [h12at.ne', h12b.ne']
    have hr2 : ((1 + 2 * αtilde) * (1 + 2 * β))⁻¹ *
        ((1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ))) =
        1 / (1 + 2 * β) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by
      field_simp [h12at.ne', h12b.ne']
    rwa [hl2, hr2] at h1

/-- Strict log-threshold equivalence for the misspecified subject-specific posterior mean
subject-dominated regime when `2 ≤ n` and `1 ≤ m`. -/
theorem postMeanF_misspecified_regime_lt_iff {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {β αtilde : ℝ} (hβ : 0 < β) (hαtilde : 0 < αtilde) :
    ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) < (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ↔
      αtilde + (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) < β :=
  not_le.symm.trans ((not_congr (postMeanF_misspecified_regime_le_iff hn hm hβ hαtilde)).trans
    not_le)

/-! ### 3. Main Theorem S.1 lower bounds for `postMeanF` -/

/-- Frequentist Sobolev-ball minimax lower bound for the subject-specific posterior mean estimator
`postMeanF` when `β = α` and `βtilde > 0` is arbitrary
(Theorem S.1(a), Section S.6, `proofs_v5.tex:528-533`). -/
theorem misspecified_postMeanF_lower_of_beta_eq_alpha
    {α βtilde R c₁ c₂ b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβtilde : 0 < βtilde) (hR : 0 < R) (hαtilde : 0 < αtilde)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta α c₁ c₂)
    (htzeta : IsPolyDecay tzeta βtilde b₁ b₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      C * ((n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
        ⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
            M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
  by_cases hd₁ : 0 < d₁
  · obtain ⟨hc₁_pos, hc₁_le, _⟩ := (isPolyDecay_iff _ _ _ _).mp hzeta
    obtain ⟨hb₁_pos, hb₁_le, _⟩ := (isPolyDecay_iff _ _ _ _).mp htzeta
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le
    have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
    obtain ⟨C_n, hCn_pos, hCn⟩ := postMeanF_noise_tsum_lower_of_tzeta (d₂ := d₂)
      hβtilde hαtilde hd₁ htzeta
    let c_bias : ℝ := R ^ 2 * (1 + 1 : ℝ) ^ (-2 * α) / (b₂ + c₂ + 1) ^ 2
    have hcb_pos : 0 < c_bias := by positivity
    let C : ℝ := min (C_n / 2) c_bias
    refine ⟨C, lt_min (half_pos hCn_pos) hcb_pos,
      fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm1
    have hzeta_sum : Summable (fun k : ℕ ↦ (zeta k : ℝ)) :=
      NNReal.summable_coe.mpr (hzeta.summable hα)
    have htzeta_sum : Summable (fun k : ℕ ↦ (tzeta k : ℝ)) :=
      NNReal.summable_coe.mpr (htzeta.summable hβtilde)
    have hnoise := hCn M hzeta_sum hαt hd₁_eq hd₂_eq hm hn
    have hup := postMeanF_mse_le_sq_add_noise (R := R) hm1 hn M hα.le hzeta_sum htzeta_sum
    let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * βtilde))
    let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))
    rcases le_or_gt X₁ X₂ with hreg | hreg
    · have hX₂ : 1 ≤ X₂ := Real.one_le_rpow hN1 (by positivity)
      let k₀ : ℕ := Nat.floor X₂
      obtain ⟨_, _, hk₀_le, hX₂_lt, _⟩ := nat_floor_bounds_of_one_le hX₂
      let g₀ : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • M.ψ k₀
      have hmse := postMeanF_mse_ge_bias_add_noise hm1 hn M hzeta_sum htzeta_sum g₀ k₀
      have hbias := postMeanF_bias_lower_single_mode hm1 hn M hα hR.le hα hβtilde hN1 hα
        hzeta htzeta (hreg.trans hX₂_lt.le) hX₂_lt.le (by simpa only [one_mul] using hk₀_le)
      have h1 : C * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) ≤
          ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k :=
        (mul_le_mul_of_nonneg_right
          ((min_le_left _ _).trans (half_le_self hCn_pos.le)) (by positivity)).trans hnoise
      have h2 : C * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
          (1 / ((n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ))) ^ 2 *
            ⟪M.ψ k₀, g₀⟫_ℝ ^ 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hbias
      have hLB : C * ((n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n g₀ ω) -
            M.subjOneFunc g₀ ω‖ ^ 2 ∂P := by
        rw [mul_add]; linarith only [h1, h2, hmse]
      exact le_iSup_sobolevEllipsoid_of_exists hup (single_mode_sobolev_mem hR.le k₀) hLB
    · have hβtilde_lt_α : βtilde < α := by
        by_contra hle
        push Not at hle
        have h1 : X₁ ≤ (n : ℝ) ^ (1 / (1 + 2 * α)) :=
          Real.rpow_le_rpow_of_exponent_le hn1_r
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
        have h2 : (n : ℝ) ^ (1 / (1 + 2 * α)) ≤ X₂ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_right n hm1)
            (by positivity)
        exact absurd (h1.trans h2) (not_le.mpr hreg)
      have hN_le_n : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
          (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) := by
        have h1 : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
            (n : ℝ) ^ (-(2 * α) / (1 + 2 * α)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast Nat.le_mul_of_pos_right n hm1)
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        have h2 : (n : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
            (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) :=
          rpow_neg_two_div_one_add_le_of_le hn1_r hβtilde hβtilde_lt_α.le
        have h3 : (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) ≤
            (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) :=
          Real.rpow_le_rpow_of_exponent_le hn1_r
            (div_le_div_of_nonneg_right (by linarith [min_le_left βtilde αtilde]) (by positivity))
        exact h1.trans (h2.trans h3)
      let g₀ : L2Unit := (R * (((0 : ℕ) + 1 : ℝ) ^ (-α))) • M.ψ 0
      have hmse := postMeanF_mse_ge_bias_add_noise hm1 hn M hzeta_sum htzeta_sum g₀ 0
      have hbias_nn : 0 ≤ (1 / ((n : ℝ) * (tzeta 0 : ℝ) + 1 +
          (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ))) ^ 2 * ⟪M.ψ 0, g₀⟫_ℝ ^ 2 := by positivity
      have hLB : C * ((n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n g₀ ω) -
            M.subjOneFunc g₀ ω‖ ^ 2 ∂P := by
        calc C * ((n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
              ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))
            ≤ (C_n / 2) * (2 * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde))) :=
              mul_le_mul (min_le_left _ _) (by linarith only [hN_le_n]) (by positivity)
                (by positivity)
          _ = C_n * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) := by ring
          _ ≤ ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := hnoise
          _ ≤ _ := by linarith only [hmse, hbias_nn]
      exact le_iSup_sobolevEllipsoid_of_exists hup (single_mode_sobolev_mem hR.le 0) hLB
  · refine ⟨1, zero_lt_one, fun M _ hd₁_eq _ _ _ ↦ ?_⟩
    exact absurd (hd₁_eq ▸ ((isPolyDecay_iff _ _ _ _).mp M.htlam).1) hd₁

/-- Frequentist Sobolev-ball minimax lower bound for the subject-specific posterior mean estimator
`postMeanF` when `βtilde = αtilde` and `β > 0` is arbitrary, across both the population-dominated
and subject-dominated regimes (Theorem S.1(b), Section S.6, `proofs_v5.tex:534-541`). -/
theorem misspecified_postMeanF_lower_of_betaTilde_eq_alphaTilde
    {α β R c₁ c₂ b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (hαtilde : 0 < αtilde)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta β c₁ c₂)
    (htzeta : IsPolyDecay tzeta αtilde b₁ b₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (let rate : ℝ :=
        if (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) then
          (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))
        else (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * αtilde))
      C * rate ≤
        ⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
            M.subjOneFunc gStar ω‖ ^ 2 ∂P) := by
  by_cases hd₁ : 0 < d₁
  · obtain ⟨hc₁_pos, hc₁_le, _⟩ := (isPolyDecay_iff _ _ _ _).mp hzeta
    obtain ⟨hb₁_pos, hb₁_le, _⟩ := (isPolyDecay_iff _ _ _ _).mp htzeta
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le
    have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
    obtain ⟨C_n, hCn_pos, hCn⟩ := postMeanF_noise_tsum_lower_of_tzeta (d₂ := d₂)
      hαtilde hαtilde hd₁ htzeta
    let c_zeta : ℝ := (1 / 2 : ℝ) * ((c₂ + b₂ + 1) ^ 4)⁻¹ *
      (c₁ ^ 2 * (1 + 4 * β)⁻¹ * (1 + 1 : ℝ) ^ (-1 - 4 * β))
    let c_bias : ℝ := R ^ 2 * (1 + 1 : ℝ) ^ (-2 * α) / (b₂ + c₂ + 1) ^ 2
    have hcz_pos : 0 < c_zeta := by positivity
    have hcb_pos : 0 < c_bias := by positivity
    let C : ℝ := min (C_n / 2) (min (c_zeta / 2) c_bias)
    refine ⟨C, lt_min (half_pos hCn_pos) (lt_min (half_pos hcz_pos) hcb_pos),
      fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm1
    have hzeta_sum : Summable (fun k : ℕ ↦ (zeta k : ℝ)) :=
      NNReal.summable_coe.mpr (hzeta.summable hβ)
    have htzeta_sum : Summable (fun k : ℕ ↦ (tzeta k : ℝ)) :=
      NNReal.summable_coe.mpr (htzeta.summable hαtilde)
    have hnoise := hCn M hzeta_sum hαt hd₁_eq hd₂_eq hm hn
    rw [min_self] at hnoise
    have hnoise_nn : 0 ≤ ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k :=
      (mul_nonneg hCn_pos.le (by positivity)).trans hnoise
    have hup := postMeanF_mse_le_sq_add_noise (R := R) hm1 hn M hα.le hzeta_sum htzeta_sum
    let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * αtilde))
    let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))
    by_cases hreg : X₁ ≤ X₂
    · simp only [X₁, X₂] at hreg; simp only [hreg, ↓reduceIte]
      have ht_part : C * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
          (1 / 2 : ℝ) * ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
        calc C * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))
            ≤ (C_n / 2) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (1 / 2 : ℝ) * (C_n * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) := by ring
          _ ≤ (1 / 2 : ℝ) * ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k :=
              mul_le_mul_of_nonneg_left hnoise (by norm_num)
      rcases le_or_gt β α with hβα | hαβ
      · rw [min_eq_left hβα]
        let g₀ : L2Unit := (R * (((0 : ℕ) + 1 : ℝ) ^ (-α))) • M.ψ 0
        have hmse := postMeanF_mse_ge_bias_add_noise hm1 hn M hzeta_sum htzeta_sum g₀ 0
        have hbias_nn : 0 ≤ (1 / ((n : ℝ) * (tzeta 0 : ℝ) + 1 +
            (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ))) ^ 2 * ⟪M.ψ 0, g₀⟫_ℝ ^ 2 := by positivity
        have hzeta_r1 := postMeanF_noise_tsum_lower_of_zeta_regime1 hm hn M hβ hαtilde
          hzeta htzeta hreg
        have hN_part : C * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤
            (1 / 2 : ℝ) * ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := by
          calc C * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))
              ≤ (c_zeta / 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) :=
                mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
                  (by positivity)
            _ = (1 / 2 : ℝ) * (c_zeta * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) := by ring
            _ ≤ (1 / 2 : ℝ) * ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k :=
                mul_le_mul_of_nonneg_left hzeta_r1 (by norm_num)
        have hLB : C * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
              ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) ≤
            ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n g₀ ω) -
              M.subjOneFunc g₀ ω‖ ^ 2 ∂P := by
          rw [mul_add]; linarith only [ht_part, hN_part, hmse, hbias_nn]
        exact le_iSup_sobolevEllipsoid_of_exists hup (single_mode_sobolev_mem hR.le 0) hLB
      · rw [min_eq_right hαβ.le]
        have hX₂ : 1 ≤ X₂ := Real.one_le_rpow hN1 (by positivity)
        let k₀ : ℕ := Nat.floor X₂
        obtain ⟨_, _, hk₀_le, hX₂_lt, _⟩ := nat_floor_bounds_of_one_le hX₂
        let g₀ : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • M.ψ k₀
        have hmse := postMeanF_mse_ge_bias_add_noise hm1 hn M hzeta_sum htzeta_sum g₀ k₀
        have hbias := postMeanF_bias_lower_single_mode hm1 hn M hα hR.le hβ hαtilde hN1 hβ
          hzeta htzeta (hreg.trans hX₂_lt.le) hX₂_lt.le (by simpa only [one_mul] using hk₀_le)
        have hN_part : C * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) ≤
            (1 / ((n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ))) ^ 2 *
              ⟪M.ψ k₀, g₀⟫_ℝ ^ 2 :=
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (by positivity)).trans hbias
        have hLB : C * ((n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
              ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β))) ≤
            ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n g₀ ω) -
              M.subjOneFunc g₀ ω‖ ^ 2 ∂P := by
          rw [mul_add]; linarith only [ht_part, hN_part, hmse, hnoise_nn]
        exact le_iSup_sobolevEllipsoid_of_exists hup (single_mode_sobolev_mem hR.le k₀) hLB
    · simp only [X₁, X₂] at hreg; simp only [hreg, ↓reduceIte]; push Not at hreg
      rcases le_or_gt αtilde α with hat_le | ha_lt
      · rw [min_eq_right hat_le]
        let g₀ : L2Unit := (R * (((0 : ℕ) + 1 : ℝ) ^ (-α))) • M.ψ 0
        have hmse := postMeanF_mse_ge_bias_add_noise hm1 hn M hzeta_sum htzeta_sum g₀ 0
        have hbias_nn : 0 ≤ (1 / ((n : ℝ) * (tzeta 0 : ℝ) + 1 +
            (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ))) ^ 2 * ⟪M.ψ 0, g₀⟫_ℝ ^ 2 := by positivity
        have hLB : C * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
            ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n g₀ ω) -
              M.subjOneFunc g₀ ω‖ ^ 2 ∂P := by
          calc C * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))
              ≤ C_n * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
                mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (half_le_self hCn_pos.le))
                  (by positivity)
            _ ≤ ∑' k : ℕ, postMeanFNoiseTerm zeta tzeta M.tlam m n k := hnoise
            _ ≤ _ := by linarith only [hmse, hbias_nn]
        exact le_iSup_sobolevEllipsoid_of_exists hup (single_mode_sobolev_mem hR.le 0) hLB
      · rw [min_eq_left ha_lt.le]
        have hX₁ : 1 ≤ X₁ := Real.one_le_rpow hn1_r (by positivity)
        let k₀ : ℕ := Nat.floor X₁
        obtain ⟨_, _, hk₀_le, hX₁_lt, _⟩ := nat_floor_bounds_of_one_le hX₁
        let g₀ : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • M.ψ k₀
        have hmse := postMeanF_mse_ge_bias_add_noise hm1 hn M hzeta_sum htzeta_sum g₀ k₀
        have hbias := postMeanF_bias_lower_single_mode hm1 hn M hα hR.le hβ hαtilde hn1_r hαtilde
          hzeta htzeta hX₁_lt.le (hreg.le.trans hX₁_lt.le) (by simpa only [one_mul] using hk₀_le)
        have hLB : C * (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde)) ≤
            ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n g₀ ω) -
              M.subjOneFunc g₀ ω‖ ^ 2 ∂P := by
          calc C * (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde))
              ≤ c_bias * (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde)) :=
                mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
                  (by positivity)
            _ ≤ (1 / ((n : ℝ) * (tzeta k₀ : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ))) ^ 2 *
                  ⟪M.ψ k₀, g₀⟫_ℝ ^ 2 := hbias
            _ ≤ _ := by linarith only [hmse, hnoise_nn]
        exact le_iSup_sobolevEllipsoid_of_exists hup (single_mode_sobolev_mem hR.le k₀) hLB
  · refine ⟨1, zero_lt_one, fun M _ hd₁_eq _ _ _ ↦ ?_⟩
    exact absurd (hd₁_eq ▸ ((isPolyDecay_iff _ _ _ _).mp M.htlam).1) hd₁

end Papers.arxiv_2310_02968
