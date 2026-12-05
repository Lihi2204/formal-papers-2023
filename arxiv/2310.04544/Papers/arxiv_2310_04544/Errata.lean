module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.Defs

/-!
# Source Divergence Counterexamples and Repaired Equivalences (`arXiv:2310.04544v1`)

Formalizes the two typographical errors and one proof-range boundary note in János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`,
`main.tex`):

1. **Theorem 1 (`\label{th:1}`, line 249)**: The statement reads `η < max(1/3, 2^{-ℓ})`, whereas
   `\eqref{eq:2.3}`–`\eqref{eq:2.6}` and `\eqref{eq:3.1}` (line 371) require
   `η < min(1/3, 2^{-ℓ})`. For every `ℓ ≥ 2`, at `η = 2^{-ℓ} < max(1/3, 2^{-ℓ}) = 1/3` the
   denominators `2^{-ℓ} - η` and `2^{-(ℓ - 1)} - 2η` of `u_ℓ(η)` and `v_ℓ(η)` vanish, and for
   every `η ∈ (2^{-ℓ}, 1/3)` all denominators are nonzero while the explicit `\eqref{eq:2.6}` /
   `\eqref{eq:2.9}` upper bounds are strictly negative (`< 0 ≤ B(η)`), refuting
   `B(η) ≤ 4 / ((ℓ + 2)(1 - 2^ℓ η))` (`erratum1_theorem1_max_counterexample`).
2. **Equation `\eqref{eq:3.4}` (line 401)**: A missing closing brace prints
   `N^{1/2^{ℓ - 1}} - 2η ≫ T^{μ(α_{ℓ - 1}) + ε}` in place of
   `N^{1/2^{ℓ - 1} - 2η} ≫ T^{μ(α_{ℓ - 1}) + ε}` (`erratum2_eq34_corrected_equiv` and
   `erratum2_eq34_unconditional_counterexample`).
3. **Proof range of `\eqref{eq:3.18}`–`\eqref{eq:3.19}` (lines 511–519) for Theorem 2
   (`\label{th:2}`, line 341)**: Pintz's `α₁ = α₂ = 0` estimate establishes
   `B(η) ≤ max(2 / (1 - η), 3 / (2 (1 - 2η)))` on `(0, 1/3)`, whose second branch exceeds
   `2 / (1 - η)` on `(1/5, 1/3)` (`erratum3_eq318_exceeds_on_fifth_to_third`); Theorem 2 itself
   holds on all `η ≤ 1/2` by combining `\eqref{eq:3.19}` on `(0, 1/5]` with Huxley's bound
   `B(η) ≤ 12/5` on `[1/5, 1/3]` (`theorem_2` in `MainTheorems.lean`).
-/

namespace Papers.arxiv_2310_04544

/-! ### Erratum 1: `max` vs. `min` in Theorem 1 (`\label{th:1}`) -/

/-- For every `ℓ ≥ 2`:
1. `min (1 / 3) (2 ^ (-ℓ)) < max (1 / 3) (2 ^ (-ℓ)) = 1 / 3`;
2. At `η = 2 ^ (-ℓ) < max (1 / 3) (2 ^ (-ℓ))`, the denominators `2 ^ (-ℓ) - η` and
   `2 ^ (-(ℓ - 1)) - 2η` of `u_ℓ(η)` (`\eqref{eq:2.4}`) and `v_ℓ(η)` (`\eqref{eq:2.5}`) vanish;
3. For every `η` with `2 ^ (-ℓ) < η < 1 / 3`, `η < max (1 / 3) (2 ^ (-ℓ))` holds with nonzero
   denominators `2 ^ (-ℓ) - η ≠ 0`, `2 ^ (-(ℓ - 1)) - 2η ≠ 0`, and `1 - 2 ^ ℓ * η ≠ 0`, yet
   `u_ℓ(η) ≤ 0`, `v_ℓ(η) ≤ 0`, and `4 / ((ℓ + 2)(1 - 2^ℓ η)) < 0`, refuting
   `B(η) ≤ 4 / ((ℓ + 2)(1 - 2^ℓ η))` (`\eqref{eq:2.9}`). -/
public theorem erratum1_theorem1_max_counterexample {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    min (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) < max (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) ∧
    ((2 : ℝ) ^ (-(ℓ : ℤ)) < max (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) ∧
      (2 : ℝ) ^ (-(ℓ : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)) = 0 ∧
      (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) = 0) ∧
    (∀ {η : ℝ}, (2 : ℝ) ^ (-(ℓ : ℤ)) < η → η < 1 / 3 →
      η < max (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) ∧
      (2 : ℝ) ^ (-(ℓ : ℤ)) - η ≠ 0 ∧
      (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η ≠ 0 ∧
      1 - (2 : ℝ) ^ ℓ * η ≠ 0 ∧
      uSeq ℓ η ≤ 0 ∧
      vSeq ℓ η ≤ 0 ∧
      4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) < 0 ∧
      ¬ (densityExponentEta η ≤ 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)))) := by
  have hpow_le : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ 1 / 4 := by
    rw [zpow_neg, zpow_natCast]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ one_le_two hℓ
    calc ((2 : ℝ) ^ ℓ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  have hlt_third : (2 : ℝ) ^ (-(ℓ : ℤ)) < 1 / 3 := by linarith
  have hmin : min (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) = (2 : ℝ) ^ (-(ℓ : ℤ)) :=
    min_eq_right hlt_third.le
  have hmax : max (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) = 1 / 3 :=
    max_eq_left hlt_third.le
  have hpow_prev : (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ℓ), pow_succ']
    rw [h2]
    field_simp
  refine ⟨by linarith, ⟨by linarith, sub_self _, by linarith⟩, fun {η} hlo hhi ↦ ?_⟩
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have h1_neg : 1 - (2 : ℝ) ^ ℓ * η < 0 := by
    have hgt1 : 1 < (2 : ℝ) ^ ℓ * η := by
      have h1 : (1 : ℝ) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2l_pos.ne']
      rw [h1]
      exact mul_lt_mul_of_pos_left hlo h2l_pos
    linarith
  have hu_nonpos : uSeq ℓ η ≤ 0 := by
    rw [uSeq_def]
    exact div_nonpos_of_nonneg_of_nonpos (lindelofMu_nonneg _) (by linarith)
  have hv_nonpos : vSeq ℓ η ≤ 0 := by
    rw [vSeq_def, uSeq_def]
    exact div_nonpos_of_nonneg_of_nonpos (lindelofMu_nonneg _) (by linarith)
  have hbd_neg : 4 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by positivity) h1_neg)
  refine ⟨by linarith, by linarith, by linarith, h1_neg.ne, hu_nonpos, hv_nonpos, hbd_neg, ?_⟩
  have hB_nn := densityExponentEta_nonneg η
  linarith

/-! ### Erratum 2: Missing Brace in `\eqref{eq:3.4}`
(`N^{1/2^{ℓ - 1}} - 2η` vs. `N^{1/2^{ℓ - 1} - 2η}`) -/

/-- Corrected equivalence for `\eqref{eq:3.4}` (line 401): for `T > 1`, `N > 0`, `ℓ ≥ 1`,
`η < 2 ^ (-ℓ)`, and `C > 0`, raising `N ≥ C * T ^ (vSeq ℓ η + ε)` to the positive exponent
`d = 2 ^ (-(ℓ - 1)) - 2η` yields
`N ^ (2 ^ (-(ℓ - 1)) - 2η) ≥ C ^ (2 ^ (-(ℓ - 1)) - 2η) * T ^ (μ(α_{ℓ - 1}) + ε * d)`. -/
public theorem erratum2_eq34_corrected_equiv {T N C η ε : ℝ} {ℓ : ℕ}
    (hT : 1 < T) (hN : 0 < N) (hC : 0 < C) (hℓ : 1 ≤ ℓ)
    (hη : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    let d : ℝ := (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η
    C * T ^ (vSeq ℓ η + ε) ≤ N ↔
      C ^ d * T ^ (lindelofMu (alphaSeq (ℓ - 1)) + ε * d) ≤ N ^ d := by
  intro d
  have hpow : (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
    rw [h2]
    field_simp
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hexp : (vSeq ℓ η + ε) * d = lindelofMu (alphaSeq (ℓ - 1)) + ε * d := by
    rw [vSeq_def, uSeq_def]
    dsimp only [d]
    have hcancel : lindelofMu (alphaSeq (ℓ - 1)) / ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) *
        ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) = lindelofMu (alphaSeq (ℓ - 1)) :=
      div_mul_cancel₀ _ hd_pos.ne'
    calc (lindelofMu (alphaSeq (ℓ - 1)) / ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) + ε) *
            ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η)
        = lindelofMu (alphaSeq (ℓ - 1)) / ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) *
            ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) +
          ε * ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) := by ring
      _ = lindelofMu (alphaSeq (ℓ - 1)) + ε * ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) - 2 * η) := by
          rw [hcancel]
  have hTpos : 0 < T := by linarith
  have hLHS_eq : (C * T ^ (vSeq ℓ η + ε)) ^ d =
      C ^ d * T ^ (lindelofMu (alphaSeq (ℓ - 1)) + ε * d) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hTpos.le _), ← Real.rpow_mul hTpos.le, hexp]
  rw [← hLHS_eq]
  exact ⟨fun h ↦ Real.rpow_le_rpow (by positivity) h hd_pos.le, fun h ↦ by
    have h1 := Real.rpow_le_rpow (by positivity) h (inv_nonneg.mpr hd_pos.le)
    rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul hN.le,
      mul_inv_cancel₀ hd_pos.ne', Real.rpow_one, Real.rpow_one] at h1⟩

/-- Unconditional standing-hypothesis refutation of the literal unbraced display `\eqref{eq:3.4}`
(line 401): at `ℓ = 2` (`ℓ ≥ 1`), `η = 1 / 16` (`0 < η < min(1/3, 2^{-2})`), `ε = 1 / 4 > 0`, and
`N(T) = T ^ (v_2(1/16) + 1/4)`, every `T ≥ 2` satisfies Lemma 1's range `1 ≤ N(T) ≤ T` and the
left-hand condition `T ^ (v_2(η) + ε) ≤ N(T)` unconditionally (via `μ(1/2) ≤ 1/6`), yet there exists
no constant `c > 0` such that `c * T ^ (μ(α_1) + ε) ≤ N(T) ^ (2^{-(2 - 1)}) - 2η` for all `T ≥ 2`.
-/
public theorem erratum2_eq34_unconditional_counterexample :
    let ℓ : ℕ := 2
    let η : ℝ := 1 / 16
    let ε : ℝ := 1 / 4
    let N : ℝ → ℝ := fun T ↦ T ^ (vSeq ℓ η + ε)
    1 ≤ ℓ ∧ 0 < η ∧ η < min (1 / 3 : ℝ) ((2 : ℝ) ^ (-(ℓ : ℤ))) ∧ 0 < ε ∧
    (∀ T : ℝ, 2 ≤ T → 1 ≤ N T ∧ N T ≤ T ∧ T ^ (vSeq ℓ η + ε) ≤ N T) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 2 ≤ T →
        c * T ^ (lindelofMu (alphaSeq (ℓ - 1)) + ε) ≤
          N T ^ ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ))) - 2 * η) := by
  intro ℓ η ε N
  set μ₀ : ℝ := lindelofMu (1 / 2)
  have hμ_nn : 0 ≤ μ₀ := lindelofMu_nonneg (1 / 2)
  have hμ_hi : μ₀ ≤ 1 / 6 := lindelofMu_half_le_sixth
  have hα1 : alphaSeq (ℓ - 1) = 1 / 2 := alphaSeq_one
  have hv_eq : vSeq ℓ η = (8 / 3 : ℝ) * μ₀ := by
    rw [vSeq_def, uSeq_def, hα1]
    dsimp only [ℓ, η, μ₀]
    norm_num
    ring
  have hexp_bounds : 0 ≤ vSeq ℓ η + ε ∧ vSeq ℓ η + ε ≤ 1 := by
    rw [hv_eq]
    dsimp only [ε]
    exact ⟨by linarith, by linarith⟩
  refine ⟨by decide, by norm_num, by norm_num [ℓ, η], by norm_num, fun T hT ↦ ?_, ?_⟩
  · refine ⟨Real.one_le_rpow (by linarith) hexp_bounds.1, ?_, le_rfl⟩
    calc N T = T ^ (vSeq ℓ η + ε) := rfl
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_bounds.2
      _ = T := Real.rpow_one T
  · rintro ⟨c, hc, hbd⟩
    set T : ℝ := max 2 ((1 / c) ^ (72 / 5 : ℝ))
    have hT2 : 2 ≤ T := le_max_left _ _
    have hT_pos : 0 < T := by linarith
    have hT_ge1 : 1 ≤ T := by linarith
    have h1 : (1 / c) ≤ T ^ (5 / 72 : ℝ) := by
      have hle : (1 / c) ^ (72 / 5 : ℝ) ≤ T := le_max_right _ _
      have hr := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 5 / 72)
      rwa [← Real.rpow_mul (by positivity), show (72 / 5 : ℝ) * (5 / 72) = 1 by norm_num,
        Real.rpow_one] at hr
    have hcT : 1 ≤ c * T ^ (5 / 72 : ℝ) := by rwa [div_le_iff₀ hc, mul_comm] at h1
    have hlow : T ^ (μ₀ + 13 / 72 : ℝ) ≤ c * T ^ (lindelofMu (alphaSeq (ℓ - 1)) + ε) := by
      rw [hα1]
      dsimp only [μ₀, ε]
      calc T ^ (μ₀ + 13 / 72 : ℝ)
          ≤ (c * T ^ (5 / 72 : ℝ)) * T ^ (μ₀ + 13 / 72 : ℝ) :=
            le_mul_of_one_le_left (by positivity) hcT
        _ = c * (T ^ (5 / 72 : ℝ) * T ^ (μ₀ + 13 / 72 : ℝ)) := by ring
        _ = c * T ^ (μ₀ + 1 / 4 : ℝ) := by
            rw [← Real.rpow_add hT_pos]; congr 2; ring
    have hup : N T ^ ((2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ))) - 2 * η < T ^ (μ₀ + 13 / 72 : ℝ) := by
      have hp : (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) = 1 / 2 := by norm_num [ℓ]
      rw [hp]
      have hNT : N T ^ (1 / 2 : ℝ) ≤ T ^ (μ₀ + 13 / 72 : ℝ) := by
        dsimp only [N]
        rw [← Real.rpow_mul hT_pos.le, hv_eq]
        refine Real.rpow_le_rpow_of_exponent_le hT_ge1 ?_
        dsimp only [ε]
        linarith
      dsimp only [η]
      linarith
    exact (hlow.trans (hbd T hT2)).not_gt hup

/-! ### Erratum 3: `\eqref{eq:3.18}`–`\eqref{eq:3.19}` vs. Theorem 2 on `(1/5, 1/3)` -/

/-- On `(1 / 5, 1 / 2)`, the second branch `3 / (2 * (1 - 2 * η))` of Pintz's `\eqref{eq:3.18}`
strictly exceeds `2 / (1 - η)` (Theorem 2, `\label{th:2}`, line 341); in particular at `η = 1 / 4`,
`max (2 / (1 - 1 / 4)) (3 / (2 * (1 - 2 * (1 / 4)))) = 3 > 8 / 3 = 2 / (1 - 1 / 4)`. -/
public theorem erratum3_eq318_exceeds_on_fifth_to_third :
    (∀ {η : ℝ}, 1 / 5 < η → η < 1 / 2 →
      2 / (1 - η) < 3 / (2 * (1 - 2 * η))) ∧
    max (2 / (1 - (1 / 4 : ℝ))) (3 / (2 * (1 - 2 * (1 / 4 : ℝ)))) = 3 ∧
    (2 / (1 - (1 / 4 : ℝ)) : ℝ) = 8 / 3 := by
  refine ⟨fun {η} hlo hhi ↦ ?_, by norm_num, by norm_num⟩
  have h1 : 0 < 1 - η := by linarith
  have h2 : 0 < 2 * (1 - 2 * η) := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  linarith

end Papers.arxiv_2310_04544
