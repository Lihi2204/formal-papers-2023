module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Michael Wilson, "Growth and decay of
   H\"older moduli", arXiv:2307.09525, https://arxiv.org/abs/2307.09525. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09525.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth and Decay of Hölder Moduli

This module formalizes the core interpolation estimates of James Michael Wilson, *Growth and decay
of Hölder moduli* (`arXiv:2307.09525`): scaling exponents of polynomially weighted Hölder moduli
for bounded functions, converting polynomial growth of the Hölder modulus into rapid spatial decay
for decaying functions, and the equivalence of the four wavelet/vaguelet decay-and-regularity
conditions `(I)`–`(IV)`.

## Main declarations

* `Papers.arxiv_2307_09525.holderModulus_rpow`: scaling the Hölder exponent `α` and growth
  exponent `M` by any `0 < ρ ≤ 1` for functions bounded by `1`.
* `Papers.arxiv_2307_09525.holderModulus_uniform_of_polyGrowth`: upgrading polynomially growing
  Hölder modulus and `(1 + |x|)^(-R)` decay to uniform Hölder continuity.
* `Papers.arxiv_2307_09525.holderModulus_decay_of_polyGrowth`: upgrading polynomially growing
  Hölder modulus and `(1 + |x|)^(-R)` decay to `(1 + min(|x|, |x'|))^(-R')` Hölder decay for
  every `0 ≤ R' < R`.
* `Papers.arxiv_2307_09525.conditionI_tfae`: equivalence of conditions `(I)`, `(II)`, `(III)`,
  and `(IV)` up to multiplicative constants.

## Source correspondence

* Lemma 1: `main.tex` (lines 122–136).
* Theorem 2: `main.tex`
  (lines 102–109, proof lines 141–179).
* Equivalence of conditions `(I)`–`(IV)`: `main.tex`
  (lines 183–215).

## Formalization Notes

* In the proof of Theorem 2 (`main.tex`, line 142), applying
  Lemma 1 replaces the leading constant `D_1` with `max(2, D_1)` (which is absorbed into `D_3`
  later in the proof); at line 170, `(1 + |x'|)^(-R')` is a minor typographical slip for
  `(1 + |x'|)^(-R)` before bounding by `(1 + |x|)^(-R')`. Both steps are formalized cleanly.
-/

public section

namespace Papers.arxiv_2307_09525

/-- **Exponent scaling for polynomially weighted Hölder moduli (Lemma 1).** If `‖f x‖ ≤ 1` and
`‖f x - f x'‖ ≤ A ‖x - x'‖^α (1 + max ‖x‖ ‖x'‖)^M`, then for every `0 < ρ ≤ 1`,
`‖f x - f x'‖ ≤ max 2 A ‖x - x'‖^(ρ α) (1 + max ‖x‖ ‖x'‖)^(ρ M)`. -/
theorem holderModulus_rpow {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {A α M ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {f : E → F} (hf_bound : ∀ x, ‖f x‖ ≤ 1)
    (hf_holder : ∀ x x', ‖f x - f x'‖ ≤ A * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M)
    (x x' : E) :
    ‖f x - f x'‖ ≤ max 2 A * ‖x - x'‖ ^ (ρ * α) * (1 + max ‖x‖ ‖x'‖) ^ (ρ * M) := by
  set B : ℝ := ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M
  have hbase_pos : 0 < 1 + max ‖x‖ ‖x'‖ := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hB_rpow :
      B ^ ρ = ‖x - x'‖ ^ (ρ * α) * (1 + max ‖x‖ ‖x'‖) ^ (ρ * M) := by
    dsimp [B]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hbase_pos.le _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hbase_pos.le,
      mul_comm α ρ, mul_comm M ρ]
  rw [mul_assoc, ← hB_rpow]
  rcases le_or_gt 1 B with hB1 | hB1
  · have h1 : (1 : ℝ) ≤ B ^ ρ := by
      simpa using Real.rpow_le_rpow zero_le_one hB1 hρ0.le
    have hdiff : ‖f x - f x'‖ ≤ 2 := by
      calc ‖f x - f x'‖ ≤ ‖f x‖ + ‖f x'‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hf_bound x) (hf_bound x')
        _ = 2 := by norm_num
    calc ‖f x - f x'‖ ≤ 2 * 1 := by linarith
      _ ≤ 2 * B ^ ρ := mul_le_mul_of_nonneg_left h1 zero_le_two
      _ ≤ max 2 A * B ^ ρ :=
          mul_le_mul_of_nonneg_right (le_max_left 2 A) (Real.rpow_nonneg hB_nonneg _)
  · have hB_le : B ≤ B ^ ρ := by
      rcases eq_or_lt_of_le hB_nonneg with hB0 | hBpos
      · rw [← hB0, Real.zero_rpow hρ0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hBpos hB1.le hρ1
    calc ‖f x - f x'‖ ≤ A * B := by simpa [B, mul_assoc] using hf_holder x x'
      _ ≤ A * B ^ ρ := mul_le_mul_of_nonneg_left hB_le hA
      _ ≤ max 2 A * B ^ ρ :=
          mul_le_mul_of_nonneg_right (le_max_right 2 A) (Real.rpow_nonneg hB_nonneg _)

/-- **Step 1 of Theorem 2**: if `‖f x‖ ≤ (1 + ‖x‖)^(-R)` (`R > 0`) and
`‖f x - f x'‖ ≤ D₁ ‖x - x'‖^α (1 + max ‖x‖ ‖x'‖)^M`, then `f` is uniformly `ρ`-Hölder continuous
with constants `D₃, ρ > 0` depending only on `D₁, α, R, M`. -/
theorem holderModulus_uniform_of_polyGrowth {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D₁ R α M : ℝ} (hD₁ : 0 < D₁) (hR : 0 < R) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ D₃ : ℝ, 0 < D₃ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ (f : E → F),
      (∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ (-R)) →
      (∀ x x', ‖f x - f x'‖ ≤ D₁ * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M) →
      ∀ x x', ‖f x - f x'‖ ≤ D₃ * ‖x - x'‖ ^ ρ := by
  let ρ₀ : ℝ := if M = 0 then 1 else min 1 (R / (2 * M))
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    split_ifs with hM0
    · exact zero_lt_one
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      exact lt_min zero_lt_one (by positivity)
  have hρ₀_le_one : ρ₀ ≤ 1 := by
    dsimp [ρ₀]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hρ₀M : ρ₀ * M ≤ R / 2 := by
    dsimp [ρ₀]
    split_ifs with hM0
    · subst hM0
      simp only [mul_zero]
      positivity
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      calc min 1 (R / (2 * M)) * M
          ≤ (R / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM
        _ = R / 2 := by field_simp
  let α₁ : ℝ := ρ₀ * α
  have hα₁ : 0 < α₁ := mul_pos hρ₀_pos hα
  let D₁' : ℝ := max 2 D₁
  have hD₁' : 0 < D₁' := lt_of_lt_of_le zero_lt_two (le_max_left 2 D₁)
  refine ⟨max 2 (D₁' * (2 : ℝ) ^ (R / 2)), by positivity, α₁ / 2, half_pos hα₁, ?_⟩
  intro f hf_decay hf_holder x x'
  suffices hordered : ∀ u v : E, ‖u‖ ≤ ‖v‖ →
      ‖f u - f v‖ ≤ max 2 (D₁' * (2 : ℝ) ^ (R / 2)) * ‖u - v‖ ^ (α₁ / 2) by
    rcases le_total ‖x‖ ‖x'‖ with hxx' | hx'x
    · exact hordered x x' hxx'
    · rw [norm_sub_rev (f x) (f x'), norm_sub_rev x x']
      exact hordered x' x hx'x
  intro u v huv
  have hf_bound : ∀ z : E, ‖f z‖ ≤ 1 := fun z ↦ by
    calc ‖f z‖ ≤ (1 + ‖z‖) ^ (-R) := hf_decay z
      _ ≤ (1 : ℝ) ^ (-R) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [norm_nonneg z]) (by linarith)
      _ = 1 := Real.one_rpow _
  have hstep1 : ‖f u - f v‖ ≤ D₁' * ‖u - v‖ ^ α₁ * (1 + ‖v‖) ^ (R / 2) := by
    have hscaled := holderModulus_rpow hD₁.le hρ₀_pos hρ₀_le_one hf_bound hf_holder u v
    rw [max_eq_right huv] at hscaled
    have hpow_le : (1 + ‖v‖) ^ (ρ₀ * M) ≤ (1 + ‖v‖) ^ (R / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hρ₀M
    calc ‖f u - f v‖
        ≤ D₁' * ‖u - v‖ ^ α₁ * (1 + ‖v‖) ^ (ρ₀ * M) := hscaled
      _ ≤ D₁' * ‖u - v‖ ^ α₁ * (1 + ‖v‖) ^ (R / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  rcases le_or_gt ((1 + ‖u‖) ^ (-R)) (‖u - v‖ ^ α₁) with hcase | hcase
  · have hu_pos : 0 < 1 + ‖u‖ := by positivity
    have h1 : (1 + ‖u‖) ^ (-R) ≤ (1 + ‖u‖) ^ (-R / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by linarith)
    have h2 : (1 + ‖u‖) ^ (-R / 2) ≤ ‖u - v‖ ^ (α₁ / 2) := by
      have hhalf :=
        Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hcase (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_mul (norm_nonneg _)] at hhalf
      convert hhalf using 2 <;> ring
    have hv_le : (1 + ‖v‖) ^ (-R) ≤ (1 + ‖u‖) ^ (-R) :=
      Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) (by linarith)
    calc ‖f u - f v‖ ≤ ‖f u‖ + ‖f v‖ := norm_sub_le _ _
      _ ≤ (1 + ‖u‖) ^ (-R) + (1 + ‖v‖) ^ (-R) := add_le_add (hf_decay u) (hf_decay v)
      _ ≤ 2 * (1 + ‖u‖) ^ (-R) := by linarith
      _ ≤ 2 * ‖u - v‖ ^ (α₁ / 2) := by linarith
      _ ≤ max 2 (D₁' * (2 : ℝ) ^ (R / 2)) * ‖u - v‖ ^ (α₁ / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hu_pos : 0 < 1 + ‖u‖ := by positivity
    have hpow_lt_one : ‖u - v‖ ^ α₁ ≤ 1 := by
      have hle1 : (1 + ‖u‖) ^ (-R) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by linarith [norm_nonneg u]) (by linarith)
      linarith
    have hdist_le_one : ‖u - v‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : (1 : ℝ) < ‖u - v‖ ^ α₁ := Real.one_lt_rpow hgt hα₁
      linarith
    have hv_bound : 1 + ‖v‖ ≤ 2 * (1 + ‖u‖) := by
      have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
        calc ‖v‖ = ‖u + (v - u)‖ := by simp
          _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
          _ = ‖u‖ + ‖u - v‖ := by rw [norm_sub_rev]
      linarith [norm_nonneg u]
    have hv_pow : (1 + ‖v‖) ^ (R / 2) ≤ (2 : ℝ) ^ (R / 2) * (1 + ‖u‖) ^ (R / 2) := by
      calc (1 + ‖v‖) ^ (R / 2)
          ≤ (2 * (1 + ‖u‖)) ^ (R / 2) :=
            Real.rpow_le_rpow (by positivity) hv_bound (by positivity)
        _ = (2 : ℝ) ^ (R / 2) * (1 + ‖u‖) ^ (R / 2) :=
            Real.mul_rpow zero_le_two hu_pos.le
    have hprod_le_one : ‖u - v‖ ^ (α₁ / 2) * (1 + ‖u‖) ^ (R / 2) ≤ 1 := by
      have hmul : ‖u - v‖ ^ α₁ * (1 + ‖u‖) ^ R ≤ 1 := by
        have h1 : ‖u - v‖ ^ α₁ * (1 + ‖u‖) ^ R ≤ (1 + ‖u‖) ^ (-R) * (1 + ‖u‖) ^ R :=
          mul_le_mul_of_nonneg_right hcase.le (Real.rpow_nonneg hu_pos.le _)
        rwa [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero] at h1
      have hhalf := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hu_pos.le _),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hu_pos.le, Real.one_rpow] at hhalf
      exact hhalf
    have hsplit : ‖u - v‖ ^ α₁ = ‖u - v‖ ^ (α₁ / 2) * ‖u - v‖ ^ (α₁ / 2) := by
      rw [← Real.rpow_add' (norm_nonneg _) (by positivity)]
      congr 1
      ring
    calc ‖f u - f v‖
        ≤ D₁' * ‖u - v‖ ^ α₁ * (1 + ‖v‖) ^ (R / 2) := hstep1
      _ ≤ D₁' * (‖u - v‖ ^ (α₁ / 2) * ‖u - v‖ ^ (α₁ / 2)) *
            ((2 : ℝ) ^ (R / 2) * (1 + ‖u‖) ^ (R / 2)) := by
          rw [hsplit]
          gcongr
      _ = D₁' * (2 : ℝ) ^ (R / 2) * ‖u - v‖ ^ (α₁ / 2) *
            (‖u - v‖ ^ (α₁ / 2) * (1 + ‖u‖) ^ (R / 2)) := by ring
      _ ≤ D₁' * (2 : ℝ) ^ (R / 2) * ‖u - v‖ ^ (α₁ / 2) * 1 := by
          gcongr
      _ = D₁' * (2 : ℝ) ^ (R / 2) * ‖u - v‖ ^ (α₁ / 2) := mul_one _
      _ ≤ max 2 (D₁' * (2 : ℝ) ^ (R / 2)) * ‖u - v‖ ^ (α₁ / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Theorem 2:** if `|f(x)| ≤ (1 + |x|)^(-R)` and
`|f(x) - f(x')| ≤ D₁ |x - x'|^α (1 + max(|x|, |x'|))^M` (`D₁, R, α > 0`, `M ≥ 0`), then for
every `0 ≤ R' < R` there exist `D₂, β > 0` depending only on `D₁, α, R, R', M` such that
`|f(x) - f(x')| ≤ D₂ |x - x'|^β (1 + min(|x|, |x'|))^(-R')`. -/
theorem holderModulus_decay_of_polyGrowth_normed {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D₁ R α M R' : ℝ} (hD₁ : 0 < D₁) (hR : 0 < R) (hα : 0 < α) (hM : 0 ≤ M)
    (hR'0 : 0 ≤ R') (hR'R : R' < R) :
    ∃ D₂ : ℝ, 0 < D₂ ∧ ∃ β : ℝ, 0 < β ∧ ∀ (f : E → F),
      (∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ (-R)) →
      (∀ x x', ‖f x - f x'‖ ≤ D₁ * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M) →
      ∀ x x', ‖f x - f x'‖ ≤ D₂ * ‖x - x'‖ ^ β * (1 + min ‖x‖ ‖x'‖) ^ (-R') := by
  obtain ⟨D₃, hD₃, ρ, hρ, hunif⟩ :=
    holderModulus_uniform_of_polyGrowth (E := E) (F := F) hD₁ hR hα hM
  let γ : ℝ := ρ * R' / R
  have hγ0 : 0 ≤ γ := by positivity
  have hγρ : γ < ρ := by
    dsimp [γ]
    rw [div_lt_iff₀ hR]
    exact mul_lt_mul_of_pos_left hR'R hρ
  let β : ℝ := ρ - γ
  have hβ : 0 < β := sub_pos.mpr hγρ
  let D₂ : ℝ := max 2 D₃
  have hD₂ : 0 < D₂ := lt_of_lt_of_le zero_lt_two (le_max_left 2 D₃)
  refine ⟨D₂, hD₂, β, hβ, ?_⟩
  intro f hf_decay hf_holder x x'
  have hunif_f := hunif f hf_decay hf_holder
  suffices hordered : ∀ u v : E, ‖u‖ ≤ ‖v‖ →
      ‖f u - f v‖ ≤ D₂ * ‖u - v‖ ^ β * (1 + min ‖u‖ ‖v‖) ^ (-R') by
    rcases le_total ‖x‖ ‖x'‖ with hxx' | hx'x
    · exact hordered x x' hxx'
    · rw [norm_sub_rev (f x) (f x'), norm_sub_rev x x', min_comm]
      exact hordered x' x hx'x
  intro u v huv
  rw [min_eq_left huv]
  have hu_pos : 0 < 1 + ‖u‖ := by positivity
  rcases le_or_gt ((1 + ‖u‖) ^ (-R)) (‖u - v‖ ^ ρ) with hcase | hcase
  · have hθ : 0 < 1 - R' / R := sub_pos.mpr ((div_lt_one hR).mpr hR'R)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hcase hθ.le
    rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_mul (norm_nonneg _)] at hpow
    have hexp1 : -R * (1 - R' / R) = -R + R' := by field_simp; ring
    have hexp2 : ρ * (1 - R' / R) = β := by dsimp [β, γ]; ring
    rw [hexp1, hexp2, Real.rpow_add hu_pos] at hpow
    have hu_bound : (1 + ‖u‖) ^ (-R) ≤ ‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R') := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hu_pos.le (-R'))
      calc (1 + ‖u‖) ^ (-R)
          = (1 + ‖u‖) ^ (-R) * ((1 + ‖u‖) ^ R' * (1 + ‖u‖) ^ (-R')) := by
            rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (1 + ‖u‖) ^ (-R) * (1 + ‖u‖) ^ R' * (1 + ‖u‖) ^ (-R') := by ring
        _ ≤ ‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R') := hmul
    have hv_bound : (1 + ‖v‖) ^ (-R) ≤ ‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R') :=
      (Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) (by linarith)).trans hu_bound
    calc ‖f u - f v‖ ≤ ‖f u‖ + ‖f v‖ := norm_sub_le _ _
      _ ≤ (1 + ‖u‖) ^ (-R) + (1 + ‖v‖) ^ (-R) := add_le_add (hf_decay u) (hf_decay v)
      _ ≤ 2 * (‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R')) := by linarith
      _ ≤ D₂ * ‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R') := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left 2 D₃) (by positivity)
  · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hcase.le
      (by positivity : 0 ≤ R' / R)
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hu_pos.le] at hpow
    have hexp1 : ρ * (R' / R) = γ := by dsimp [γ]; ring
    have hexp2 : -R * (R' / R) = -R' := by field_simp
    rw [hexp1, hexp2] at hpow
    have hβγ : β + γ ≠ 0 := by dsimp [β]; linarith
    have hsplit : ‖u - v‖ ^ ρ = ‖u - v‖ ^ β * ‖u - v‖ ^ γ := by
      rw [← Real.rpow_add' (norm_nonneg _) hβγ]
      congr 1
      dsimp [β]
      ring
    calc ‖f u - f v‖
        ≤ D₃ * ‖u - v‖ ^ ρ := hunif_f u v
      _ = D₃ * (‖u - v‖ ^ β * ‖u - v‖ ^ γ) := by rw [hsplit]
      _ ≤ D₃ * (‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R')) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (norm_nonneg _) _)) hD₃.le
      _ ≤ D₂ * ‖u - v‖ ^ β * (1 + ‖u‖) ^ (-R') := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 2 D₃) (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg hu_pos.le _)

/-- **Theorem 2** specialized to `f : ℝ^d → ℂ`. -/
theorem holderModulus_decay_of_polyGrowth {d : ℕ}
    {D₁ R α M R' : ℝ} (hD₁ : 0 < D₁) (hR : 0 < R) (hα : 0 < α) (hM : 0 ≤ M)
    (hR'0 : 0 ≤ R') (hR'R : R' < R) :
    ∃ D₂ : ℝ, 0 < D₂ ∧ ∃ β : ℝ, 0 < β ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ x, ‖f x‖ ≤ (1 + ‖x‖) ^ (-R)) →
      (∀ x x', ‖f x - f x'‖ ≤ D₁ * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M) →
      ∀ x x', ‖f x - f x'‖ ≤ D₂ * ‖x - x'‖ ^ β * (1 + min ‖x‖ ‖x'‖) ^ (-R') :=
  holderModulus_decay_of_polyGrowth_normed hD₁ hR hα hM hR'0 hR'R

/-- **Equivalence of Conditions `(I)`–`(IV)`** (`main.tex`, lines 183–215): up to multiplicative
constants, conditions `(I)`, `(II)`, `(III)`, and `(IV)` are mutually equivalent. -/
theorem conditionI_tfae (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    List.TFAE [HasConditionI d f, HasConditionII d f, HasConditionIII d f, HasConditionIV d f] := by
  tfae_have 4 → 3 := by
    intro h4
    obtain ⟨C, hC, ε, hε, α, hα, hdecay, hholder⟩ := hasConditionIV_iff.mp h4
    refine hasConditionIII_iff.mpr ⟨C, hC, ε, hε, α, hα, hdecay, fun x x' ↦ ?_⟩
    have hx : (1 + ‖x‖) ^ (-(d : ℝ) - ε - α) ≤ (1 + ‖x‖) ^ (-(d : ℝ) - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)
    have hx' : (1 + ‖x'‖) ^ (-(d : ℝ) - ε - α) ≤ (1 + ‖x'‖) ^ (-(d : ℝ) - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x']) (by linarith)
    calc ‖f x - f x'‖
        ≤ C * ‖x - x'‖ ^ α *
            ((1 + ‖x‖) ^ (-(d : ℝ) - ε - α) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε - α)) := hholder x x'
      _ ≤ C * ‖x - x'‖ ^ α *
            ((1 + ‖x‖) ^ (-(d : ℝ) - ε) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε)) := by
          gcongr
  tfae_have 3 → 2 := by
    intro h3
    obtain ⟨C, hC, ε, hε, α, hα, hdecay, hholder⟩ := hasConditionIII_iff.mp h3
    refine hasConditionII_iff.mpr ⟨2 * C, by positivity, ε, hε, α, hα, fun x ↦ ?_, fun x x' ↦ ?_⟩
    · calc ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε) := hdecay x
        _ ≤ 2 * C * (1 + ‖x‖) ^ (-(d : ℝ) - ε) := by
            gcongr; linarith
    · have hx : (1 + ‖x‖) ^ (-(d : ℝ) - ε) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [norm_nonneg x])
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hx' : (1 + ‖x'‖) ^ (-(d : ℝ) - ε) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [norm_nonneg x'])
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      calc ‖f x - f x'‖
          ≤ C * ‖x - x'‖ ^ α *
              ((1 + ‖x‖) ^ (-(d : ℝ) - ε) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε)) := hholder x x'
        _ ≤ C * ‖x - x'‖ ^ α * (1 + 1) := by gcongr
        _ = 2 * C * ‖x - x'‖ ^ α := by ring
  tfae_have 2 → 1 := by
    intro h2
    obtain ⟨C, hC, ε, hε, α, hα, hdecay, hholder⟩ := hasConditionII_iff.mp h2
    refine hasConditionI_iff.mpr ⟨C, hC, ε, hε, α, hα, 0, le_rfl, hdecay, fun x x' ↦ ?_⟩
    simpa using hholder x x'
  tfae_have 1 → 3 := by
    intro h1
    obtain ⟨C, hC, ε, hε, α, hα, M, hM, hdecay, hholder⟩ := hasConditionI_iff.mp h1
    have hR : 0 < (d : ℝ) + ε := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hR'0 : 0 ≤ (d : ℝ) + ε / 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hR'R : (d : ℝ) + ε / 2 < (d : ℝ) + ε := by linarith
    obtain ⟨D₂, hD₂, β, hβ, hmain⟩ :=
      holderModulus_decay_of_polyGrowth (d := d) one_pos hR hα hM hR'0 hR'R
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (C⁻¹ : ℝ) * f x
    have hg_decay : ∀ x, ‖g x‖ ≤ (1 + ‖x‖) ^ (-((d : ℝ) + ε)) := by
      intro x
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
      calc C⁻¹ * ‖f x‖ ≤ C⁻¹ * (C * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) := by gcongr; exact hdecay x
        _ = (1 + ‖x‖) ^ (-((d : ℝ) + ε)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
            congr 1; ring
    have hg_holder : ∀ x x', ‖g x - g x'‖ ≤ 1 * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M := by
      intro x x'
      have hsub : g x - g x' = (C⁻¹ : ℝ) * (f x - f x') := by dsimp [g]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
      calc C⁻¹ * ‖f x - f x'‖
          ≤ C⁻¹ * (C * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M) := by
            gcongr; exact hholder x x'
        _ = 1 * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC.ne']
    have hg_out := hmain g hg_decay hg_holder
    refine hasConditionIII_iff.mpr
      ⟨max C (C * D₂), by positivity, ε / 2, half_pos hε, β, hβ, fun x ↦ ?_, fun x x' ↦ ?_⟩
    · have hexp : (1 + ‖x‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖x‖) ^ (-(d : ℝ) - ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)
      calc ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε) := hdecay x
        _ ≤ max C (C * D₂) * (1 + ‖x‖) ^ (-(d : ℝ) - ε / 2) :=
            mul_le_mul (le_max_left _ _) hexp (Real.rpow_nonneg (by positivity) _) (by positivity)
    · have hf_eq : ‖f x - f x'‖ = C * ‖g x - g x'‖ := by
        have hsub : g x - g x' = (C⁻¹ : ℝ) * (f x - f x') := by dsimp [g]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC.le),
          ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
      have hmin_le :
          (1 + min ‖x‖ ‖x'‖) ^ (-((d : ℝ) + ε / 2)) ≤
            (1 + ‖x‖) ^ (-(d : ℝ) - ε / 2) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε / 2) := by
        rcases le_total ‖x‖ ‖x'‖ with hxx' | hx'x
        · rw [min_eq_left hxx']
          have heq : -((d : ℝ) + ε / 2) = -(d : ℝ) - ε / 2 := by ring
          rw [heq]
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x'‖) (-(d : ℝ) - ε / 2)]
        · rw [min_eq_right hx'x]
          have heq : -((d : ℝ) + ε / 2) = -(d : ℝ) - ε / 2 := by ring
          rw [heq]
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖) (-(d : ℝ) - ε / 2)]
      calc ‖f x - f x'‖ = C * ‖g x - g x'‖ := hf_eq
        _ ≤ C * (D₂ * ‖x - x'‖ ^ β * (1 + min ‖x‖ ‖x'‖) ^ (-((d : ℝ) + ε / 2))) := by
            gcongr; exact hg_out x x'
        _ = (C * D₂) * ‖x - x'‖ ^ β * (1 + min ‖x‖ ‖x'‖) ^ (-((d : ℝ) + ε / 2)) := by ring
        _ ≤ max C (C * D₂) * ‖x - x'‖ ^ β *
              ((1 + ‖x‖) ^ (-(d : ℝ) - ε / 2) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (norm_nonneg _) _)) hmin_le
              (Real.rpow_nonneg (by positivity) _) (by positivity)
  tfae_have 3 → 4 := by
    intro h3
    obtain ⟨C, hC, ε, hε, α, hα, hdecay, hholder⟩ := hasConditionIII_iff.mp h3
    let α' : ℝ := min α (ε / 2)
    have hα' : 0 < α' := lt_min hα (half_pos hε)
    refine hasConditionIV_iff.mpr ⟨C, hC, ε / 2, half_pos hε, α', hα', fun x ↦ ?_, fun x x' ↦ ?_⟩
    · have hexp : (1 + ‖x‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖x‖) ^ (-(d : ℝ) - ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)
      exact (hdecay x).trans (mul_le_mul_of_nonneg_left hexp hC.le)
    · have hexp1 : (1 + ‖x‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖x‖) ^ (-(d : ℝ) - ε / 2 - α') :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x])
          (by linarith [min_le_right α (ε / 2)])
      have hexp2 : (1 + ‖x'‖) ^ (-(d : ℝ) - ε) ≤ (1 + ‖x'‖) ^ (-(d : ℝ) - ε / 2 - α') :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x'])
          (by linarith [min_le_right α (ε / 2)])
      rcases le_or_gt ‖x - x'‖ 1 with hd1 | hd1
      · have hpow_le : ‖x - x'‖ ^ α ≤ ‖x - x'‖ ^ α' := by
          rcases eq_or_lt_of_le (norm_nonneg (x - x')) with hd0 | hdpos
          · rw [← hd0, Real.zero_rpow hα.ne', Real.zero_rpow hα'.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (min_le_left _ _)
        calc ‖f x - f x'‖
            ≤ C * ‖x - x'‖ ^ α *
                ((1 + ‖x‖) ^ (-(d : ℝ) - ε) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε)) := hholder x x'
          _ ≤ C * ‖x - x'‖ ^ α' *
                ((1 + ‖x‖) ^ (-(d : ℝ) - ε / 2 - α') + (1 + ‖x'‖) ^ (-(d : ℝ) - ε / 2 - α')) := by
              gcongr
      · have h1_le : (1 : ℝ) ≤ ‖x - x'‖ ^ α' := by
          simpa using Real.rpow_le_rpow zero_le_one hd1.le hα'.le
        calc ‖f x - f x'‖ ≤ ‖f x‖ + ‖f x'‖ := norm_sub_le _ _
          _ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - ε) + C * (1 + ‖x'‖) ^ (-(d : ℝ) - ε) :=
              add_le_add (hdecay x) (hdecay x')
          _ = C * 1 * ((1 + ‖x‖) ^ (-(d : ℝ) - ε) + (1 + ‖x'‖) ^ (-(d : ℝ) - ε)) := by ring
          _ ≤ C * ‖x - x'‖ ^ α' *
                ((1 + ‖x‖) ^ (-(d : ℝ) - ε / 2 - α') + (1 + ‖x'‖) ^ (-(d : ℝ) - ε / 2 - α')) := by
              gcongr
  tfae_finish

end Papers.arxiv_2307_09525
