module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Coefficient Norms for Rank-`n` Factorized UCC Operators (Sections 2.2, 2.3 & 3.1)

This module analyzes the `2^(2n)` Pauli-string coefficients of a rank-`n` factorized UCC operator
from Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 172–177, 192, 222, 238).

## Main definitions

* `Papers.arxiv_2302_08679.uccPauliCoeff`: the `2^(2n)` complex coefficients
  `1 + (cos θ - 1) / 2^(2n-1)` (1 identity term), `(cos θ - 1) / 2^(2n-1)` (`2^(2n-1) - 1`
  non-identity `IZ` terms), and `i sin θ / 2^(2n-1)` (`2^(2n-1)` `XY` terms).
* `Papers.arxiv_2302_08679.uccPauliL1Norm`: the `ℓ₁`-norm `s_Pauli(n, θ) = ∑_x ‖α_x‖`.

## Main results

* `Papers.arxiv_2302_08679.uccPauliCoeff_l2_norm_sq`: Parseval identity `∑_x ‖α_x‖^2 = 1`.
* `Papers.arxiv_2302_08679.uccPauliL1Norm_eq`: exact closed form
  `s_Pauli(n, θ) = 1 + (1 - 2^(-(2n-2))) (1 - cos θ) + |sin θ|`.
* `Papers.arxiv_2302_08679.uccPauliL1Norm_double_pi_div_two_gt_two`: counterexample
  `s_Pauli(2, π / 2) = 11 / 4 > 2` disproving the `s = cos θ + sin θ ≤ 2` claim on
  `main.tex:192` (see `Papers/arxiv_2302_08679/README.md` `## Formalization Notes`).
* `Papers.arxiv_2302_08679.uccPauliL1Norm_le_two_of_abs_le_pi_div_four`: exact `≤ 2` region
  `|θ| ≤ π / 4` enabling one-step padded oblivious amplitude amplification for all `n ≥ 1`.
* `Papers.arxiv_2302_08679.uccPauliL1Norm_le_two_add_sqrt_two`: universal rank-independent
  upper bound `s_Pauli(n, θ) ≤ 2 + √2`.
-/

public section

namespace Papers.arxiv_2302_08679

/-- The `2^(2n)` complex coefficients of the rank-`n` UCC Pauli expansion (`main.tex:222, 238`),
indexed by `x : Fin (2 * n) → Bool` where `x 0 = false` labels the `IZ` sector (`x = 0` being the
identity string) and `x 0 = true` labels the `XY` sector. -/
noncomputable def uccPauliCoeff (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (x : Fin (2 * n) → Bool) : ℂ :=
  if x ⟨0, by omega⟩ = true then
    (Complex.I * Real.sin θ) / ((2 : ℂ) ^ (2 * n - 1))
  else if x = (fun _ ↦ false) then
    1 + ((Real.cos θ - 1 : ℝ) : ℂ) / ((2 : ℂ) ^ (2 * n - 1))
  else
    ((Real.cos θ - 1 : ℝ) : ℂ) / ((2 : ℂ) ^ (2 * n - 1))

/-- Exact `ℓ₁`-norm `s_Pauli(n, θ) = ∑_x ‖α_x‖` of the `2^(2n)`-term rank-`n` UCC Pauli
decomposition. -/
noncomputable def uccPauliL1Norm (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : ℝ :=
  ∑ x : Fin (2 * n) → Bool, ‖uccPauliCoeff n hn θ x‖

/-- Value of `uccPauliCoeff` on the all-zero (identity) index. -/
theorem uccPauliCoeff_zero (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    uccPauliCoeff n hn θ (fun _ ↦ false) =
      1 + ((Real.cos θ - 1 : ℝ) : ℂ) / ((2 : ℂ) ^ (2 * n - 1)) := by
  simp [uccPauliCoeff]

/-- Value of `uccPauliCoeff` on any `XY`-sector index (`x 0 = true`). -/
theorem uccPauliCoeff_of_head_true (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) {x : Fin (2 * n) → Bool}
    (hx : x ⟨0, by omega⟩ = true) :
    uccPauliCoeff n hn θ x = (Complex.I * Real.sin θ) / ((2 : ℂ) ^ (2 * n - 1)) := by
  simp [uccPauliCoeff, hx]

/-- Value of `uccPauliCoeff` on any non-identity `IZ`-sector index (`x 0 = false`, `x ≠ 0`). -/
theorem uccPauliCoeff_of_head_false_ne_zero (n : ℕ) (hn : 1 ≤ n) (θ : ℝ)
    {x : Fin (2 * n) → Bool} (hx : x ⟨0, by omega⟩ = false) (hne : x ≠ fun _ ↦ false) :
    uccPauliCoeff n hn θ x = ((Real.cos θ - 1 : ℝ) : ℂ) / ((2 : ℂ) ^ (2 * n - 1)) := by
  simp [uccPauliCoeff, hx, hne]

private theorem card_sector_true (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true).card =
      2 ^ (2 * n - 1) := by
  let e : {x : Fin (2 * n) → Bool // x ⟨0, by omega⟩ = true} ≃ (Fin (2 * n - 1) → Bool) :=
    { toFun := fun x i ↦ x.1 ⟨i.val + 1, by omega⟩
      invFun := fun f ↦ ⟨fun j ↦ if h : j.val = 0 then true else f ⟨j.val - 1, by omega⟩, by simp⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| funext fun j => by
        by_cases h0 : j.val = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj]; simpa using hx.symm
        · simp only [h0, ↓reduceDIte]
          have hj : (⟨j.val - 1 + 1, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by simp; omega)
          rw [hj]
      right_inv := fun f => funext fun i => by simp }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem card_sector_false_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦
        x ⟨0, by omega⟩ = false ∧ x ≠ fun _ ↦ false).card =
      2 ^ (2 * n - 1) - 1 := by
  have hfalse : (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = false).card =
      2 ^ (2 * n - 1) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n) → Bool)))
      (p := fun x ↦ x ⟨0, by omega⟩ = true)
    have hneg : (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ ¬x ⟨0, by omega⟩ = true) =
        Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = false := by
      ext x; simp
    rw [hneg, card_sector_true n hn, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htot
    have h2 : 2 ^ (2 * n) = 2 ^ (2 * n - 1) + 2 ^ (2 * n - 1) := by
      have hsub : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ, mul_two]
    omega
  have herase : (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦
      x ⟨0, by omega⟩ = false ∧ x ≠ fun _ ↦ false) =
      (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = false).erase
        (fun _ ↦ false) := by
    ext x; simp [and_comm]
  rw [herase, Finset.card_erase_of_mem (by simp), hfalse]

/-- **Parseval / `ℓ₂`-normalization identity**: the `2^(2n)` Pauli coefficients of a rank-`n` UCC
factor satisfy `∑_x ‖α_x‖^2 = 1` for every `n ≥ 1` and `θ : ℝ`. -/
theorem uccPauliCoeff_l2_norm_sq (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    ∑ x : Fin (2 * n) → Bool, ‖uccPauliCoeff n hn θ x‖ ^ 2 = 1 := by
  let M : ℝ := (2 : ℝ) ^ (2 * n - 1)
  have hMpos : 0 < M := by positivity
  have hsplit : ∑ x : Fin (2 * n) → Bool, ‖uccPauliCoeff n hn θ x‖ ^ 2 =
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true),
        ‖uccPauliCoeff n hn θ x‖ ^ 2) +
      (‖uccPauliCoeff n hn θ (fun _ ↦ false)‖ ^ 2 +
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦
            x ⟨0, by omega⟩ = false ∧ x ≠ fun _ ↦ false),
          ‖uccPauliCoeff n hn θ x‖ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true)]
    congr 1
    have hneg : (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ ¬x ⟨0, by omega⟩ = true) =
        Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = false := by
      ext x; simp
    rw [hneg, ← Finset.add_sum_erase _ _ (by simp : (fun _ : Fin (2 * n) ↦ false) ∈ _)]
    congr 2; ext x; simp [and_comm]
  rw [hsplit]
  have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true),
      ‖uccPauliCoeff n hn θ x‖ ^ 2 = (Real.sin θ / M) ^ 2 := by
    intro x hx
    have ht : x ⟨0, by omega⟩ = true := (Finset.mem_filter.mp hx).2
    simp only [uccPauliCoeff, ht, ↓reduceIte, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, norm_pow, Complex.norm_ofNat, Real.norm_eq_abs, M]
    rw [div_pow, sq_abs, div_pow]
  have h2 : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦
      x ⟨0, by omega⟩ = false ∧ x ≠ fun _ ↦ false),
      ‖uccPauliCoeff n hn θ x‖ ^ 2 = ((Real.cos θ - 1) / M) ^ 2 := by
    intro x hx
    obtain ⟨hf, hne⟩ := (Finset.mem_filter.mp hx).2
    simp only [uccPauliCoeff, hf, Bool.false_eq_true, ↓reduceIte, hne, norm_div,
      Complex.norm_real, norm_pow, Complex.norm_ofNat, Real.norm_eq_abs, M]
    rw [div_pow, sq_abs, div_pow]
  have h0 : ‖uccPauliCoeff n hn θ (fun _ ↦ false)‖ ^ 2 = (1 + (Real.cos θ - 1) / M) ^ 2 := by
    have hcast : uccPauliCoeff n hn θ (fun _ ↦ false) =
        ((1 + (Real.cos θ - 1) / M : ℝ) : ℂ) := by
      simp [uccPauliCoeff, M]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    card_sector_true n hn, card_sector_false_ne_zero n hn, h0, nsmul_eq_mul, nsmul_eq_mul]
  have hsub : ((2 ^ (2 * n - 1) - 1 : ℕ) : ℝ) = M - 1 := by
    have hge : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hMcast : ((2 ^ (2 * n - 1) : ℕ) : ℝ) = M := by simp [M]
  rw [hsub, hMcast]
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [ne_of_gt hMpos]
  nlinarith [hsc]

/-- **Exact `ℓ₁`-norm formula for the rank-`n` UCC Pauli decomposition**:
`s_Pauli(n, θ) = 1 + (1 - 2^(-(2n-2))) (1 - cos θ) + |sin θ|`. -/
theorem uccPauliL1Norm_eq (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    uccPauliL1Norm n hn θ =
      1 + (1 - (2 : ℝ)⁻¹ ^ (2 * n - 2)) * (1 - Real.cos θ) + |Real.sin θ| := by
  let M : ℝ := (2 : ℝ) ^ (2 * n - 1)
  have hMpos : 0 < M := by positivity
  have hMge2 : (2 : ℝ) ≤ M := by
    have h1 : 1 ≤ 2 * n - 1 := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
      _ ≤ (2 : ℝ) ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) h1
  have hsplit : uccPauliL1Norm n hn θ =
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true),
        ‖uccPauliCoeff n hn θ x‖) +
      (‖uccPauliCoeff n hn θ (fun _ ↦ false)‖ +
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦
            x ⟨0, by omega⟩ = false ∧ x ≠ fun _ ↦ false),
          ‖uccPauliCoeff n hn θ x‖) := by
    rw [uccPauliL1Norm, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true)]
    congr 1
    have hneg : (Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ ¬x ⟨0, by omega⟩ = true) =
        Finset.univ.filter fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = false := by
      ext x; simp
    rw [hneg, ← Finset.add_sum_erase _ _ (by simp : (fun _ : Fin (2 * n) ↦ false) ∈ _)]
    congr 2; ext x; simp [and_comm]
  rw [hsplit]
  have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦ x ⟨0, by omega⟩ = true),
      ‖uccPauliCoeff n hn θ x‖ = |Real.sin θ| / M := by
    intro x hx
    have ht : x ⟨0, by omega⟩ = true := (Finset.mem_filter.mp hx).2
    simp only [uccPauliCoeff, ht, ↓reduceIte, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, norm_pow, Complex.norm_ofNat, Real.norm_eq_abs, M]
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2 : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * n) → Bool ↦
      x ⟨0, by omega⟩ = false ∧ x ≠ fun _ ↦ false),
      ‖uccPauliCoeff n hn θ x‖ = (1 - Real.cos θ) / M := by
    intro x hx
    obtain ⟨hf, hne⟩ := (Finset.mem_filter.mp hx).2
    simp only [uccPauliCoeff, hf, Bool.false_eq_true, ↓reduceIte, hne, norm_div,
      Complex.norm_real, norm_pow, Complex.norm_ofNat, Real.norm_eq_abs, M]
    rw [abs_of_nonpos (by linarith)]; ring
  have h0 : ‖uccPauliCoeff n hn θ (fun _ ↦ false)‖ = 1 + (Real.cos θ - 1) / M := by
    have hcast : uccPauliCoeff n hn θ (fun _ ↦ false) =
        ((1 + (Real.cos θ - 1) / M : ℝ) : ℂ) := by
      simp [uccPauliCoeff, M]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ 1 + (Real.cos θ - 1) / M := by
      have hdiv : (Real.cos θ - 1) / M ≥ -1 := by
        rw [ge_iff_le, le_div_iff₀ hMpos]; linarith
      linarith
    exact abs_of_nonneg hnonneg
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    card_sector_true n hn, card_sector_false_ne_zero n hn, h0, nsmul_eq_mul, nsmul_eq_mul]
  have hsub : ((2 ^ (2 * n - 1) - 1 : ℕ) : ℝ) = M - 1 := by
    have hge : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hMcast : ((2 ^ (2 * n - 1) : ℕ) : ℝ) = M := by simp [M]
  have hM2 : M = 2 * (2 : ℝ) ^ (2 * n - 2) := by
    have : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    simp only [M, this, pow_succ']
  rw [hsub, hMcast, inv_pow, hM2]
  have h2pow : (2 : ℝ) ^ (2 * n - 2) ≠ 0 := by positivity
  field_simp [h2pow]
  ring

/-- **Counterexample to `s = cos θ + sin θ ≤ 2` (`main.tex:192`)**: for rank-2 UCCD (`n = 2`)
at `θ = π / 2`, the true Pauli `ℓ₁`-norm is `11 / 4 = 2.75 > 2`. -/
theorem uccPauliL1Norm_double_pi_div_two_gt_two :
    uccPauliL1Norm 2 (by omega) (Real.pi / 2) = 11 / 4 ∧
      2 < uccPauliL1Norm 2 (by omega) (Real.pi / 2) := by
  have h := uccPauliL1Norm_eq 2 (by omega) (Real.pi / 2)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  norm_num at h
  exact ⟨h, by linarith⟩

/-- For all `n ≥ 1` and `|θ| ≤ π / 4`, `s_Pauli(n, θ) ≤ 2`, enabling exact one-step padded
oblivious amplitude amplification. -/
theorem uccPauliL1Norm_le_two_of_abs_le_pi_div_four (n : ℕ) (hn : 1 ≤ n) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi / 4) : uccPauliL1Norm n hn θ ≤ 2 := by
  rw [uccPauliL1Norm_eq]
  have hpow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ (2 * n - 2) := by positivity
  have hcos_le : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hstep1 : (1 - (2 : ℝ)⁻¹ ^ (2 * n - 2)) * (1 - Real.cos θ) ≤ 1 - Real.cos θ := by
    nlinarith
  have habs_sin : |Real.sin θ| ≤ Real.cos θ := by
    have hθ_lo : -(Real.pi / 4) ≤ θ := (abs_le.mp hθ).1
    have hθ_hi : θ ≤ Real.pi / 4 := (abs_le.mp hθ).2
    have hsin_le : Real.sin |θ| ≤ Real.cos |θ| := by
      have h1 : Real.sin |θ| ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg θ, Real.pi_pos])
          (by linarith [Real.pi_pos]) hθ
      have h2 : Real.cos (Real.pi / 4) ≤ Real.cos |θ| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ
      rw [Real.sin_pi_div_four] at h1
      rw [Real.cos_pi_div_four] at h2
      linarith
    have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [Real.pi_pos]))]
      · rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos]
        have hneg : 0 ≤ Real.sin (-θ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hneg; linarith
    rw [hsin_abs, ← Real.cos_abs θ]
    exact hsin_le
  linarith

/-- Universal rank-independent upper bound `s_Pauli(n, θ) ≤ 2 + √2` for all `n ≥ 1` and
`θ : ℝ`. -/
theorem uccPauliL1Norm_le_two_add_sqrt_two (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    uccPauliL1Norm n hn θ ≤ 2 + Real.sqrt 2 := by
  rw [uccPauliL1Norm_eq]
  have hpow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ (2 * n - 2) := by positivity
  have hcos_le : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hstep1 : (1 - (2 : ℝ)⁻¹ ^ (2 * n - 2)) * (1 - Real.cos θ) ≤ 1 - Real.cos θ := by
    nlinarith
  have hcs : |Real.sin θ| - Real.cos θ ≤ Real.sqrt 2 := by
    have hsq : (|Real.sin θ| - Real.cos θ) ^ 2 ≤ 2 := by
      have h1 : (|Real.sin θ| + Real.cos θ) ^ 2 ≥ 0 := sq_nonneg _
      have hsc : |Real.sin θ| ^ 2 + Real.cos θ ^ 2 = 1 := by rw [sq_abs, Real.sin_sq_add_cos_sq]
      nlinarith
    have h2 : |Real.sin θ| - Real.cos θ ≤ |(|Real.sin θ| - Real.cos θ)| := le_abs_self _
    have h3 : |(|Real.sin θ| - Real.cos θ)| ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    linarith
  linarith

/-- Lower bound `1 ≤ s_Pauli(n, θ)` for all `n ≥ 1` and `θ : ℝ`. -/
theorem one_le_uccPauliL1Norm (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    1 ≤ uccPauliL1Norm n hn θ := by
  rw [uccPauliL1Norm_eq]
  have hpow_le : (2 : ℝ)⁻¹ ^ (2 * n - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcos_le : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hprod : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ (2 * n - 2)) * (1 - Real.cos θ) :=
    mul_nonneg (by linarith) hcos_le
  linarith [abs_nonneg (Real.sin θ)]

end Papers.arxiv_2302_08679
