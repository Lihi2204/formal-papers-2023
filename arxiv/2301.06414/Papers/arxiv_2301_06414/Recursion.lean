module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recursive Induction Bound and Asymptotic Exponent Accounting (Section 3.3)

Formalizes the inductive recurrence bound, critical exponent selection, and asymptotic
degree/constant existence from Section 3.3 ("Conclusion") of Conrad Crowley and Marco Vitturi,
*A conditional bound on sphere tangencies in all dimensions* (`arXiv:2301.06414`). Section 3.3
errata counterexamples and repaired intermediate bounds are formalized in
`Papers.arxiv_2301_06414.RecursionErrata`.

## Main declarations

* `Papers.arxiv_2301_06414.iterated_recurrence_sum_bound`: exact `k`-step unfolding of a linear
  multiplicative-additive recurrence `Θ M ≤ A * Θ (α * M) + R₀ * M + R₁` with geometric sums.
* `Papers.arxiv_2301_06414.iterated_recurrence_bound`: `k`-step recurrence bound replacing the
  geometric sums by `(A * α) ^ k` and `A ^ k` when `2 ≤ A * α` and `2 ≤ A`.
* `Papers.arxiv_2301_06414.exists_critical_exponent_k`: existence of the critical exponent
  `k : ℕ` satisfying `α ^ (k + 1) * N < B ≤ α ^ k * N` for `0 < α < 1` and `0 < B ≤ N`.
* `Papers.arxiv_2301_06414.asymptotic_bound_of_recurrence`: derivation of the bound
  `Θ N ≤ K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` for any degree `D` meeting the threshold
  inequalities when `1 ≤ B ≤ N`.
* `Papers.arxiv_2301_06414.exists_even_degree_and_const_of_recurrence`: existence of an even
  degree `D ≥ 2` and constant `K > 0` satisfying all threshold inequalities and the uniform
  asymptotic bound over all `1 ≤ B ≤ N` and functions `Θ` satisfying the quadratic trivial bound
  and one-step recurrence.
* `Papers.arxiv_2301_06414.zero_le_asymptotic_rhs`: nonnegativity of the asymptotic right-hand
  side `K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` for `0 < B ≤ N` and `0 < K`.

## Source correspondence

* `sphere_tangencies.tex`, Section 3.3 ("Conclusion", lines
  252–278):
  - Equation `\eqref{eq:recursion_end}`: `Papers.arxiv_2301_06414.iterated_recurrence_sum_bound`,
    `Papers.arxiv_2301_06414.iterated_recurrence_bound`.
  - Equation `\eqref{eq:critical_k}`: `Papers.arxiv_2301_06414.exists_critical_exponent_k`.
  - Lines 268–277: `Papers.arxiv_2301_06414.asymptotic_bound_of_recurrence`,
    `Papers.arxiv_2301_06414.exists_even_degree_and_const_of_recurrence`,
    `Papers.arxiv_2301_06414.zero_le_asymptotic_rhs`.
-/

public section

namespace Papers.arxiv_2301_06414

private lemma sum_range_pow_le_pow {r : ℝ} (hr : 2 ≤ r) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hrk : 0 ≤ r ^ k := pow_nonneg (by linarith) k
    nlinarith

/-- Unfolds a one-step multiplicative-additive recurrence `k` times into the `k`-th iterate plus
geometric sums in `A * α` and `A`. -/
theorem iterated_recurrence_sum_bound {Θ : ℝ → ℝ} {A α R₀ R₁ : ℝ}
    (hA : 0 ≤ A) (hα : 0 ≤ α)
    (hΘ : ∀ M : ℝ, 0 ≤ M → Θ M ≤ A * Θ (α * M) + R₀ * M + R₁)
    (k : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    Θ N ≤ A ^ k * Θ (α ^ k * N) + R₀ * N * (∑ j ∈ Finset.range k, (A * α) ^ j) +
      R₁ * (∑ j ∈ Finset.range k, A ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM : 0 ≤ α ^ k * N := mul_nonneg (pow_nonneg hα k) hN
    have hstep := mul_le_mul_of_nonneg_left (hΘ (α ^ k * N) hM) (pow_nonneg hA k)
    have hpow : A ^ k * (A * Θ (α * (α ^ k * N)) + R₀ * (α ^ k * N) + R₁) =
        A ^ (k + 1) * Θ (α ^ (k + 1) * N) + R₀ * N * (A * α) ^ k + R₁ * A ^ k := by
      rw [mul_pow, pow_succ A k, pow_succ' α k, mul_assoc α (α ^ k) N]
      ring
    rw [hpow] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Iterated `k`-step recurrence bound replacing the finite geometric sums by `(A * α) ^ k` and
`A ^ k` under `2 ≤ A * α` and `2 ≤ A`. -/
theorem iterated_recurrence_bound {Θ : ℝ → ℝ} {A α R₀ R₁ : ℝ}
    (hA : 0 ≤ A) (hα : 0 ≤ α) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    (hAα : 2 ≤ A * α) (hA2 : 2 ≤ A)
    (hΘ : ∀ M : ℝ, 0 ≤ M → Θ M ≤ A * Θ (α * M) + R₀ * M + R₁)
    (k : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    Θ N ≤ A ^ k * Θ (α ^ k * N) + R₀ * N * (A * α) ^ k + R₁ * A ^ k := by
  have hsum := iterated_recurrence_sum_bound hA hα hΘ k hN
  have h1 : R₀ * N * (∑ j ∈ Finset.range k, (A * α) ^ j) ≤ R₀ * N * (A * α) ^ k :=
    mul_le_mul_of_nonneg_left (sum_range_pow_le_pow hAα k) (mul_nonneg hR₀ hN)
  have h2 : R₁ * (∑ j ∈ Finset.range k, A ^ j) ≤ R₁ * A ^ k :=
    mul_le_mul_of_nonneg_left (sum_range_pow_le_pow hA2 k) hR₁
  linarith

/-- Existence of a critical exponent `k : ℕ` with `α ^ (k + 1) * N < B ≤ α ^ k * N` for any
contraction factor `0 < α < 1` and `0 < B ≤ N`. -/
theorem exists_critical_exponent_k {α B N : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) (hB_pos : 0 < B) (hBN : B ≤ N) :
    ∃ k : ℕ, α ^ (k + 1) * N < B ∧ B ≤ α ^ k * N := by
  classical
  have hm_ex : ∃ m : ℕ, α ^ m * N < B := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ α ^ m * N) Filter.atTop (nhds (0 * N)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt).mul_const N
    rw [zero_mul] at ht
    exact (ht.eventually (Iio_mem_nhds hB_pos)).exists
  let m := Nat.find hm_ex
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hlt : α ^ 0 * N < B := by
      have hm_spec : α ^ m * N < B := Nat.find_spec hm_ex
      rwa [hm0] at hm_spec
    simp only [pow_zero, one_mul] at hlt
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  refine ⟨k, ?_, ?_⟩
  · have hm_spec : α ^ m * N < B := Nat.find_spec hm_ex
    rwa [hk] at hm_spec
  · have hlt : k < m := by omega
    exact not_lt.mp (Nat.find_min hm_ex hlt)

private lemma two_le_natCast_pow {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    (2 : ℝ) ≤ (D : ℝ) ^ m := by
  have h1 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2 : (D : ℝ) ^ 1 ≤ (D : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_cast; omega) hm
  rw [pow_one] at h2
  exact h1.trans h2

private lemma rpow_inv_nat_of_mul_zpow {C₃ : ℝ} {D n : ℕ} (hC₃ : 0 < C₃) (hD : 0 < (D : ℝ))
    (hn : (n : ℝ) ≠ 0) :
    (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ ((1 : ℝ) / (n : ℝ)) =
      C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹ := by
  rw [← Real.rpow_intCast (D : ℝ) (-(n : ℤ)), Int.cast_neg, Int.cast_natCast]
  rw [Real.mul_rpow hC₃.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hD.le]
  have hexp : -(n : ℝ) * ((1 : ℝ) / (n : ℝ)) = -1 := by
    field_simp [hn]
  rw [hexp, Real.rpow_neg_one]

private lemma critical_rpow_inv_nat_le {n D k : ℕ} {C₃ B N : ℝ}
    (hn : 1 ≤ n) (hD : 0 < (D : ℝ)) (hC₃ : 0 < C₃) (hB : 0 < B) (hN : 0 < N)
    (hk₁ : (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (k + 1) * N < B) :
    ((C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ ((1 : ℝ) / (n : ℝ))) ^ k ≤
      C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ (-((1 : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set α : ℝ := C₃ * (D : ℝ) ^ (-(n : ℤ))
  have hα_pos : 0 < α := by positivity
  set p : ℝ := α ^ ((1 : ℝ) / (n : ℝ))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hα_pos _
  have hp_eq : p = C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹ :=
    rpow_inv_nat_of_mul_zpow hC₃ hD hn_ne
  have hp_inv : p⁻¹ = C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) := by
    rw [hp_eq, mul_inv, inv_inv, ← Real.rpow_neg hC₃.le, neg_div]
  have hlt : α ^ (k + 1) ≤ B / N := ((lt_div_iff₀ hN).mpr hk₁).le
  have hpow_le : (α ^ (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) ≤ (B / N) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hα_pos.le _) hlt (by positivity)
  have hlhs : (α ^ (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) = p * p ^ k := by
    rw [← Real.rpow_natCast α (k + 1), ← Real.rpow_mul hα_pos.le, mul_comm ((k + 1 : ℕ) : ℝ),
      Real.rpow_mul hα_pos.le, Real.rpow_natCast, pow_succ']
  have hrhs : (B / N) ^ ((1 : ℝ) / (n : ℝ)) =
      B ^ ((1 : ℝ) / (n : ℝ)) * N ^ (-((1 : ℝ) / (n : ℝ))) := by
    rw [Real.div_rpow hB.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le]
  rw [hlhs, hrhs] at hpow_le
  calc
    p ^ k = p⁻¹ * (p * p ^ k) := by field_simp [hp_pos.ne']
    _ ≤ p⁻¹ * (B ^ ((1 : ℝ) / (n : ℝ)) * N ^ (-((1 : ℝ) / (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hp_pos.le)
    _ = C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ (-((1 : ℝ) / (n : ℝ))) := by
      rw [hp_inv]
      ring

private lemma rpow_neg_of_mul_zpow {C₃ ε : ℝ} {D n : ℕ} (hC₃ : 0 < C₃) (hD : 0 < (D : ℝ)) :
    (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (-ε) = C₃ ^ (-ε) * (D : ℝ) ^ ((n : ℝ) * ε) := by
  rw [← Real.rpow_intCast (D : ℝ) (-(n : ℤ)), Int.cast_neg, Int.cast_natCast]
  rw [Real.mul_rpow hC₃.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hD.le]
  congr 2
  ring

private lemma mul_rpow_inv_nat_sq {C₃ C₄ : ℝ} {D n : ℕ} (hC₃ : 0 < C₃) (hD : 0 < (D : ℝ))
    (hn : (n : ℝ) ≠ 0) :
    C₄ * (D : ℝ) ^ (2 * n - 1) * (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ 2 =
      (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ ((1 : ℝ) / (n : ℝ)) *
        (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) := by
  rw [rpow_inv_nat_of_mul_zpow hC₃ hD hn]
  have hC_exp : C₃ ^ ((1 : ℝ) / (n : ℝ)) * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) = C₃ ^ 2 := by
    rw [← Real.rpow_add hC₃]
    have hadd : (1 : ℝ) / (n : ℝ) + ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) = (2 : ℝ) := by ring
    rw [hadd, Real.rpow_two]
  have hD_exp : (D : ℝ) ^ (2 * n - 1) * ((D : ℝ) ^ (-(n : ℤ))) ^ 2 = (D : ℝ)⁻¹ := by
    rw [← zpow_natCast (D : ℝ) (2 * n - 1), ← zpow_natCast ((D : ℝ) ^ (-(n : ℤ))) 2, ← zpow_mul]
    rw [← zpow_add₀ hD.ne']
    have h1 : 1 ≤ 2 * n := by
      have : n ≠ 0 := Nat.cast_ne_zero.mp hn
      omega
    have hexp : ((2 * n - 1 : ℕ) : ℤ) + -(n : ℤ) * (2 : ℕ) = -1 := by omega
    rw [hexp, zpow_neg_one]
  calc
    C₄ * (D : ℝ) ^ (2 * n - 1) * (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ 2
        = C₄ * C₃ ^ 2 * ((D : ℝ) ^ (2 * n - 1) * ((D : ℝ) ^ (-(n : ℤ))) ^ 2) := by ring
    _ = C₄ * C₃ ^ 2 * (D : ℝ)⁻¹ := by rw [hD_exp]
    _ = (C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹) *
          (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) := by
        rw [← hC_exp]
        ring

/-- Given a degree `D ≥ 2` satisfying the threshold inequalities, any function `Θ` obeying the
quadratic trivial bound `0 ≤ Θ M ≤ M ^ 2` and the one-step recurrence on `[0, ∞)` satisfies
`Θ N ≤ K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` for all `1 ≤ B ≤ N`, with
`K = C₃ ^ (-1 / n) * D * (3 + D ^ 2)`. -/
theorem asymptotic_bound_of_recurrence {n D : ℕ} {ε C₃ C₄ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hD : 2 ≤ D)
    (hα_le : C₃ * (D : ℝ) ^ (-(n : ℤ)) ≤ 1 / 2)
    (hAα_ge : 2 ≤ C₃ * C₄ * (D : ℝ) ^ (n - 1))
    (hA_ge : 2 ≤ C₄ * (D : ℝ) ^ (2 * n - 1))
    (hD_eps : C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) ≤ C₃ ^ (-ε) * (D : ℝ) ^ ((n : ℝ) * ε))
    {B N : ℝ} (hB : 1 ≤ B) (hBN : B ≤ N)
    {Θ : ℝ → ℝ}
    (hΘ_triv : ∀ M : ℝ, 0 ≤ M → 0 ≤ Θ M ∧ Θ M ≤ M ^ 2)
    (hΘ_rec : ∀ M : ℝ, 0 ≤ M →
      Θ M ≤ (C₄ * (D : ℝ) ^ (2 * n - 1)) * Θ (C₃ * (D : ℝ) ^ (-(n : ℤ)) * M) +
        2 * B * M + (D : ℝ) ^ 2) :
    Θ N ≤ (C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * (3 + (D : ℝ) ^ 2)) *
      B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC₃_pos : 0 < C₃ := zero_lt_one.trans_le hC₃
  have hC₄_pos : 0 < C₄ := zero_lt_one.trans_le hC₄
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hN_pos : 0 < N := hB_pos.trans_le hBN
  set A : ℝ := C₄ * (D : ℝ) ^ (2 * n - 1)
  set α : ℝ := C₃ * (D : ℝ) ^ (-(n : ℤ))
  have hA_pos : 0 < A := by positivity
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by linarith
  have hAα_eq : A * α = C₃ * C₄ * (D : ℝ) ^ (n - 1) := by
    have hD_pow : (D : ℝ) ^ (2 * n - 1) * (D : ℝ) ^ (-(n : ℤ)) = (D : ℝ) ^ (n - 1) := by
      rw [← zpow_natCast (D : ℝ) (2 * n - 1), ← zpow_add₀ hD_pos.ne']
      have hexp : ((2 * n - 1 : ℕ) : ℤ) + -(n : ℤ) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    calc
      A * α = C₃ * C₄ * ((D : ℝ) ^ (2 * n - 1) * (D : ℝ) ^ (-(n : ℤ))) := by ring
      _ = C₃ * C₄ * (D : ℝ) ^ (n - 1) := by rw [hD_pow]
  obtain ⟨k, hk₁, hk₂⟩ := exists_critical_exponent_k hα_pos hα_lt hB_pos hBN
  have hrec := iterated_recurrence_bound hA_pos.le hα_pos.le (by positivity) (by positivity)
    (hAα_eq ▸ hAα_ge) hA_ge hΘ_rec k hN_pos.le
  set p : ℝ := α ^ ((1 : ℝ) / (n : ℝ))
  set γ : ℝ := C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hα_pos _
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_α_neg : γ ≤ α ^ (-ε) := by
    simpa only [α, rpow_neg_of_mul_zpow hC₃_pos hD_pos] using hD_eps
  have hγk_le : γ ^ k ≤ B ^ (-ε) * N ^ ε := by
    have h1 : γ ^ k ≤ (α ^ (-ε)) ^ k := pow_le_pow_left₀ hγ_pos.le hγ_le_α_neg k
    have h2 : (α ^ (-ε)) ^ k = (α ^ k) ^ (-ε) := by
      rw [← Real.rpow_natCast (α ^ (-ε)) k, ← Real.rpow_natCast α k,
        ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul hα_pos.le, mul_comm (-ε) (k : ℝ)]
    have hBN_le : B / N ≤ α ^ k := (div_le_iff₀ hN_pos).mpr hk₂
    have h3 : (α ^ k) ^ (-ε) ≤ (B / N) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hB_pos hN_pos) hBN_le (neg_nonpos.mpr hε.le)
    have h4 : (B / N) ^ (-ε) = B ^ (-ε) * N ^ ε := by
      rw [Real.div_rpow hB_pos.le hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, neg_neg]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  have hpk_le :
      p ^ k ≤ C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ (-((1 : ℝ) / (n : ℝ))) :=
    critical_rpow_inv_nat_le (by omega) hD_pos hC₃_pos hB_pos hN_pos hk₁
  have hα_inv_le : (α⁻¹) ^ k ≤ N * B⁻¹ := by
    rw [inv_pow]
    have h1 : B * (α ^ k)⁻¹ ≤ N := by
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hα_pos k)]
      linarith [hk₂]
    exact (le_mul_inv_iff₀ hB_pos).mpr (by linarith [h1])
  have hAα2_eq : A * α ^ 2 = p * γ := mul_rpow_inv_nat_sq hC₃_pos hD_pos hn_ne
  have hAα_fact : A * α = α⁻¹ * (p * γ) := by
    rw [← hAα2_eq]
    field_simp [hα_pos.ne']
  have hA_fact : A = (α⁻¹) ^ 2 * (p * γ) := by
    rw [← hAα2_eq]
    field_simp [hα_pos.ne']
  have hB_comb : B ^ ((1 : ℝ) / (n : ℝ)) * B ^ (-ε) = B ^ ((1 : ℝ) / (n : ℝ) - ε) := by
    rw [← Real.rpow_add hB_pos, sub_eq_add_neg]
  have hN_comb :
      N ^ (-((1 : ℝ) / (n : ℝ))) * N ^ ε * N ^ 2 = N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
    rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1
    ring
  have hpk_γk :
      p ^ k * γ ^ k * N ^ 2 ≤
        C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
    have hmul := mul_le_mul hpk_le hγk_le (pow_nonneg hγ_pos.le k) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg N)
    calc
      p ^ k * γ ^ k * N ^ 2
          ≤ (C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
              N ^ (-((1 : ℝ) / (n : ℝ)))) * (B ^ (-ε) * N ^ ε) * N ^ 2 := hmul2
      _ = C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * (B ^ ((1 : ℝ) / (n : ℝ)) * B ^ (-ε)) *
            (N ^ (-((1 : ℝ) / (n : ℝ))) * N ^ ε * N ^ 2) := by ring
      _ = C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
            N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by rw [hB_comb, hN_comb]
  have hterm1 :
      A ^ k * Θ (α ^ k * N) ≤
        C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
    have htriv := (hΘ_triv (α ^ k * N) (by positivity)).2
    have hpow_eq : A ^ k * (α ^ k * N) ^ 2 = (A * α ^ 2) ^ k * N ^ 2 := by
      rw [mul_pow A (α ^ 2) k, mul_pow (α ^ k) N 2, ← pow_mul α 2 k, mul_comm 2 k, pow_mul α k 2]
      ring
    calc
      A ^ k * Θ (α ^ k * N) ≤ A ^ k * (α ^ k * N) ^ 2 :=
        mul_le_mul_of_nonneg_left htriv (pow_nonneg hA_pos.le k)
      _ = (A * α ^ 2) ^ k * N ^ 2 := hpow_eq
      _ = p ^ k * γ ^ k * N ^ 2 := by rw [hAα2_eq, mul_pow]
      _ ≤ _ := hpk_γk
  have hterm2 :
      2 * B * N * (A * α) ^ k ≤
        2 * C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
    have h1 : (α⁻¹) ^ k * (B * N) ≤ N ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hα_inv_le (mul_nonneg hB_pos.le hN_pos.le)
      calc
        (α⁻¹) ^ k * (B * N) ≤ N * B⁻¹ * (B * N) := hmul
        _ = N ^ 2 := by field_simp [hB_pos.ne']
    calc
      2 * B * N * (A * α) ^ k = 2 * ((α⁻¹) ^ k * (B * N)) * (p ^ k * γ ^ k) := by
        rw [hAα_fact, mul_pow, mul_pow]
        ring
      _ ≤ 2 * N ^ 2 * (p ^ k * γ ^ k) := by
        gcongr
      _ = 2 * (p ^ k * γ ^ k * N ^ 2) := by ring
      _ ≤ 2 * (C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
            N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε)) := by gcongr
      _ = _ := by ring
  have hterm3 :
      (D : ℝ) ^ 2 * A ^ k ≤
        C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
    have hBinv_le : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    have hsq : ((α⁻¹) ^ k) ^ 2 ≤ N ^ 2 := by
      have h1 : (α⁻¹) ^ k ≤ N * 1 := hα_inv_le.trans (mul_le_mul_of_nonneg_left hBinv_le hN_pos.le)
      rw [mul_one] at h1
      exact pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr hα_pos.le) k) h1 2
    calc
      (D : ℝ) ^ 2 * A ^ k = (D : ℝ) ^ 2 * ((α⁻¹) ^ k) ^ 2 * (p ^ k * γ ^ k) := by
        rw [hA_fact, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
        ring
      _ ≤ (D : ℝ) ^ 2 * N ^ 2 * (p ^ k * γ ^ k) := by gcongr
      _ = (D : ℝ) ^ 2 * (p ^ k * γ ^ k * N ^ 2) := by ring
      _ ≤ (D : ℝ) ^ 2 * (C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
            N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε)) := by gcongr
      _ = _ := by ring
  calc
    Θ N ≤ A ^ k * Θ (α ^ k * N) + 2 * B * N * (A * α) ^ k + (D : ℝ) ^ 2 * A ^ k := hrec
    _ ≤ C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) +
        2 * C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) +
        C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) ^ 3 * B ^ ((1 : ℝ) / (n : ℝ) - ε) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * (3 + (D : ℝ) ^ 2)) *
          B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by ring

/-- For any dimension `n ≥ 2`, `ε > 0`, and constants `C₃, C₄ ≥ 1`, there exist an even natural
number `D ≥ 2` and a positive constant `K` satisfying the required threshold inequalities and the
uniform bound `Θ N ≤ K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` for all `1 ≤ B ≤ N` and all
functions `Θ` satisfying the quadratic trivial bound and one-step recurrence. -/
theorem exists_even_degree_and_const_of_recurrence {n : ℕ} {ε C₃ C₄ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) :
    ∃ D : ℕ, 2 ≤ D ∧ Even D ∧ ∃ K : ℝ, 0 < K ∧
      C₃ * (D : ℝ) ^ (-(n : ℤ)) ≤ 1 / 2 ∧
      2 ≤ C₃ * C₄ * (D : ℝ) ^ (n - 1) ∧
      2 ≤ C₄ * (D : ℝ) ^ (2 * n - 1) ∧
      C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) ≤ C₃ ^ (-ε) * (D : ℝ) ^ ((n : ℝ) * ε) ∧
      ∀ (B N : ℝ), 1 ≤ B → B ≤ N → ∀ (Θ : ℝ → ℝ),
        (∀ M : ℝ, 0 ≤ M → 0 ≤ Θ M ∧ Θ M ≤ M ^ 2) →
        (∀ M : ℝ, 0 ≤ M →
          Θ M ≤ (C₄ * (D : ℝ) ^ (2 * n - 1)) * Θ (C₃ * (D : ℝ) ^ (-(n : ℤ)) * M) +
            2 * B * M + (D : ℝ) ^ 2) →
        Θ N ≤ K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC₃_pos : 0 < C₃ := zero_lt_one.trans_le hC₃
  have hC₄_pos : 0 < C₄ := zero_lt_one.trans_le hC₄
  set T : ℝ := C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε)
  have hT_pos : 0 < T := by positivity
  set R : ℝ := max (2 * C₃) (T ^ (((n : ℝ) * ε)⁻¹))
  let m : ℕ := max 1 (Nat.ceil R)
  let D : ℕ := 2 * m
  have hm_ge : 1 ≤ m := le_max_left 1 _
  have hD2 : 2 ≤ D := by omega
  have hDeven : Even D := even_two_mul m
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_le_m : R ≤ (m : ℝ) := by
    have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h2 : (Nat.ceil R : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    exact h1.trans h2
  have hm_le_D : (m : ℝ) ≤ (D : ℝ) := by
    have : m ≤ 2 * m := by omega
    exact Nat.cast_le.mpr this
  have hR_le_D : R ≤ (D : ℝ) := hR_le_m.trans hm_le_D
  have h2C₃_le_D : 2 * C₃ ≤ (D : ℝ) := (le_max_left _ _).trans hR_le_D
  have hα_le : C₃ * (D : ℝ) ^ (-(n : ℤ)) ≤ 1 / 2 := by
    have hD_le_pow : (D : ℝ) ≤ (D : ℝ) ^ n := by
      have : (D : ℝ) ^ 1 ≤ (D : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_cast; omega) (by omega)
      simpa using this
    have hDn_pos : 0 < (D : ℝ) ^ n := pow_pos hD_pos n
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ hDn_pos zero_lt_two]
    linarith
  have hAα_ge : 2 ≤ C₃ * C₄ * (D : ℝ) ^ (n - 1) := by
    have hD_le_pow : (2 : ℝ) ≤ (D : ℝ) ^ (n - 1) := two_le_natCast_pow hD2 (by omega)
    have hC_ge : 1 ≤ C₃ * C₄ := one_le_mul_of_one_le_of_one_le hC₃ hC₄
    nlinarith
  have hA_ge : 2 ≤ C₄ * (D : ℝ) ^ (2 * n - 1) := by
    have hD_le_pow : (2 : ℝ) ≤ (D : ℝ) ^ (2 * n - 1) := two_le_natCast_pow hD2 (by omega)
    nlinarith
  have hD_eps : C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) ≤ C₃ ^ (-ε) * (D : ℝ) ^ ((n : ℝ) * ε) := by
    have hnε_pos : 0 < (n : ℝ) * ε := mul_pos hn_pos hε
    have hT_le : T ≤ (D : ℝ) ^ ((n : ℝ) * ε) := by
      have h1 : T ^ (((n : ℝ) * ε)⁻¹) ≤ (D : ℝ) := (le_max_right _ _).trans hR_le_D
      exact (Real.rpow_inv_le_iff_of_pos hT_pos.le hD_pos.le hnε_pos).mp h1
    have hmul := mul_le_mul_of_nonneg_left hT_le (Real.rpow_nonneg hC₃_pos.le (-ε))
    have hC_eq : C₃ ^ (-ε) * T = C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      simp only [T]
      rw [← mul_assoc, mul_comm (C₃ ^ (-ε)) C₄, mul_assoc, ← Real.rpow_add hC₃_pos]
      congr 2
      ring
    rwa [hC_eq] at hmul
  set K : ℝ := C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * (3 + (D : ℝ) ^ 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨D, hD2, hDeven, K, hK_pos, hα_le, hAα_ge, hA_ge, hD_eps, ?_⟩
  intro B N hB hBN Θ hΘ_triv hΘ_rec
  exact asymptotic_bound_of_recurrence hn hε hC₃ hC₄ hD2 hα_le hAα_ge hA_ge hD_eps
    hB hBN hΘ_triv hΘ_rec

/-- Nonnegativity of the asymptotic right-hand side `K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)`
when `0 < B ≤ N` and `0 < K`. -/
theorem zero_le_asymptotic_rhs (n : ℕ) (ε : ℝ) {B N K : ℝ}
    (hB : 0 < B) (hBN : B ≤ N) (hK : 0 < K) :
    0 ≤ K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
  have hN : 0 < N := hB.trans_le hBN
  have h1 : 0 < B ^ ((1 : ℝ) / (n : ℝ) - ε) := Real.rpow_pos_of_pos hB _
  have h2 : 0 < N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := Real.rpow_pos_of_pos hN _
  exact (mul_pos (mul_pos hK h1) h2).le

end Papers.arxiv_2301_06414

end
