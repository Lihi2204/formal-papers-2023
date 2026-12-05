module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_02525.MainTheorem

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module provides:

1. A non-degenerate intended-domain witness (`exists_nontrivial_main_theorem_witness`) showing that
   the hypotheses of `main_theorem_coprime` and `main_theorem_full` are jointly satisfiable on an
   explicit finite-field additive character kernel `K(m, n) = exp(2πi m n / c)` with `c = 3`,
   `M = N = 3`, and nonzero sequences `α, β` yielding `0 < ‖dyadicBilinearForm M N α β K‖`.
2. Four compiling counterexamples corresponding to the discrepancies documented in
   `README.md#formalization-notes`:
   - `erratum_fouvry_kowalski_michel_unilateral_even`: unilateral `n ≥ 1` vs bilateral `ℤ` summation
     for even test functions in `\label{Fouvry-Kowalski-Michel}` (line 125).
   - `erratum_main_noncoprime_row_vanishing`: vanishing of `coprimeRowNorm` across all iterated
     differences on kernels supported on rows sharing a factor with `c > 1` in `\label{thm:main}`
     (lines 74, 85–92).
   - `erratum_main_alpha_norm_exponent`: breakdown of the terminal `‖α‖₂^{-1/2^k}` exponent in
     `\label{thm:main}` (line 90) as `‖α‖₂` and `c` grow.
   - `erratum_trivial_bound_large_N`: breakdown of the Section 3 trivial bound (line 196) when
     `N / c → ∞`.

## Main declarations

- `Papers.arxiv_2312_02525.exists_nontrivial_main_theorem_witness`: non-degenerate intended-domain
  instantiation of `main_theorem_coprime` and `main_theorem_full`.
- `Papers.arxiv_2312_02525.erratum_fouvry_kowalski_michel_unilateral_even`: disproof of the
  unilateral formula in Lemma 2.1 for even smooth compactly supported test functions.
- `Papers.arxiv_2312_02525.erratum_main_noncoprime_row_vanishing`: disproof of Theorem 1.1 with
  coprime-restricted `‖K‖_{2,∞}` for general sequences `α` when `c > 1`.
- `Papers.arxiv_2312_02525.erratum_main_alpha_norm_exponent`: disproof of the terminal
  `‖α‖₂^{-1/2^k}` factor in Theorem 1.1.
- `Papers.arxiv_2312_02525.erratum_trivial_bound_large_N`: disproof of the Section 3 trivial
  bound without `N ≪ c`.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), `\label{Fouvry-Kowalski-Michel}`
  (line 125), `\label{eq:K-norm}` (line 74), `\label{thm:main}` (lines 85–93), and Section 3
  trivial bound (line 196).

## Formalization Notes

See `README.md#formalization-notes` for detailed mathematical explanations accompanying each
counterexample below.
-/

public section

open scoped ContDiff FourierTransform

namespace Papers.arxiv_2312_02525

/-! ### 1. Non-degenerate intended-domain witness -/

private noncomputable def addCharKernel3 (m n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / 3)

private lemma isBiperiodic_addCharKernel3 : IsBiperiodic 3 addCharKernel3 := by
  rw [isBiperiodic_iff]
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
  · simp only [addCharKernel3]
    have hexp : 2 * Real.pi * Complex.I * ((m + (3 : ℕ) : ℤ) : ℂ) * (n : ℂ) / 3 =
        2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / 3 + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp only [addCharKernel3]
    have hexp : 2 * Real.pi * Complex.I * (m : ℂ) * ((n + (3 : ℕ) : ℤ) : ℂ) / 3 =
        2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / 3 + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Non-degenerate intended-domain witness: for the modulus `c = 3`, dyadic scales `M = N = 3`,
the additive character kernel `K(m, n) = exp(2πi m n / 3)`, and nonzero sequences `α, β` supported
on `[3, 6)` with `α` supported on integers coprime to `3`, the bilinear form has modulus `2 > 0`
and all hypotheses and conclusions of `main_theorem_coprime` and `main_theorem_full` hold
jointly. -/
theorem exists_nontrivial_main_theorem_witness :
    ∃ (c M N k : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ) (C_shift C_bound : ℝ) (ℓ : Fin k → ℤ),
      0 < c ∧ 0 < M ∧ 0 < N ∧ 1 ≤ k ∧
      IsBiperiodic c K ∧
      (∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) ∧
      0 < dyadicL2Norm M α ∧
      0 < dyadicL2Norm N β ∧
      ‖dyadicBilinearForm M N α β K‖ = 2 ∧
      0 < C_shift ∧ 0 < C_bound ∧
      (∀ i : Fin k, |(ℓ i : ℝ)| ≤ C_shift * ((c : ℝ) / (N : ℝ))) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        C_bound * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm N β *
          ((∑ j : Fin k,
              coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                ((1 / 2 : ℝ) ^ j.1)) +
            (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
              coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
  let α : ℤ → ℂ := fun m ↦ if m = 4 ∨ m = 5 then 1 else 0
  let β : ℤ → ℂ := fun n ↦ if n = 3 then 1 else 0
  have hα_cop : ∀ m ∈ Finset.Ico (3 : ℤ) (2 * (3 : ℤ)), α m ≠ 0 → IsCoprime m ((3 : ℕ) : ℤ) := by
    intro m _ hm
    have h45 : m = 4 ∨ m = 5 := by
      by_contra hne
      simp [α, hne] at hm
    rcases h45 with rfl | rfl
    · decide
    · decide
  have hα_norm : 0 < dyadicL2Norm 3 α := by
    rw [dyadicL2Norm_def, Real.sqrt_pos]
    have hIco : Finset.Ico ((3 : ℕ) : ℤ) (2 * ((3 : ℕ) : ℤ)) = {3, 4, 5} := by decide
    rw [hIco]
    simp [α]
  have hβ_norm : 0 < dyadicL2Norm 3 β := by
    rw [dyadicL2Norm_def, Real.sqrt_pos]
    have hIco : Finset.Ico ((3 : ℕ) : ℤ) (2 * ((3 : ℕ) : ℤ)) = {3, 4, 5} := by decide
    rw [hIco]
    simp [β]
  have hform : ‖dyadicBilinearForm 3 3 α β addCharKernel3‖ = 2 := by
    have hIco : Finset.Ico ((3 : ℕ) : ℤ) (2 * ((3 : ℕ) : ℤ)) = {3, 4, 5} := by decide
    have hval : dyadicBilinearForm 3 3 α β addCharKernel3 = 2 := by
      rw [dyadicBilinearForm_def, hIco]
      have hsum345 (f : ℤ → ℂ) : ∑ x ∈ ({3, 4, 5} : Finset ℤ), f x = f 3 + f 4 + f 5 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      simp_rw [hsum345]
      simp only [α, β, addCharKernel3]
      norm_num
      have h4 : Complex.exp (2 * Real.pi * Complex.I * 4) = 1 := by
        have : 2 * Real.pi * Complex.I * (4 : ℂ) =
            (4 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have h5 : Complex.exp (2 * Real.pi * Complex.I * 5) = 1 := by
        have : 2 * Real.pi * Complex.I * (5 : ℂ) =
            (5 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h4, h5]
      norm_num
    rw [hval]
    norm_num
  obtain ⟨C_shift, hCs, C_bound, hCb, hmain⟩ :=
    main_theorem_coprime (c₁ := 1) (c₂ := 1) (R := 1) zero_lt_one zero_le_one
  obtain ⟨ℓ, hℓ, hbound⟩ := hmain (c := 3) (M := 3) (N := 3) (k := 1)
    (by decide) (by decide) (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num)
    α β isBiperiodic_addCharKernel3 hα_cop
  exact ⟨3, 3, 3, 1, α, β, addCharKernel3, C_shift, C_bound, ℓ,
    by decide, by decide, by decide, le_rfl, isBiperiodic_addCharKernel3,
    hα_cop, hα_norm, hβ_norm, hform, hCs, hCb, hℓ, hbound⟩

/-! ### 2. Compiling counterexamples for source discrepancies -/

/-- Counterexample 1 (`\label{Fouvry-Kowalski-Michel}`, line 125 of `arXiv:2312.02525v1`):
there exist `c > 0`, a `c`-periodic sequence `K : ℤ → ℂ`, and an even smooth compactly supported
function `V : ℝ → ℂ` for which the one-sided sum `∑' n : ℕ, K (n + 1) * V (n + 1)` does not
equal `c⁻¹ * ∑' ℓ : ℤ, periodicDFT c K ℓ * 𝓕 V (ℓ / c)`. -/
theorem erratum_fouvry_kowalski_michel_unilateral_even :
    ∃ (c : ℕ) (K : ℤ → ℂ) (V : ℝ → ℂ),
      0 < c ∧ Function.Periodic K (c : ℤ) ∧ ContDiff ℝ ∞ V ∧
      HasCompactSupport V ∧ Function.Even V ∧
      (∑' n : ℕ, K (n + 1 : ℤ) * V (n + 1 : ℝ)) ≠
        (c : ℂ)⁻¹ * ∑' ℓ : ℤ, ZMod.periodicDFT c K ℓ * 𝓕 V ((ℓ : ℝ) / (c : ℝ)) := by
  obtain ⟨c, hc, K, V, hK, hV, hcpt, heven, hne⟩ :=
    ZMod.exists_even_hasCompactSupport_tsum_nat_succ_ne
  exact ⟨c, K, V, NeZero.pos c, hK, hV, hcpt, heven, hne⟩

/-- Counterexample 2 (`\label{thm:main}`, lines 74, 85–92 of `arXiv:2312.02525v1`):
with `coprimeRowNorm` restricted to `(m, c) = 1`, there exist `c > 0`, `M = N = c`, a
`c`-biperiodic kernel `K`, and sequences `α, β` supported on `[M, 2M)` such that
`‖dyadicBilinearForm M N α β K‖ = 1 > 0` while `coprimeRowNorm c (iterShiftCorr c ℓ K) = 0` for
every `k` and every shift tuple `ℓ : Fin k → ℤ` (so the RHS of Theorem 1.1 vanishes identically). -/
theorem erratum_main_noncoprime_row_vanishing :
    ∃ (c M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ),
      0 < c ∧ 0 < M ∧ 0 < N ∧ M = N ∧ IsBiperiodic c K ∧
      (∀ m : ℤ, α m ≠ 0 → m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ))) ∧
      (∀ n : ℤ, β n ≠ 0 → n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ))) ∧
      ‖dyadicBilinearForm M N α β K‖ = 1 ∧
      ∀ (k : ℕ) (ℓ : Fin k → ℤ),
        coprimeRowNorm c (iterShiftCorr c ℓ K) = 0 := by
  let K : ℤ → ℤ → ℂ := fun m _ ↦ if (2 : ℤ) ∣ m then 1 else 0
  let α : ℤ → ℂ := fun m ↦ if m = 2 then 1 else 0
  let β : ℤ → ℂ := fun n ↦ if n = 2 then 1 else 0
  have hK : IsBiperiodic 2 K := by
    rw [isBiperiodic_iff]
    refine ⟨fun m n ↦ ?_, fun _ _ ↦ rfl⟩
    simp [K]
  have hcop0 : coprimeRowNorm 2 K = 0 := by
    refine le_antisymm ?_ (coprimeRowNorm_nonneg 2 K)
    refine coprimeRowNorm_le_of_norm_le le_rfl fun m hm x _ ↦ ?_
    have hndvd : ¬ ((2 : ℤ) ∣ m) := by
      intro hdvd
      have hu : IsUnit (2 : ℤ) := hm.symm.isUnit_of_dvd hdvd
      exact absurd (Int.isUnit_iff.mp hu) (by decide)
    simp [K, hndvd]
  have hform : ‖dyadicBilinearForm 2 2 α β K‖ = 1 := by
    have hIco : Finset.Ico ((2 : ℕ) : ℤ) (2 * ((2 : ℕ) : ℤ)) = {2, 3} := by decide
    have hval : dyadicBilinearForm 2 2 α β K = 1 := by
      rw [dyadicBilinearForm_def, hIco]
      simp [α, β, K]
    rw [hval]
    norm_num
  refine ⟨2, 2, 2, α, β, K, by decide, by decide, by decide, rfl, hK, ?_, ?_, hform, ?_⟩
  · intro m hm
    have hm2 : m = 2 := by by_contra h; simp [α, h] at hm
    subst hm2
    decide
  · intro n hn
    have hn2 : n = 2 := by by_contra h; simp [β, h] at hn
    subst hn2
    decide
  · intro k ℓ
    exact coprimeRowNorm_iterShiftCorr_eq_zero hK hcop0 ℓ

private lemma card_odd_Ico_two_pow (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.Ico ((2 ^ r : ℕ) : ℤ) (2 * ((2 ^ r : ℕ) : ℤ))).filter
      (fun x : ℤ ↦ ¬ (2 : ℤ) ∣ x)).card = 2 ^ (r - 1) := by
  have hbij :
      ((Finset.Ico ((2 ^ r : ℕ) : ℤ) (2 * ((2 ^ r : ℕ) : ℤ))).filter
          (fun x : ℤ ↦ ¬ (2 : ℤ) ∣ x)) =
        (Finset.range (2 ^ (r - 1))).image
          (fun t : ℕ ↦ ((2 ^ r : ℕ) : ℤ) + 2 * (t : ℤ) + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    have hpow : ((2 ^ r : ℕ) : ℤ) = 2 * ((2 ^ (r - 1) : ℕ) : ℤ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      simp [pow_succ']
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hodd⟩
      refine ⟨((x - ((2 ^ r : ℕ) : ℤ) - 1) / 2).toNat, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨t, ht, rfl⟩
      omega
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

/-- Counterexample 3 (`\label{thm:main}`, line 90 of `arXiv:2312.02525v1`):
for every proposed constant `C > 0`, there exist `c > 0`, `M = N = c`, a `c`-biperiodic kernel `K`,
and sequences `α, β` supported on `[M, 2M)` (with `α` supported solely on integers coprime to `c`)
such that for `k = 1` and every `ℓ : ℤ`, the terminal `‖α‖₂^{-1/2}` scaling in line 90 fails:
`C * √(c M N) * ‖α‖₂ * ‖β‖₂ * (‖K‖_{2,∞} + M^{1/4} * ‖α‖₂^{-1/2} * ‖Λ_ℓ K‖_{2,∞}^{1/2}) <`
`‖dyadicBilinearForm M N α β K‖`. -/
theorem erratum_main_alpha_norm_exponent (C : ℝ) (hC : 0 < C) :
    ∃ (c M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ),
      0 < c ∧ 0 < M ∧ 0 < N ∧ M = N ∧ IsBiperiodic c K ∧
      (∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) ∧
      (∀ m : ℤ, α m ≠ 0 → m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ))) ∧
      (∀ n : ℤ, β n ≠ 0 → n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ))) ∧
      ∀ ℓ : ℤ,
        C * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
            (coprimeRowNorm c K +
              (M : ℝ) ^ (1 / 4 : ℝ) * dyadicL2Norm M α ^ (-(1 / 2 : ℝ)) *
                coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ)) <
          ‖dyadicBilinearForm M N α β K‖ := by
  let s : ℕ := Nat.ceil (4 * C) + 2
  let r : ℕ := 2 * s
  let c : ℕ := 2 ^ r
  let m : ℕ := 2 ^ s
  let A : ℝ := (m : ℝ) ^ 4
  have hs1 : 1 ≤ s := by omega
  have hr2 : 2 ≤ r := by omega
  have hc_pos : 0 < c := Nat.two_pow_pos r
  have hm_pos : 0 < m := Nat.two_pow_pos s
  have hc_eq : (c : ℝ) = (m : ℝ) ^ 2 := by
    dsimp only [c, r, m]
    push_cast
    rw [← pow_mul, mul_comm]
  have hsqrt_c : Real.sqrt (c : ℝ) = (m : ℝ) := by
    rw [hc_eq, Real.sqrt_sq (Nat.cast_nonneg m)]
  have hA_pos : 0 < A := pow_pos (Nat.cast_pos.mpr hm_pos) 4
  let K : ℤ → ℤ → ℂ := fun _ n ↦ if (c : ℤ) ∣ n then 1 else 0
  let α : ℤ → ℂ := fun x ↦
    if x ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)) ∧ ¬ (2 : ℤ) ∣ x then (A : ℂ) else 0
  let β : ℤ → ℂ := fun y ↦ if y = (c : ℤ) then 1 else 0
  have hK : IsBiperiodic c K := by
    rw [isBiperiodic_iff]
    refine ⟨fun _ _ ↦ rfl, fun a b ↦ ?_⟩
    simp [K]
  have hα_cop : ∀ x ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)), α x ≠ 0 → IsCoprime x (c : ℤ) := by
    intro x _ hx
    have hodd : ¬ (2 : ℤ) ∣ x := by
      by_contra hd
      exact hx (by simp only [α, hd, not_true_eq_false, and_false, ↓reduceIte])
    have hcop2 : IsCoprime x (2 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hdvd1 : (Int.gcd x 2 : ℤ) ∣ x := Int.gcd_dvd_left x 2
      have hdvd2 : (Int.gcd x 2 : ℤ) ∣ 2 := Int.gcd_dvd_right x 2
      have hle : Int.gcd x 2 ≤ 2 := Nat.le_of_dvd (by decide) (by exact_mod_cast hdvd2)
      interval_cases hg : Int.gcd x 2
      · norm_num at hdvd2
      · rfl
      · exfalso
        exact hodd (by simpa using hdvd1)
    simpa [c] using hcop2.pow_right (n := r)
  have hcard : ((Finset.Ico (c : ℤ) (2 * (c : ℤ))).filter (fun x : ℤ ↦ ¬ (2 : ℤ) ∣ x)).card =
      2 ^ (r - 1) := card_odd_Ico_two_pow r (by omega)
  have hcard_real : (2 ^ (r - 1) : ℝ) = (c : ℝ) / 2 := by
    have h2 : (2 : ℝ) * (2 ^ (r - 1) : ℝ) = (c : ℝ) := by
      dsimp only [c]
      push_cast
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have hα_norm : dyadicL2Norm c α = A / Real.sqrt 2 := by
    rw [dyadicL2Norm_def]
    have hsum : ∑ x ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)), ‖α x‖ ^ 2 = (2 ^ (r - 1) : ℝ) * A ^ 2 := by
      have heq : ∑ x ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)), ‖α x‖ ^ 2 =
          ∑ x ∈ (Finset.Ico (c : ℤ) (2 * (c : ℤ))).filter (fun x : ℤ ↦ ¬ (2 : ℤ) ∣ x), A ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        dsimp only [α]
        split_ifs
        · exact (by tauto : False).elim
        · rw [Complex.norm_of_nonneg hA_pos.le]
        · simp
        · exact (by tauto : False).elim
      rw [heq, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      rfl
    rw [hsum, hcard_real]
    have hc_ne : (c : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc_pos).ne'
    have hrew : (c : ℝ)⁻¹ * ((c : ℝ) / 2 * A ^ 2) = (A / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      field_simp [hc_ne]
    rw [hrew, Real.sqrt_sq (by positivity)]
  have hβ_norm : dyadicL2Norm c β = (m : ℝ)⁻¹ := by
    rw [dyadicL2Norm_def]
    have hmem : (c : ℤ) ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)) := by
      rw [Finset.mem_Ico]
      omega
    have hsum : ∑ y ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)), ‖β y‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (c : ℤ)]
      · simp [β]
      · intro y _ hy
        simp [β, hy]
      · intro h
        exact (h hmem).elim
    rw [hsum, mul_one, Real.sqrt_inv, hsqrt_c]
  have hform : ‖dyadicBilinearForm c c α β K‖ = ((m : ℝ) ^ 2 / 2) * A := by
    have hmem : (c : ℤ) ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)) := by
      rw [Finset.mem_Ico]
      omega
    have hval : dyadicBilinearForm c c α β K = (((2 ^ (r - 1) : ℝ) * A : ℝ) : ℂ) := by
      rw [dyadicBilinearForm_def]
      have hinner (x : ℤ) :
          ∑ y ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)), α x * β y * K x y = α x := by
        rw [Finset.sum_eq_single (c : ℤ)]
        · simp [β, K]
        · intro y _ hy
          simp [β, hy]
        · intro h
          exact (h hmem).elim
      simp_rw [hinner]
      have hsum : ∑ x ∈ Finset.Ico (c : ℤ) (2 * (c : ℤ)), α x =
          ∑ x ∈ (Finset.Ico (c : ℤ) (2 * (c : ℤ))).filter (fun x : ℤ ↦ ¬ (2 : ℤ) ∣ x),
            (A : ℂ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        dsimp only [α]
        split_ifs
        · exact (by tauto : False).elim
        · rfl
        · rfl
        · exact (by tauto : False).elim
      rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring
    rw [hval, Complex.norm_of_nonneg (by positivity), hcard_real, hc_eq]
  have hK_norm : coprimeRowNorm c K ≤ (m : ℝ)⁻¹ := by
    refine coprimeRowNorm_le_of_rowMeanSq_le (by positivity) fun x _ ↦ ?_
    rw [rowMeanSq_def]
    have h0mem : 0 ∈ Finset.range c := Finset.mem_range.mpr hc_pos
    have hsum : ∑ y ∈ Finset.range c, ‖K x (y : ℤ)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [K]
      · intro y hy hy0
        rw [Finset.mem_range] at hy
        have hndvd : ¬ ((c : ℤ) ∣ (y : ℤ)) := by
          intro hdvd
          have hle : c ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) (by exact_mod_cast hdvd)
          omega
        simp [K, hndvd]
      · intro h
        exact (h h0mem).elim
    rw [hsum, mul_one, hc_eq, inv_pow]
  have hshift_norm (ℓ : ℤ) : coprimeRowNorm c (shiftCorr c ℓ K) ≤ (m : ℝ)⁻¹ := by
    refine coprimeRowNorm_le_of_norm_le (by positivity) fun a _ b _ ↦ ?_
    refine (norm_shiftCorr_le c ℓ K a b).trans ?_
    have h0mem : 0 ∈ Finset.range c := Finset.mem_range.mpr hc_pos
    have hsum : ∑ y ∈ Finset.range c, ‖K a (y : ℤ)‖ * ‖K b (y : ℤ)‖ = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [K]
      · intro y hy hy0
        rw [Finset.mem_range] at hy
        have hndvd : ¬ ((c : ℤ) ∣ (y : ℤ)) := by
          intro hdvd
          have hle : c ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) (by exact_mod_cast hdvd)
          omega
        simp [K, hndvd]
      · intro h
        exact (h h0mem).elim
    rw [hsum, mul_one, hsqrt_c]
  refine ⟨c, c, c, α, β, K, hc_pos, hc_pos, hc_pos, rfl, hK, hα_cop, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    exact hx (by simp only [α, hnot, false_and, ↓reduceIte])
  · intro y hy
    have hyc : y = (c : ℤ) := by by_contra h; simp [β, h] at hy
    subst hyc
    rw [Finset.mem_Ico]
    omega
  · intro ℓ
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hccc : Real.sqrt ((c : ℝ) * (c : ℝ) * (c : ℝ)) = (m : ℝ) ^ 3 := by
      rw [hc_eq, show ((m : ℝ) ^ 2) * ((m : ℝ) ^ 2) * ((m : ℝ) ^ 2) = ((m : ℝ) ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hc_quarter : (c : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (m : ℝ) := by
      rw [hc_eq, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_rpos.le, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hα_neg_half : (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) ≤ (m : ℝ)⁻¹ := by
      have hge : (m : ℝ) ^ 2 ≤ A / Real.sqrt 2 := by
        dsimp only [A]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
          have h2le : 2 ≤ m := by
            have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs1
            simpa [m] using this
          exact_mod_cast h2le
        have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have h1 : (m : ℝ) ^ 2 * Real.sqrt 2 ≤ (m : ℝ) ^ 4 := by
          have hm2_le_sq : (2 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          have hmul : (m : ℝ) ^ 2 * Real.sqrt 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (hsqrt2_le.trans hm2_le_sq) (sq_nonneg _)
          linarith [show (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = (m : ℝ) ^ 4 by ring]
        exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr h1
      have hpos_m2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      calc
        (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) ≤ ((m : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos_m2 hge (by norm_num)
        _ = (m : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_rpos.le,
            ← Real.rpow_neg_one (m : ℝ)]
          congr 1
          norm_num
    have hshift_half : coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ) ≤
        (Real.sqrt (m : ℝ))⁻¹ := by
      refine (Real.rpow_le_rpow (coprimeRowNorm_nonneg c _) (hshift_norm ℓ) (by norm_num)).trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
    have hm_large : 4 * C < (m : ℝ) := by
      have hs_ge : 4 * C + 2 ≤ (s : ℝ) := by
        have := Nat.le_ceil (4 * C)
        push_cast [s]
        linarith
      have hm_ge_s : (s : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
      linarith
    rw [hccc, hα_norm, hβ_norm, hform]
    have hbracket_nn :
        0 ≤ coprimeRowNorm c K +
          (c : ℝ) ^ (1 / 4 : ℝ) * (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) *
            coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ) :=
      add_nonneg (coprimeRowNorm_nonneg c K)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
          (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _))
    have hbracket :
        coprimeRowNorm c K +
            (c : ℝ) ^ (1 / 4 : ℝ) * (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) *
              coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ) ≤ 2 * (m : ℝ)⁻¹ := by
      have h2 :
          (c : ℝ) ^ (1 / 4 : ℝ) * (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) *
              coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ) ≤ (m : ℝ)⁻¹ := by
        have hsqrtm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_rpos).ne'
        calc
          (c : ℝ) ^ (1 / 4 : ℝ) * (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) *
              coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ) ≤
              Real.sqrt (m : ℝ) * (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ := by
            rw [hc_quarter]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hα_neg_half (Real.sqrt_nonneg _))
              hshift_half (Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _) (by positivity)
          _ = (m : ℝ)⁻¹ := by field_simp [hsqrtm_ne]
      linarith
    have hsqrt2_gt : 1 ≤ Real.sqrt 2 :=
      Real.one_le_sqrt.mpr (by norm_num)
    have hfront :
        C * (m : ℝ) ^ 3 * (A / Real.sqrt 2) * (m : ℝ)⁻¹ ≤ C * (m : ℝ) ^ 2 * A := by
      have hrew : C * (m : ℝ) ^ 3 * (A / Real.sqrt 2) * (m : ℝ)⁻¹ =
          (C * (m : ℝ) ^ 2 * A) / Real.sqrt 2 := by
        field_simp [hm_rpos.ne']
      rw [hrew]
      exact div_le_self (by positivity) hsqrt2_gt
    calc
      C * (m : ℝ) ^ 3 * (A / Real.sqrt 2) * (m : ℝ)⁻¹ *
          (coprimeRowNorm c K +
            (c : ℝ) ^ (1 / 4 : ℝ) * (A / Real.sqrt 2) ^ (-(1 / 2 : ℝ)) *
              coprimeRowNorm c (shiftCorr c ℓ K) ^ (1 / 2 : ℝ)) ≤
          (C * (m : ℝ) ^ 2 * A) * (2 * (m : ℝ)⁻¹) :=
        mul_le_mul hfront hbracket hbracket_nn (by positivity)
      _ = (2 * C) * (m : ℝ) * A := by field_simp [hm_rpos.ne']
      _ < ((m : ℝ) / 2) * (m : ℝ) * A := by
        have hmA : 0 < (m : ℝ) * A := by positivity
        nlinarith
      _ = ((m : ℝ) ^ 2 / 2) * A := by ring

/-- Counterexample 4 (Section 3 trivial bound, line 196 of `arXiv:2312.02525v1`):
for every proposed constant `C > 0`, there exist `c > 0`, `M > 0`, `N > 0`, a `c`-biperiodic kernel
`K`, and sequences `α, β` supported on `[M, 2M)` and `[N, 2N)` such that
`C * min (Real.sqrt M) (Real.sqrt N) * Real.sqrt (c * M * N) * dyadicL2Norm M α *`
`dyadicL2Norm N β * coprimeRowNorm c K < ‖dyadicBilinearForm M N α β K‖`. -/
theorem erratum_trivial_bound_large_N (C : ℝ) (hC : 0 < C) :
    ∃ (c M N : ℕ) (α β : ℤ → ℂ) (K : ℤ → ℤ → ℂ),
      0 < c ∧ 0 < M ∧ 0 < N ∧ IsBiperiodic c K ∧
      (∀ m : ℤ, α m ≠ 0 → m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ))) ∧
      (∀ n : ℤ, β n ≠ 0 → n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ))) ∧
      C * min (Real.sqrt (M : ℝ)) (Real.sqrt (N : ℝ)) *
          Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm N β * coprimeRowNorm c K <
        ‖dyadicBilinearForm M N α β K‖ := by
  let k : ℕ := Nat.ceil C + 1
  let N : ℕ := k ^ 2
  have hk_pos : 0 < k := by omega
  have hN_pos : 0 < N := pow_pos hk_pos 2
  let K : ℤ → ℤ → ℂ := fun _ _ ↦ 1
  let α : ℤ → ℂ := fun m ↦ if m = 1 then 1 else 0
  let β : ℤ → ℂ := fun n ↦ if n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)) then 1 else 0
  have hK : IsBiperiodic 1 K := isBiperiodic_const 1 1
  have hα_norm : dyadicL2Norm 1 α = 1 := by
    rw [dyadicL2Norm_def]
    have hIco : Finset.Ico ((1 : ℕ) : ℤ) (2 * ((1 : ℕ) : ℤ)) = {1} := by decide
    rw [hIco]
    simp [α]
  have hβ_norm : dyadicL2Norm N β = 1 := by
    rw [dyadicL2Norm_def]
    have hsum : ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖β n‖ ^ 2 = (N : ℝ) := by
      have hcard : (Finset.Ico (N : ℤ) (2 * (N : ℤ))).card = N := by rw [Int.card_Ico]; omega
      have heq : ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), ‖β n‖ ^ 2 =
          ∑ _n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), (1 : ℝ) :=
        Finset.sum_congr rfl fun n hn ↦ by simp only [β, hn, ↓reduceIte, norm_one, one_pow]
      rw [heq, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_pos.mpr hN_pos).ne', Real.sqrt_one]
  have hK_norm : coprimeRowNorm 1 K = 1 := by
    simpa [K] using coprimeRowNorm_const zero_lt_one (1 : ℂ)
  have hform : ‖dyadicBilinearForm 1 N α β K‖ = (N : ℝ) := by
    have hIco1 : Finset.Ico ((1 : ℕ) : ℤ) (2 * ((1 : ℕ) : ℤ)) = {1} := by decide
    have hval : dyadicBilinearForm 1 N α β K = (N : ℂ) := by
      rw [dyadicBilinearForm_def, hIco1, Finset.sum_singleton]
      have hcard : (Finset.Ico (N : ℤ) (2 * (N : ℤ))).card = N := by rw [Int.card_Ico]; omega
      have heq : ∑ n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), α 1 * β n * K 1 n =
          ∑ _n ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), (1 : ℂ) :=
        Finset.sum_congr rfl fun n hn ↦ by simp only [α, β, K, hn, ↓reduceIte, mul_one]
      rw [heq, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [hval, Complex.norm_natCast]
  refine ⟨1, 1, N, α, β, K, zero_lt_one, zero_lt_one, hN_pos, hK, ?_, ?_, ?_⟩
  · intro m hm
    have hm1 : m = 1 := by by_contra h; simp [α, h] at hm
    subst hm1
    decide
  · intro n hn
    by_contra hnot
    exact hn (by simp only [β, hnot, ↓reduceIte])
  · have hN_real : (N : ℝ) = (k : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
    have hsqrtN : Real.sqrt (N : ℝ) = (k : ℝ) := by
      rw [hN_real, Real.sqrt_sq (Nat.cast_nonneg k)]
    have hmin : min (Real.sqrt ((1 : ℕ) : ℝ)) (Real.sqrt (N : ℝ)) = 1 := by
      rw [Nat.cast_one, Real.sqrt_one, hsqrtN]
      exact min_eq_left (by exact_mod_cast hk_pos)
    have hk_gt : C < (k : ℝ) := by
      have := Nat.le_ceil C
      push_cast [k]
      linarith
    rw [hmin, hα_norm, hβ_norm, hK_norm, hform]
    simp only [Nat.cast_one, one_mul, mul_one]
    rw [hsqrtN, hN_real]
    nlinarith [show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk_pos]

end Papers.arxiv_2312_02525

end
