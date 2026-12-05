module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.LocalSingularSeries

/-!
# Local Euler Factors $\gamma_p(a)$: Convergence, Positivity, and Lower Bounds

Local $p$-adic density convergence $\sigma_{p,a}$, absolute convergence and positivity of the local
mollified Euler factors $\gamma_p(a)$, and uniform lower bounds on $\gamma_p(a)$ (`Proposition 3.5`
parts `(1)–(2)`) in Section 3.1 (`main.tex`, lines 1468--1532) of Victor Y. Wang, *Prime Hasse
principles via Diophantine second moments* (`arXiv:2304.08674v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2304_08674.tendsto_fiberPadicDensity`,
  `Papers.arxiv_2304_08674.fiberPadicDensity_eq_tsum_localExpSum`,
  `Papers.arxiv_2304_08674.summable_abs_mollifiedCoeff_prime_pow`,
  `Papers.arxiv_2304_08674.eulerFactorGamma_eq_fiberPadicDensity_mul`,
  `Papers.arxiv_2304_08674.mollifierFactor_prime_bounds`,
  `Papers.arxiv_2304_08674.fiberPadicDensity_pos`,
  `Papers.arxiv_2304_08674.eulerFactorGamma_pos`.
- `Papers.arxiv_2304_08674.eulerFactorGamma_ge_of_not_dvd`,
  `Papers.arxiv_2304_08674.eulerFactorGamma_ge_of_dvd`,
  `Papers.arxiv_2304_08674.exists_pos_eulerFactorGamma_ge`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 1468--1532):
  - `\label{PROP:c_a(n)-series-to-product}` parts `(1)–(2)` (`main.tex:1471`),
    `\label{EQN:gamma_p-via-sigma_p}` (`main.tex:1500`),
    `\label{EQN:positive-mollifier/inverse-Euler-factor-at-p}` (`main.tex:1510`).

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Convergence of $\sigma_{p,a}$, Formula for $\gamma_p(a)$, and Positivity -/

private lemma localExpSum_prime_pow_vanish_above {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    {l : ℕ} (hl : (3 * a).natAbs.factorization p + 2 ≤ l) :
    localExpSum a (p ^ l) = 0 := by
  refine localExpSum_prime_pow_eq_zero hp (by omega) fun hdvd ↦ ?_
  have h3a0 : (3 * a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) ha)
  have hp_dvd : p ^ (l - 1) ∣ (3 * a).natAbs := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hle := (hp.pow_dvd_iff_le_factorization h3a0).mp hp_dvd
  omega

private lemma densityTerm_sub_prev {p : ℕ} (hp : p.Prime) (a : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    ((p : ℝ) ^ (2 * l))⁻¹ *
        (Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} : ℝ) -
      ((p : ℝ) ^ (2 * (l - 1)))⁻¹ *
        (Nat.card {y : Fin 3 → ZMod (p ^ (l - 1)) //
          sumThreeCubes y = (a : ZMod (p ^ (l - 1)))} : ℝ) =
      (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [localExpSum_prime_pow_eq_card_sub a hp hl]
  have hpow1 : (((p ^ l : ℕ) : ℝ) ^ 3) = (p : ℝ) ^ (2 * l) * (p : ℝ) ^ l := by
    push_cast; rw [← pow_add, show 2 * l + l = 3 * l by ring, mul_comm 3 l, pow_mul]
  have hpow2 : (((p ^ l : ℕ) : ℝ) ^ 3) = (p : ℝ) ^ (2 * (l - 1)) * (p : ℝ) ^ (l + 2) := by
    push_cast; rw [← pow_add, show 2 * (l - 1) + (l + 2) = l * 3 by omega, pow_mul]
  rw [mul_sub]
  conv_rhs => enter [1, 1, 1]; rw [hpow1]
  conv_rhs => enter [2, 1, 1]; rw [hpow2]
  field_simp

private lemma densityTerm_eq_sum_range (a : ℤ) {p : ℕ} (hp : p.Prime) (L : ℕ) :
    ((p : ℝ) ^ (2 * L))⁻¹ *
        (Nat.card {y : Fin 3 → ZMod (p ^ L) // sumThreeCubes y = (a : ZMod (p ^ L))} : ℝ) =
      ∑ l ∈ range (L + 1), (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l) := by
  induction L with
  | zero =>
    have hcard :
        Nat.card {y : Fin 3 → ZMod (p ^ 0) // sumThreeCubes y = (a : ZMod (p ^ 0))} = 1 := by
      rw [pow_zero, Nat.card_eq_fintype_card]
      have : Unique {y : Fin 3 → ZMod 1 // sumThreeCubes y = (a : ZMod 1)} :=
        ⟨⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      exact Fintype.card_unique
    rw [hcard]; simp
  | succ L ih =>
    rw [sum_range_succ, ← ih, ← densityTerm_sub_prev hp a (Nat.succ_pos L)]
    have h1 : (L + 1) - 1 = L := Nat.add_sub_cancel L 1
    have h2 : 2 * (L + 1) = 2 * L + 2 := by ring
    rw [h1, h2]
    ring

private lemma densityTerm_const_above {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    let L₀ := (3 * a).natAbs.factorization p + 1
    ∀ l : ℕ, L₀ ≤ l →
      ((p : ℝ) ^ (2 * l))⁻¹ *
          (Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} : ℝ) =
        ∑ j ∈ range (L₀ + 1), (((p ^ j : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ j) := by
  intro L₀ l hl
  rw [densityTerm_eq_sum_range a hp l]
  have hsub : range (L₀ + 1) ⊆ range (l + 1) := range_mono (by omega)
  refine (sum_subset hsub fun j _ hj_not ↦ ?_).symm
  have hj_ge : L₀ + 1 ≤ j := by
    rw [mem_range] at hj_not; omega
  rw [localExpSum_prime_pow_vanish_above ha hp hj_ge, mul_zero]

/-- For $a \ne 0$ and $p$ prime, the $p$-adic density sequence defining $\sigma_{p,a}$ is
eventually constant and converges to `fiberPadicDensity p a`. -/
theorem tendsto_fiberPadicDensity {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    Tendsto
      (fun l : ℕ ↦ ((p : ℝ) ^ (2 * l))⁻¹ *
        (Nat.card {y : Fin 3 → ZMod (p ^ l) //
          shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ))
      atTop (𝓝 (fiberPadicDensity p a)) := by
  set L₀ := (3 * a).natAbs.factorization p + 1
  set c := ∑ j ∈ range (L₀ + 1), (((p ^ j : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ j)
  have hev : (fun l : ℕ ↦ ((p : ℝ) ^ (2 * l))⁻¹ *
      (Nat.card {y : Fin 3 → ZMod (p ^ l) //
        shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ)) =ᶠ[atTop] fun _ ↦ c := by
    refine eventually_atTop.mpr ⟨L₀, fun l hl ↦ ?_⟩
    dsimp only
    have heqv : {y : Fin 3 → ZMod (p ^ l) // shiftedCubicForm (a : ZMod (p ^ l)) y = 0} ≃
        {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} :=
      Equiv.subtypeEquivRight fun y ↦ by rw [shiftedCubicForm_def, sub_eq_zero]
    rw [Nat.card_congr heqv]
    exact densityTerm_const_above ha hp l hl
  have ht : Tendsto (fun l : ℕ ↦ ((p : ℝ) ^ (2 * l))⁻¹ *
      (Nat.card {y : Fin 3 → ZMod (p ^ l) //
        shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ)) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' hev.symm
  rw [fiberPadicDensity_def, ht.limUnder_eq]
  exact ht

/-- Series identity $\sigma_{p,a} = \sum_{l = 0}^\infty p^{-3l} T_a(p^l)$ for $a \ne 0$ and
prime $p$. -/
theorem fiberPadicDensity_eq_tsum_localExpSum {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    fiberPadicDensity p a =
      ∑' l : ℕ, (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l) := by
  set L₀ := (3 * a).natAbs.factorization p + 1
  set c := ∑ j ∈ range (L₀ + 1), (((p ^ j : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ j)
  have hev : (fun _ : ℕ ↦ c) =ᶠ[atTop] fun l : ℕ ↦ ((p : ℝ) ^ (2 * l))⁻¹ *
      (Nat.card {y : Fin 3 → ZMod (p ^ l) //
        shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ) := by
    refine eventually_atTop.mpr ⟨L₀, fun l hl ↦ ?_⟩
    dsimp only
    have heqv : {y : Fin 3 → ZMod (p ^ l) // shiftedCubicForm (a : ZMod (p ^ l)) y = 0} ≃
        {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} :=
      Equiv.subtypeEquivRight fun y ↦ by rw [shiftedCubicForm_def, sub_eq_zero]
    rw [Nat.card_congr heqv]
    exact (densityTerm_const_above ha hp l hl).symm
  have ht : Tendsto
      (fun l : ℕ ↦ ((p : ℝ) ^ (2 * l))⁻¹ *
        (Nat.card {y : Fin 3 → ZMod (p ^ l) //
          shiftedCubicForm (a : ZMod (p ^ l)) y = 0} : ℝ))
      atTop (𝓝 c) := tendsto_const_nhds.congr' hev
  have htsum : HasSum (fun l : ℕ ↦ (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l)) c := by
    refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
    have hl_ge : L₀ + 1 ≤ l := by
      rw [mem_range] at hl; omega
    rw [localExpSum_prime_pow_vanish_above ha hp hl_ge, mul_zero]
  rw [fiberPadicDensity_def, ht.limUnder_eq, htsum.tsum_eq]

private lemma mollifiedCoeff_prime_pow_vanish_above {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    {l : ℕ} (hl : (3 * a).natAbs.factorization p + 3 ≤ l) :
    mollifiedCoeff a (p ^ l) = 0 := by
  rw [mollifiedCoeff_prime_pow a hp (by omega),
    localExpSum_prime_pow_vanish_above ha hp (by omega),
    localExpSum_prime_pow_vanish_above ha hp (by omega)]
  simp

/-- Absolute summability $\sum_{l=0}^\infty |c_a(p^l)| < \infty$ for $a \ne 0$ and prime $p$. -/
theorem summable_abs_mollifiedCoeff_prime_pow {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    Summable fun l : ℕ ↦ |mollifiedCoeff a (p ^ l)| := by
  refine summable_of_ne_finset_zero (s := range ((3 * a).natAbs.factorization p + 3)) fun l hl ↦ ?_
  have hl_ge : (3 * a).natAbs.factorization p + 3 ≤ l := by
    rw [mem_range] at hl; omega
  rw [mollifiedCoeff_prime_pow_vanish_above ha hp hl_ge, abs_zero]

/-- Identity $\gamma_p(a) = \sigma_{p,a} (1 - \mathbf{1}_{p \ge 7}\, p^{-3} T_a(p))$ for $a \ne 0$
and prime $p$. -/
theorem eulerFactorGamma_eq_fiberPadicDensity_mul {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    eulerFactorGamma p a =
      fiberPadicDensity p a *
        (1 - if 7 ≤ p then ((p : ℝ) ^ 3)⁻¹ * localExpSum a p else 0) := by
  set L₀ := (3 * a).natAbs.factorization p + 1
  set M := L₀ + 2
  have hsum_c : HasSum (fun l : ℕ ↦ mollifiedCoeff a (p ^ l))
      (∑ l ∈ range M, mollifiedCoeff a (p ^ l)) :=
    hasSum_sum_of_ne_finset_zero fun l hl ↦
      mollifiedCoeff_prime_pow_vanish_above ha hp (by rw [mem_range] at hl; omega)
  have hsigma : fiberPadicDensity p a =
      ∑ l ∈ range M, (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l) := by
    rw [fiberPadicDensity_eq_tsum_localExpSum ha hp]
    refine (hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_).tsum_eq
    rw [localExpSum_prime_pow_vanish_above ha hp (by rw [mem_range] at hl; omega), mul_zero]
  rw [eulerFactorGamma_def, hsum_c.tsum_eq, hsigma]
  set f : ℕ → ℝ := fun l ↦ (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l)
  set α : ℝ := if 7 ≤ p then ((p : ℝ) ^ 3)⁻¹ * localExpSum a p else 0
  have hterm : ∀ l ∈ range M,
      mollifiedCoeff a (p ^ l) = if l = 0 then f 0 else f l - α * f (l - 1) := fun l _ ↦ by
    rcases l with _ | l
    · simp [f]
    · rw [mollifiedCoeff_prime_pow a hp (Nat.succ_pos l), Nat.succ_sub_one]
      dsimp only [f, α]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      by_cases h7 : 7 ≤ p
      · simp only [h7, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hpow : (((p ^ (l + 1) : ℕ) : ℝ) ^ 3) =
            ((p : ℝ) ^ 3) * (((p ^ l : ℕ) : ℝ) ^ 3) := by
          push_cast; rw [pow_succ', ← mul_pow]; ring
        rw [hpow]; field_simp
      · simp only [h7, ↓reduceIte, sub_zero, zero_mul, Nat.add_eq_zero_iff, one_ne_zero,
          and_false]
  rw [sum_congr rfl hterm]
  have hsplit : ∑ l ∈ range M, (if l = 0 then f 0 else f l - α * f (l - 1)) =
      f 0 + ∑ l ∈ range (L₀ + 1), (f (l + 1) - α * f l) := by
    rw [show M = (L₀ + 1) + 1 from rfl, sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    ring
  have hshift : f 0 + ∑ l ∈ range (L₀ + 1), f (l + 1) = ∑ l ∈ range M, f l := by
    have hM : M = (L₀ + 1) + 1 := rfl
    rw [hM, sum_range_succ' f (L₀ + 1), add_comm]
  have htail : f (L₀ + 1) = 0 := by
    dsimp only [f]
    rw [localExpSum_prime_pow_vanish_above ha hp (by omega), mul_zero]
  have hdrop : ∑ l ∈ range (L₀ + 1), f l = ∑ l ∈ range M, f l := by
    have hM : M = (L₀ + 1) + 1 := rfl
    rw [hM, sum_range_succ f (L₀ + 1), htail, add_zero]
  have hsum_sub : f 0 + ∑ l ∈ range (L₀ + 1), (f (l + 1) - α * f l) =
      (f 0 + ∑ l ∈ range (L₀ + 1), f (l + 1)) - α * ∑ l ∈ range (L₀ + 1), f l := by
    rw [sum_sub_distrib, ← mul_sum]; ring
  rw [hsplit, hsum_sub, hshift, hdrop]
  ring

/-- Bounds $1 / 100 < 1 - \mathbf{1}_{p \ge 7}\,p^{-3} T_a(p) < 199 / 100$ for all primes $p$. -/
theorem mollifierFactor_prime_bounds (a : ℤ) {p : ℕ} (hp : p.Prime) :
    (1 / 100 : ℝ) < (1 - if 7 ≤ p then ((p : ℝ) ^ 3)⁻¹ * localExpSum a p else 0) ∧
      (1 - if 7 ≤ p then ((p : ℝ) ^ 3)⁻¹ * localExpSum a p else 0) < (199 / 100 : ℝ) := by
  by_cases h7 : 7 ≤ p
  · simp only [h7, ↓reduceIte]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hlt := abs_normedLocalExpSum_prime_lt_of_ge_seven a hp h7
    rw [normedLocalExpSum_def, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos))] at hlt
    have hinv : ((p : ℝ) ^ 3)⁻¹ * |localExpSum a p| < (99 / 100 : ℝ) := by
      have heq : ((p : ℝ) ^ 3)⁻¹ * |localExpSum a p| =
          (p : ℝ)⁻¹ * (((p : ℝ) ^ 2)⁻¹ * |localExpSum a p|) := by
        have hp0 := hp_pos.ne'; field_simp
      rw [heq, mul_comm (p : ℝ)⁻¹, ← lt_div_iff₀ (inv_pos.mpr hp_pos), div_inv_eq_mul]
      exact hlt
    rw [← abs_of_pos (inv_pos.mpr (pow_pos hp_pos 3)), ← abs_mul] at hinv
    obtain ⟨h1, h2⟩ := abs_lt.mp hinv
    exact ⟨by linarith, by linarith⟩
  · simp only [h7, ↓reduceIte, sub_zero]; constructor <;> norm_num

private lemma zmod_natCast_pow_eq_zero_of_le (p : ℕ) {k m : ℕ} (h : k ≤ m) :
    (p : ZMod (p ^ k)) ^ m = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

private lemma zmod_mul_pow_eq_zero_iff_cast {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    (w : ZMod (p ^ (l + 1))) :
    (p : ZMod (p ^ (l + 1))) ^ l * w = 0 ↔
      ZMod.castHom (dvd_pow_self p (by omega : l + 1 ≠ 0)) (ZMod p) w = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ (l + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set π₀ : ZMod (p ^ (l + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : l + 1 ≠ 0)) (ZMod p)
  rw [← ZMod.intCast_zmod_cast w]
  have h1 : (p : ZMod (p ^ (l + 1))) ^ l * ((ZMod.cast w : ℤ) : ZMod (p ^ (l + 1))) =
      (((p ^ l : ℕ) * ZMod.cast w : ℤ) : ZMod (p ^ (l + 1))) := by push_cast; rfl
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd, map_intCast π₀ (ZMod.cast w),
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp_ne : ((p ^ l : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero l hp.ne_zero)
  have hpow : ((p ^ (l + 1) : ℕ) : ℤ) = (p ^ l : ℕ) * p := by
    rw [pow_succ]; push_cast; ring
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, Int.eq_of_mul_eq_mul_left hp_ne (by rw [hq, hpow, mul_assoc])⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq, hpow]; ring⟩⟩

private lemma zmod_sub_dvd_of_cast_eq {p l : ℕ} (hp : p.Prime) (a b : ZMod (p ^ (l + 1)))
    (hab : ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) a =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) b) :
    ∃ k : ℤ, b - a = (p : ZMod (p ^ (l + 1))) ^ l * (k : ZMod (p ^ (l + 1))) := by
  let _ : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (l + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : ((p ^ l : ℕ) : ℤ) ∣ ZMod.cast (b - a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l))
        ((ZMod.cast (b - a) : ℤ) : ZMod (p ^ (l + 1))) = ((ZMod.cast (b - a) : ℤ) : ZMod (p ^ l)) :=
      map_intCast _ _
    rw [← h2, ZMod.intCast_zmod_cast, map_sub, sub_eq_zero, hab.symm]
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, by rw [← ZMod.intCast_zmod_cast (b - a), hk]; push_cast; rfl⟩

private lemma hensel_lift_coord {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {l : ℕ} (hl : 1 ≤ l)
    {z : ZMod (p ^ (l + 1))}
    (hz : ZMod.castHom (dvd_pow_self p (by omega : l + 1 ≠ 0)) (ZMod p) z ≠ 0)
    (b : ZMod (p ^ (l + 1)))
    (hb : ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) (z ^ 3) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ l)) (ZMod (p ^ l)) b) :
    ∃! t : ZMod p,
      (z + (p : ZMod (p ^ (l + 1))) ^ l * (t.val : ZMod (p ^ (l + 1)))) ^ 3 = b := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ (l + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  set π₀ : ZMod (p ^ (l + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : l + 1 ≠ 0)) (ZMod p)
  obtain ⟨k, hk⟩ := zmod_sub_dvd_of_cast_eq hp (z ^ 3) b hb
  have hpow2 : (p : ZMod (p ^ (l + 1))) ^ (2 * l) = 0 :=
    zmod_natCast_pow_eq_zero_of_le p (by omega)
  have hpow3 : (p : ZMod (p ^ (l + 1))) ^ (3 * l) = 0 :=
    zmod_natCast_pow_eq_zero_of_le p (by omega)
  have hexpand : ∀ t : ZMod p,
      (z + (p : ZMod (p ^ (l + 1))) ^ l * (t.val : ZMod (p ^ (l + 1)))) ^ 3 =
        z ^ 3 + (p : ZMod (p ^ (l + 1))) ^ l * (3 * z ^ 2 * (t.val : ZMod (p ^ (l + 1)))) :=
    fun t ↦ by
      have hp2 : ((p : ZMod (p ^ (l + 1))) ^ l) ^ 2 = 0 := by
        rw [← pow_mul, mul_comm]; exact hpow2
      have hp3' : ((p : ZMod (p ^ (l + 1))) ^ l) ^ 3 = 0 := by
        rw [← pow_mul, mul_comm]; exact hpow3
      have hring :
          (z + (p : ZMod (p ^ (l + 1))) ^ l * (t.val : ZMod (p ^ (l + 1)))) ^ 3 =
            z ^ 3 + (p : ZMod (p ^ (l + 1))) ^ l * (3 * z ^ 2 * (t.val : ZMod (p ^ (l + 1)))) +
              ((p : ZMod (p ^ (l + 1))) ^ l) ^ 2 * (3 * z * (t.val : ZMod (p ^ (l + 1))) ^ 2) +
              ((p : ZMod (p ^ (l + 1))) ^ l) ^ 3 * (t.val : ZMod (p ^ (l + 1))) ^ 3 := by ring
      rw [hring, hp2, hp3']; ring
  have hiff : ∀ t : ZMod p,
      (z + (p : ZMod (p ^ (l + 1))) ^ l * (t.val : ZMod (p ^ (l + 1)))) ^ 3 = b ↔
        (3 * (π₀ z) ^ 2) * t = (k : ZMod p) := fun t ↦ by
    set w : ZMod (p ^ (l + 1)) := k - 3 * z ^ 2 * (t.val : ZMod (p ^ (l + 1)))
    have hsub :
        z ^ 3 + (p : ZMod (p ^ (l + 1))) ^ l * (3 * z ^ 2 * (t.val : ZMod (p ^ (l + 1)))) - b =
          -((p : ZMod (p ^ (l + 1))) ^ l * w) := by
      have h1 :
          z ^ 3 + (p : ZMod (p ^ (l + 1))) ^ l * (3 * z ^ 2 * (t.val : ZMod (p ^ (l + 1)))) - b =
            -((b - z ^ 3) -
              (p : ZMod (p ^ (l + 1))) ^ l * (3 * z ^ 2 * (t.val : ZMod (p ^ (l + 1))))) := by
        ring
      rw [h1, hk]; dsimp only [w]; ring
    rw [hexpand t, ← sub_eq_zero, hsub, neg_eq_zero, zmod_mul_pow_eq_zero_iff_cast hp hl]
    dsimp only [w]
    rw [map_sub, map_mul, map_mul, map_pow, map_intCast, map_ofNat, map_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero, eq_comm]
  have hunit : 3 * (π₀ z) ^ 2 ≠ 0 :=
    mul_ne_zero (fun h3z ↦ hp3 (((Nat.dvd_prime Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3z))).resolve_left hp.ne_one))
      (pow_ne_zero 2 hz)
  refine ⟨(3 * (π₀ z) ^ 2)⁻¹ * (k : ZMod p), ?_, fun t ht ↦ ?_⟩
  · change (z + (p : ZMod (p ^ (l + 1))) ^ l *
        (((3 * (π₀ z) ^ 2)⁻¹ * (k : ZMod p)).val : ZMod (p ^ (l + 1)))) ^ 3 = b
    rw [hiff, ← mul_assoc, mul_inv_cancel₀ hunit, one_mul]
  · change (z + (p : ZMod (p ^ (l + 1))) ^ l * (t.val : ZMod (p ^ (l + 1)))) ^ 3 = b at ht
    rw [hiff] at ht
    have hmul := congrArg (fun x ↦ (3 * (π₀ z) ^ 2)⁻¹ * x) ht
    rw [← mul_assoc, inv_mul_cancel₀ hunit, one_mul] at hmul
    exact hmul

private lemma card_hensel_lift_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (a : ℤ) {l : ℕ}
    (hl : 1 ≤ l) :
    (p ^ (2 * (l - 1))) *
        (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0}) ≤
      Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hbase : ∀ (m : ℕ) (hm : 1 ≤ m),
      (p ^ (2 * (m - 1))) *
          (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0}) ≤
        Nat.card {y : Fin 3 → ZMod (p ^ m) //
          sumThreeCubes y = (a : ZMod (p ^ m)) ∧
            (fun i ↦ ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) (y i)) ≠ 0} := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]
      let e := (ZMod.ringEquivCongr (pow_one p)).symm
      refine le_of_eq (Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ ↦ e.toEquiv)
        fun y ↦ ?_))
      have hcast : ∀ i : Fin 3,
          ZMod.castHom (dvd_pow_self p (by decide : 1 ≠ 0)) (ZMod p) (e (y i)) = y i := fun i ↦ by
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y i); rw [← hk]; simp [e]
      have hsum : sumThreeCubes y = (a : ZMod p) ↔
          sumThreeCubes (fun i ↦ e (y i)) = (a : ZMod (p ^ 1)) := by
        have he : sumThreeCubes (fun i ↦ e (y i)) = e (sumThreeCubes y) := by
          simp [sumThreeCubes_def]
        have ha : (a : ZMod (p ^ 1)) = e (a : ZMod p) := by simp [e]
        rw [he, ha, e.injective.eq_iff]
      have hnz : y ≠ 0 ↔
          (fun i ↦ ZMod.castHom (dvd_pow_self p (by decide : 1 ≠ 0)) (ZMod p) (e (y i))) ≠ 0 := by
        simp_rw [hcast]
      exact and_congr hsum hnz
    | succ k hk ih =>
      let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      set π₁ : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
      set π₀ : ZMod (p ^ (k + 1)) →+* ZMod p :=
        ZMod.castHom (dvd_pow_self p (by omega : k + 1 ≠ 0)) (ZMod p)
      set πk₀ : ZMod (p ^ k) →+* ZMod p :=
        ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
      have hcomp : ∀ x : ZMod (p ^ (k + 1)), πk₀ (π₁ x) = π₀ x := fun x ↦ by
        obtain ⟨u, hu⟩ := ZMod.intCast_surjective x; rw [← hu]; simp [π₁, π₀, πk₀]
      let S_k := {y : Fin 3 → ZMod (p ^ k) //
        sumThreeCubes y = (a : ZMod (p ^ k)) ∧ (fun i ↦ πk₀ (y i)) ≠ 0}
      let S_k1 := {y : Fin 3 → ZMod (p ^ (k + 1)) //
        sumThreeCubes y = (a : ZMod (p ^ (k + 1))) ∧ (fun i ↦ π₀ (y i)) ≠ 0}
      have hsurj : Function.Surjective π₁ := ZMod.castHom_surjective _
      have hex : ∀ y : S_k, ∃ i₀ : Fin 3, πk₀ (y.1 i₀) ≠ 0 := fun y ↦ by
        by_contra! hall; exact y.2.2 (funext hall)
      let i₀ : S_k → Fin 3 := fun y ↦ Classical.choose (hex y)
      have hi₀ : ∀ y : S_k, πk₀ (y.1 (i₀ y)) ≠ 0 := fun y ↦ Classical.choose_spec (hex y)
      have hpk : π₁ ((p : ZMod (p ^ (k + 1))) ^ k) = 0 := by
        rw [← Nat.cast_pow, map_natCast]; simp
      have hlift : ∀ (y : S_k) (t : Fin 2 → ZMod p),
          ∃ y' : S_k1, (∀ i : Fin 3, π₁ (y'.1 i) = y.1 i) ∧
            (∀ j : Fin 2, y'.1 ((i₀ y).succAbove j) =
              Classical.choose (hsurj (y.1 ((i₀ y).succAbove j))) +
                (p : ZMod (p ^ (k + 1))) ^ k * ((t j).val : ZMod (p ^ (k + 1)))) := by
        intro y t
        let j₀ := i₀ y
        let z₀ : ZMod (p ^ (k + 1)) := Classical.choose (hsurj (y.1 j₀))
        have hz₀_π : π₁ z₀ = y.1 j₀ := Classical.choose_spec (hsurj (y.1 j₀))
        have hz₀_0 : π₀ z₀ ≠ 0 := by
          rw [← hcomp z₀, hz₀_π]; exact hi₀ y
        let g : Fin 3 → ZMod (p ^ (k + 1)) := fun i ↦
          if h : i = j₀ then z₀
          else let j := (finSuccAboveEquiv j₀).symm ⟨i, h⟩
            Classical.choose (hsurj (y.1 (j₀.succAbove j))) +
              (p : ZMod (p ^ (k + 1))) ^ k * ((t j).val : ZMod (p ^ (k + 1)))
        have hg_π : ∀ i : Fin 3, π₁ (g i) = y.1 i := fun i ↦ by
          dsimp only [g]; split_ifs with h
          · subst h; exact hz₀_π
          · set j := (finSuccAboveEquiv j₀).symm ⟨i, h⟩
            have hj : j₀.succAbove j = i :=
              congrArg Subtype.val ((finSuccAboveEquiv j₀).apply_symm_apply ⟨i, h⟩)
            rw [map_add, map_mul, hpk, zero_mul, add_zero,
              Classical.choose_spec (hsurj (y.1 (j₀.succAbove j))), hj]
        set b : ZMod (p ^ (k + 1)) :=
          (a : ZMod (p ^ (k + 1))) - ∑ j : Fin 2, (g (j₀.succAbove j)) ^ 3
        have hb : π₁ (z₀ ^ 3) = π₁ b := by
          have hy_sum : z₀ ^ 3 + ∑ j : Fin 2, (g (j₀.succAbove j)) ^ 3 =
              ∑ i : Fin 3, (g i) ^ 3 := by
            have hs := (Fin.sum_univ_succAbove (fun i ↦ (g i) ^ 3) j₀).symm
            simpa [g] using hs
          have hsum_y : π₁ (∑ i : Fin 3, (g i) ^ 3) = (a : ZMod (p ^ k)) := by
            rw [map_sum]
            have hcon : (∑ i : Fin 3, π₁ ((g i) ^ 3)) = sumThreeCubes y.1 := by
              rw [sumThreeCubes_def, ← Fin.sum_univ_three (fun i ↦ y.1 i ^ 3)]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, hg_π]
            rw [hcon, y.2.1]
          rw [show b = (a : ZMod (p ^ (k + 1))) - ∑ j : Fin 2, (g (j₀.succAbove j)) ^ 3 from rfl,
            map_sub, map_intCast π₁ a, ← hsum_y, ← hy_sum, map_add, add_sub_cancel_right]
        obtain ⟨u, hu, _⟩ := hensel_lift_coord hp hp3 hk hz₀_0 b hb
        let y'_val : Fin 3 → ZMod (p ^ (k + 1)) :=
          Function.update g j₀ (z₀ + (p : ZMod (p ^ (k + 1))) ^ k * (u.val : ZMod (p ^ (k + 1))))
        have hy'_π : ∀ i : Fin 3, π₁ (y'_val i) = y.1 i := fun i ↦ by
          dsimp only [y'_val]; by_cases h : i = j₀
          · subst h; rw [Function.update_self, map_add, map_mul, hpk, zero_mul, add_zero, hz₀_π]
          · rw [Function.update_of_ne h]; exact hg_π i
        have hy'_sum : sumThreeCubes y'_val = (a : ZMod (p ^ (k + 1))) := by
          rw [sumThreeCubes_def, ← Fin.sum_univ_three (fun i ↦ (y'_val i) ^ 3),
            Fin.sum_univ_succAbove (fun i ↦ (y'_val i) ^ 3) j₀]
          have h0 : y'_val j₀ =
              z₀ + (p : ZMod (p ^ (k + 1))) ^ k * (u.val : ZMod (p ^ (k + 1))) :=
            Function.update_self _ _ _
          have hs : (∑ j : Fin 2, (y'_val (j₀.succAbove j)) ^ 3) =
              ∑ j : Fin 2, (g (j₀.succAbove j)) ^ 3 :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [y'_val]; rw [Function.update_of_ne (j₀.succAbove_ne j)]
          rw [h0, hs, hu]; dsimp only [b]; ring
        have hy'_nz : (fun i ↦ π₀ (y'_val i)) ≠ 0 := fun h0 ↦
          hi₀ y (by
            have h1 := congr_fun h0 j₀
            change π₀ (y'_val j₀) = 0 at h1
            rwa [← hcomp, hy'_π] at h1)
        refine ⟨⟨y'_val, hy'_sum, hy'_nz⟩, hy'_π, fun j ↦ ?_⟩
        dsimp only [y'_val]; rw [Function.update_of_ne (j₀.succAbove_ne j)]; dsimp only [g]
        have hne : j₀.succAbove j ≠ j₀ := j₀.succAbove_ne j
        simp only [hne, ↓reduceDIte]
        have heq_j : (finSuccAboveEquiv j₀).symm ⟨j₀.succAbove j, hne⟩ = j :=
          (finSuccAboveEquiv j₀).injective (by simp [finSuccAboveEquiv_apply])
        rw [heq_j]
      choose f hf_π hf_coord using hlift
      let F : S_k × (Fin 2 → ZMod p) → S_k1 := fun q ↦ f q.1 q.2
      have hinj : Function.Injective F := by
        rintro ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ heq
        have hy_eq : y₁ = y₂ := Subtype.ext <| funext fun i ↦ by
          have h1 := hf_π y₁ t₁ i; have h2 := hf_π y₂ t₂ i
          rw [show f y₁ t₁ = f y₂ t₂ from heq] at h1; exact h1.symm.trans h2
        subst hy_eq
        refine Prod.ext rfl (funext fun j ↦ ?_)
        have hj1 := hf_coord y₁ t₁ j; have hj2 := hf_coord y₁ t₂ j
        rw [show f y₁ t₁ = f y₁ t₂ from heq, hj2] at hj1
        have hmul_eq : (p : ZMod (p ^ (k + 1))) ^ k * ((t₁ j).val : ZMod (p ^ (k + 1))) =
            (p : ZMod (p ^ (k + 1))) ^ k * ((t₂ j).val : ZMod (p ^ (k + 1))) :=
          add_left_cancel hj1.symm
        have hsub : (p : ZMod (p ^ (k + 1))) ^ k *
            (((t₁ j).val : ZMod (p ^ (k + 1))) - ((t₂ j).val : ZMod (p ^ (k + 1)))) = 0 := by
          rw [mul_sub, hmul_eq, sub_self]
        have hmod :
            π₀ (((t₁ j).val : ZMod (p ^ (k + 1))) - ((t₂ j).val : ZMod (p ^ (k + 1)))) = 0 :=
          (zmod_mul_pow_eq_zero_iff_cast hp (by omega : 1 ≤ k) _).mp hsub
        rw [map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          sub_eq_zero] at hmod
        exact hmod
      have hcard_mul : p ^ 2 * Nat.card S_k ≤ Nat.card S_k1 := by
        have hle := Nat.card_le_card_of_injective F hinj
        rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod p),
          Nat.card_eq_fintype_card (α := Fin 2), ZMod.card p, Fintype.card_fin, mul_comm] at hle
        exact hle
      calc p ^ (2 * (k + 1 - 1)) *
            Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0}
          = p ^ 2 * (p ^ (2 * (k - 1)) *
              Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0}) := by
            rw [Nat.add_sub_cancel, show 2 * k = 2 + 2 * (k - 1) by omega, pow_add, mul_assoc]
        _ ≤ p ^ 2 * Nat.card S_k := Nat.mul_le_mul_left (p ^ 2) ih
        _ ≤ Nat.card S_k1 := hcard_mul
  exact (hbase l hl).trans (Nat.card_le_card_of_injective (fun y ↦ ⟨y.1, y.2.1⟩)
    fun _ _ h ↦ Subtype.ext (congrArg
      (Subtype.val : {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} → _) h))

private lemma zmod_two_cube_lift_exists (b : ZMod 2) :
    ∃ y : Fin 3 → ZMod 2, sumThreeCubes y = b ∧ y ≠ 0 := by
  have h : ∀ x : ZMod 2, ∃ y₀ y₁ y₂ : ZMod 2, y₀ ^ 3 + y₁ ^ 3 + y₂ ^ 3 = x ∧ y₀ ≠ 0 := by decide
  obtain ⟨y₀, y₁, y₂, hsum, hnz⟩ := h b
  exact ⟨![y₀, y₁, y₂], by simpa [sumThreeCubes_def] using hsum, fun h0 ↦ hnz (congr_fun h0 0)⟩

private lemma zmod_five_cube_lift_exists (b : ZMod 5) :
    ∃ y : Fin 3 → ZMod 5, sumThreeCubes y = b ∧ y ≠ 0 := by
  have h : ∀ x : ZMod 5, ∃ y₀ y₁ y₂ : ZMod 5, y₀ ^ 3 + y₁ ^ 3 + y₂ ^ 3 = x ∧ y₀ ≠ 0 := by decide
  obtain ⟨y₀, y₁, y₂, hsum, hnz⟩ := h b
  exact ⟨![y₀, y₁, y₂], by simpa [sumThreeCubes_def] using hsum, fun h0 ↦ hnz (congr_fun h0 0)⟩

private lemma zmod_27_cube_lift_exists (b : ZMod 27)
    (hb : ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) b ≠ 4 ∧
      ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) b ≠ -4) :
    ∃ y : Fin 3 → ZMod 27, sumThreeCubes y = b ∧
      ZMod.castHom (by decide : 3 ∣ 27) (ZMod 3) (y 0) ≠ 0 := by
  have hcheck : ∀ x : ZMod 27,
      ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) x ≠ 4 ∧
        ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) x ≠ -4 →
      ∃ y₀ y₁ y₂ : ZMod 27, y₀ ^ 3 + y₁ ^ 3 + y₂ ^ 3 = x ∧
        ZMod.castHom (by decide : 3 ∣ 27) (ZMod 3) y₀ ≠ 0 := by decide
  obtain ⟨y₀, y₁, y₂, hsum, hnz⟩ := hcheck b hb
  refine ⟨![y₀, y₁, y₂], ?_, hnz⟩
  simpa [sumThreeCubes_def] using hsum

private lemma hensel_lift_p3_step {l : ℕ} (hl : 3 ≤ l)
    {z : ZMod (3 ^ (l + 1))}
    (hz : ZMod.castHom (dvd_pow_self 3 (by omega : l + 1 ≠ 0)) (ZMod 3) z ≠ 0)
    (b : ZMod (3 ^ (l + 1)))
    (hb : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ l)) (ZMod (3 ^ l)) (z ^ 3) =
      ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ l)) (ZMod (3 ^ l)) b) :
    ∃ t : ZMod 3,
      (z + (3 : ZMod (3 ^ (l + 1))) ^ (l - 1) * (t.val : ZMod (3 ^ (l + 1)))) ^ 3 = b := by
  let _ : NeZero (3 ^ (l + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  set π₀ : ZMod (3 ^ (l + 1)) →+* ZMod 3 :=
    ZMod.castHom (dvd_pow_self 3 (by omega : l + 1 ≠ 0)) (ZMod 3)
  obtain ⟨k, hk⟩ := zmod_sub_dvd_of_cast_eq Nat.prime_three (z ^ 3) b hb
  have hpow2 : (3 : ZMod (3 ^ (l + 1))) ^ (2 * (l - 1)) = 0 :=
    zmod_natCast_pow_eq_zero_of_le 3 (by omega)
  have hpow3 : (3 : ZMod (3 ^ (l + 1))) ^ (3 * (l - 1)) = 0 :=
    zmod_natCast_pow_eq_zero_of_le 3 (by omega)
  have hexpand : ∀ t : ZMod 3,
      (z + (3 : ZMod (3 ^ (l + 1))) ^ (l - 1) * (t.val : ZMod (3 ^ (l + 1)))) ^ 3 =
        z ^ 3 + (3 : ZMod (3 ^ (l + 1))) ^ l * (z ^ 2 * (t.val : ZMod (3 ^ (l + 1)))) :=
    fun t ↦ by
      have hp2 : ((3 : ZMod (3 ^ (l + 1))) ^ (l - 1)) ^ 2 = 0 := by
        rw [← pow_mul, mul_comm]; exact hpow2
      have hp3 : ((3 : ZMod (3 ^ (l + 1))) ^ (l - 1)) ^ 3 = 0 := by
        rw [← pow_mul, mul_comm]; exact hpow3
      have hl_succ :
          3 * (3 : ZMod (3 ^ (l + 1))) ^ (l - 1) = (3 : ZMod (3 ^ (l + 1))) ^ l := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hring :
          (z + (3 : ZMod (3 ^ (l + 1))) ^ (l - 1) * (t.val : ZMod (3 ^ (l + 1)))) ^ 3 =
            z ^ 3 +
              (3 * (3 : ZMod (3 ^ (l + 1))) ^ (l - 1)) * (z ^ 2 * (t.val : ZMod (3 ^ (l + 1)))) +
              ((3 : ZMod (3 ^ (l + 1))) ^ (l - 1)) ^ 2 *
                (3 * z * (t.val : ZMod (3 ^ (l + 1))) ^ 2) +
              ((3 : ZMod (3 ^ (l + 1))) ^ (l - 1)) ^ 3 * (t.val : ZMod (3 ^ (l + 1))) ^ 3 := by
        ring
      rw [hring, hl_succ, hp2, hp3]; ring
  have hunit : (π₀ z) ^ 2 ≠ 0 := pow_ne_zero 2 hz
  set u : ZMod 3 := ((π₀ z) ^ 2)⁻¹ * (k : ZMod 3)
  refine ⟨u, ?_⟩
  set w : ZMod (3 ^ (l + 1)) := k - z ^ 2 * (u.val : ZMod (3 ^ (l + 1)))
  have hw0 : π₀ w = 0 := by
    dsimp only [w, u]
    rw [map_sub, map_mul, map_pow, map_intCast, map_natCast, ZMod.natCast_zmod_val,
      ← mul_assoc, mul_inv_cancel₀ hunit, one_mul, sub_self]
  have hw_mul : (3 : ZMod (3 ^ (l + 1))) ^ l * w = 0 := by
    have hdiv : ((3 : ℕ) : ℤ) ∣ ZMod.cast w := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast π₀ (ZMod.cast w),
        ZMod.intCast_zmod_cast, hw0]
    obtain ⟨q, hq⟩ := hdiv
    have hw_eq : w = 3 * (q : ZMod (3 ^ (l + 1))) := by
      rw [← ZMod.intCast_zmod_cast w, hq]; push_cast; rfl
    have hpow : (3 : ZMod (3 ^ (l + 1))) ^ l * 3 = 0 := by
      change ((3 : ℕ) : ZMod (3 ^ (l + 1))) ^ l * ((3 : ℕ) : ZMod (3 ^ (l + 1))) = 0
      rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
    rw [hw_eq, ← mul_assoc, hpow, zero_mul]
  rw [hexpand u, ← sub_eq_zero]
  have hsub :
      z ^ 3 + (3 : ZMod (3 ^ (l + 1))) ^ l * (z ^ 2 * (u.val : ZMod (3 ^ (l + 1)))) - b =
        -((3 : ZMod (3 ^ (l + 1))) ^ l * w) := by
    have h1 :
        z ^ 3 + (3 : ZMod (3 ^ (l + 1))) ^ l * (z ^ 2 * (u.val : ZMod (3 ^ (l + 1)))) - b =
          -((b - z ^ 3) -
            (3 : ZMod (3 ^ (l + 1))) ^ l * (z ^ 2 * (u.val : ZMod (3 ^ (l + 1))))) := by ring
    rw [h1, hk]; dsimp only [w]; ring
  rw [hsub, hw_mul, neg_zero]

private lemma exists_cube_lift_p3 {l : ℕ} (hl : 3 ≤ l) (x₀ : ZMod 27)
    (hx₀ : ZMod.castHom (by decide : 3 ∣ 27) (ZMod 3) x₀ ≠ 0) :
    ∀ b : ZMod (3 ^ l),
      ZMod.castHom (show 27 ∣ 3 ^ l from by
        rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact pow_dvd_pow 3 hl) (ZMod 27) b = x₀ ^ 3 →
      ∃ x : ZMod (3 ^ l), x ^ 3 = b ∧
        ZMod.castHom (dvd_pow_self 3 (by omega : l ≠ 0)) (ZMod 3) x ≠ 0 := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro b hb
    have h27 : b = x₀ ^ 3 := by simpa using hb
    refine ⟨x₀, h27.symm, ?_⟩
    simpa using hx₀
  | succ k hk ih =>
    intro b hb
    let _ : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
    let _ : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero _ (by decide)⟩
    set π₁ : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
      ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
    set π₀ : ZMod (3 ^ (k + 1)) →+* ZMod 3 :=
      ZMod.castHom (dvd_pow_self 3 (by omega : k + 1 ≠ 0)) (ZMod 3)
    set πk₀ : ZMod (3 ^ k) →+* ZMod 3 :=
      ZMod.castHom (dvd_pow_self 3 (by omega : k ≠ 0)) (ZMod 3)
    set π₂₇k : ZMod (3 ^ k) →+* ZMod 27 :=
      ZMod.castHom (show 27 ∣ 3 ^ k from by
        rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact pow_dvd_pow 3 hk) (ZMod 27)
    have hcomp3 : ∀ w : ZMod (3 ^ (k + 1)), πk₀ (π₁ w) = π₀ w := fun w ↦ by
      obtain ⟨u, hu⟩ := ZMod.intCast_surjective w; rw [← hu]; simp [π₁, π₀, πk₀]
    have hcomp27 : ∀ w : ZMod (3 ^ (k + 1)), π₂₇k (π₁ w) =
        ZMod.castHom (show 27 ∣ 3 ^ (k + 1) from by
          rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact pow_dvd_pow 3 (Nat.le_succ k |>.trans' hk))
          (ZMod 27) w := fun w ↦ by
      obtain ⟨u, hu⟩ := ZMod.intCast_surjective w; rw [← hu]; simp [π₁, π₂₇k]
    obtain ⟨xk, hxk_pow, hxk_nz⟩ := ih (π₁ b) (by rw [hcomp27]; exact hb)
    have hsurj : Function.Surjective π₁ := ZMod.castHom_surjective _
    obtain ⟨z, hz_π⟩ := hsurj xk
    have hz₀ : π₀ z ≠ 0 := by rwa [← hz_π, hcomp3 z] at hxk_nz
    have hzb : π₁ (z ^ 3) = π₁ b := by rw [map_pow, hz_π, hxk_pow]
    obtain ⟨t, ht⟩ := hensel_lift_p3_step hk hz₀ b hzb
    refine ⟨z + (3 : ZMod (3 ^ (k + 1))) ^ (k - 1) * (t.val : ZMod (3 ^ (k + 1))), ht, ?_⟩
    have hp0 : π₀ ((3 : ZMod (3 ^ (k + 1))) ^ (k - 1)) = 0 := by
      change π₀ (((3 : ℕ) : ZMod (3 ^ (k + 1))) ^ (k - 1)) = 0
      rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega : k - 1 ≠ 0)]
    rw [map_add, map_mul, hp0, zero_mul, add_zero]
    exact hz₀

private lemma card_hensel_lift_p3 (a : ℤ)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {l : ℕ} (hl : 3 ≤ l) :
    3 ^ (2 * (l - 3)) ≤
      Nat.card {y : Fin 3 → ZMod (3 ^ l) // sumThreeCubes y = (a : ZMod (3 ^ l))} := by
  let _ : NeZero (3 ^ l) := ⟨pow_ne_zero _ (by decide)⟩
  have hb9 : ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) (a : ZMod 27) ≠ 4 ∧
      ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) (a : ZMod 27) ≠ -4 := by
    rw [map_intCast]
    exact ⟨fun h4 ↦ hmod (Or.inl ((ZMod.intCast_eq_intCast_iff a 4 9).mp (by simpa using h4))),
      fun hm4 ↦ hmod (Or.inr ((ZMod.intCast_eq_intCast_iff a (-4) 9).mp (by simpa using hm4)))⟩
  obtain ⟨y₀, hy₀_sum, hy₀_nz⟩ := zmod_27_cube_lift_exists (a : ZMod 27) hb9
  set π₂₇ : ZMod (3 ^ l) →+* ZMod 27 :=
    ZMod.castHom (show 27 ∣ 3 ^ l from by
      rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact pow_dvd_pow 3 hl) (ZMod 27)
  have h27 : π₂₇ 27 = 0 := by rw [map_ofNat]; exact ZMod.natCast_self 27
  have hcast27 : ∀ x : ZMod 27, π₂₇ (x.val : ZMod (3 ^ l)) = x := fun x ↦ by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hstep : ∀ c : Fin (3 ^ (l - 3)) × Fin (3 ^ (l - 3)),
      ∃ y : {y : Fin 3 → ZMod (3 ^ l) // sumThreeCubes y = (a : ZMod (3 ^ l))},
        y.1 1 = ((y₀ 1).val : ZMod (3 ^ l)) + 27 * (c.1.1 : ZMod (3 ^ l)) ∧
        y.1 2 = ((y₀ 2).val : ZMod (3 ^ l)) + 27 * (c.2.1 : ZMod (3 ^ l)) := by
    intro ⟨c₁, c₂⟩
    set y₁ : ZMod (3 ^ l) := ((y₀ 1).val : ZMod (3 ^ l)) + 27 * (c₁.1 : ZMod (3 ^ l))
    set y₂ : ZMod (3 ^ l) := ((y₀ 2).val : ZMod (3 ^ l)) + 27 * (c₂.1 : ZMod (3 ^ l))
    set b : ZMod (3 ^ l) := (a : ZMod (3 ^ l)) - (y₁ ^ 3 + y₂ ^ 3)
    have hb27 : π₂₇ b = y₀ 0 ^ 3 := by
      have hy₀_s : y₀ 0 ^ 3 + y₀ 1 ^ 3 + y₀ 2 ^ 3 = (a : ZMod 27) := by
        simpa [sumThreeCubes_def] using hy₀_sum
      have hπy₁ : π₂₇ y₁ = y₀ 1 := by
        dsimp only [y₁]; rw [map_add, map_mul, h27, zero_mul, add_zero, hcast27]
      have hπy₂ : π₂₇ y₂ = y₀ 2 := by
        dsimp only [y₂]; rw [map_add, map_mul, h27, zero_mul, add_zero, hcast27]
      rw [show b = (a : ZMod (3 ^ l)) - (y₁ ^ 3 + y₂ ^ 3) from rfl,
        map_sub, map_intCast π₂₇ a, map_add, map_pow, map_pow, hπy₁, hπy₂, ← hy₀_s]
      ring
    obtain ⟨y₀', hy₀'_pow, _⟩ := exists_cube_lift_p3 hl (y₀ 0) hy₀_nz b hb27
    refine ⟨⟨![y₀', y₁, y₂], ?_⟩, rfl, rfl⟩
    rw [sumThreeCubes_def]
    change y₀' ^ 3 + y₁ ^ 3 + y₂ ^ 3 = (a : ZMod (3 ^ l))
    rw [hy₀'_pow]; dsimp only [b]; ring
  choose f hf₁ hf₂ using hstep
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hcoord : ∀ (x₁ x₂ : Fin (3 ^ (l - 3))) (z : ZMod (3 ^ l)),
        z + (27 : ZMod (3 ^ l)) * (x₁.1 : ZMod (3 ^ l)) =
          z + (27 : ZMod (3 ^ l)) * (x₂.1 : ZMod (3 ^ l)) → x₁ = x₂ := by
      intro x₁ x₂ z hz
      have hmul : (27 : ZMod (3 ^ l)) * ((x₁.1 : ZMod (3 ^ l)) - (x₂.1 : ZMod (3 ^ l))) = 0 := by
        rw [mul_sub, sub_eq_zero.mpr (add_left_cancel hz)]
      have hdvd : ((3 ^ l : ℕ) : ℤ) ∣ 27 * ((x₁.1 : ℤ) - (x₂.1 : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hmul
      have hdvd' : ((3 ^ (l - 3) : ℕ) : ℤ) ∣ (x₁.1 : ℤ) - (x₂.1 : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, Int.eq_of_mul_eq_mul_left (by norm_num : (27 : ℤ) ≠ 0) ?_⟩
        rw [hq, show ((3 ^ l : ℕ) : ℤ) = 27 * ((3 ^ (l - 3) : ℕ) : ℤ) by
          have : 3 ^ l = 27 * 3 ^ (l - 3) := by
            rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' hl]
          exact_mod_cast this, mul_assoc]
      have hlt₁ : (x₁.1 : ℤ) < (3 ^ (l - 3) : ℕ) := Int.ofNat_lt.mpr x₁.2
      have hlt₂ : (x₂.1 : ℤ) < (3 ^ (l - 3) : ℕ) := Int.ofNat_lt.mpr x₂.2
      obtain ⟨q, hq⟩ := hdvd'
      have hsub_lt : |(x₁.1 : ℤ) - (x₂.1 : ℤ)| < ((3 ^ (l - 3) : ℕ) : ℤ) := by
        rw [abs_sub_lt_iff]; constructor <;> linarith
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : 1 ≤ |q| := Int.one_le_abs hne
        have hpos : (0 : ℤ) < ((3 ^ (l - 3) : ℕ) : ℤ) := by positivity
        have h2 : ((3 ^ (l - 3) : ℕ) : ℤ) ≤ |(x₁.1 : ℤ) - (x₂.1 : ℤ)| := by
          rw [hq, abs_mul, abs_of_pos hpos]; exact le_mul_of_one_le_right hpos.le h1
        linarith
      exact Fin.ext (Int.ofNat.inj (by rw [hq0, mul_zero, sub_eq_zero] at hq; exact hq))
    have h1 := hf₁ c₁; have h1' := hf₁ c₂
    have h2 := hf₂ c₁; have h2' := hf₂ c₂
    rw [heq, h1'] at h1; rw [heq, h2'] at h2
    exact Prod.ext (hcoord c₁.1 c₂.1 ((y₀ 1).val : ZMod (3 ^ l)) h1.symm)
      (hcoord c₁.2 c₂.2 ((y₀ 2).val : ZMod (3 ^ l)) h2.symm)
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_two, ← pow_mul,
    mul_comm (l - 3) 2] at hcard
  exact hcard

private lemma fiberPadicDensity_ge_card_nonzero {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) :
    ((p : ℝ) ^ 2)⁻¹ *
        (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ) ≤
      fiberPadicDensity p a := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine ge_of_tendsto (tendsto_fiberPadicDensity ha hp) (eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
  have heqv : {y : Fin 3 → ZMod (p ^ l) // shiftedCubicForm (a : ZMod (p ^ l)) y = 0} ≃
      {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} :=
    Equiv.subtypeEquivRight fun y ↦ by rw [shiftedCubicForm_def, sub_eq_zero]
  rw [Nat.card_congr heqv]
  have hcard_ge : ((p ^ (2 * (l - 1)) : ℕ) : ℝ) *
      (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ) ≤
      (Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} : ℝ) := by
    exact_mod_cast card_hensel_lift_of_prime hp hp3 a hl
  have hpow : ((p : ℝ) ^ (2 * l))⁻¹ * ((p ^ (2 * (l - 1)) : ℕ) : ℝ) = ((p : ℝ) ^ 2)⁻¹ := by
    push_cast; rw [show 2 * l = 2 + 2 * (l - 1) by omega, pow_add]
    have hp0 := hp_pos.ne'; field_simp
  calc ((p : ℝ) ^ 2)⁻¹ *
        (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ)
      = ((p : ℝ) ^ (2 * l))⁻¹ * (((p ^ (2 * (l - 1)) : ℕ) : ℝ) *
          (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ)) := by
        rw [← mul_assoc, hpow]
    _ ≤ ((p : ℝ) ^ (2 * l))⁻¹ *
        (Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_ge (by positivity)

private lemma fiberPadicDensity_ge_of_not_dvd {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (hndvd : ¬ ((p : ℤ) ∣ 3 * a)) :
    1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p ≤ fiberPadicDensity p a := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦
    hndvd (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0) 3)
  have hzero_not : ∀ y : Fin 3 → ZMod p, sumThreeCubes y = (a : ZMod p) → y ≠ 0 := by
    intro y hy h0; subst h0; simp [sumThreeCubes_def] at hy; exact ha0 hy.symm
  have hcard_eq : Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} =
      Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hzero_not y h⟩⟩)
  have hdens : ((p : ℝ) ^ 2)⁻¹ *
      (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} : ℝ) =
      1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p := by
    rw [localExpSum_prime_eq_card_sub a hp]; have hp0 := hp_pos.ne'; field_simp; ring
  have hge := fiberPadicDensity_ge_card_nonzero ha hp (by omega)
  rwa [hcard_eq, hdens] at hge

private lemma fiberPadicDensity_ge_of_small_prime {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3)
    (hnonempty : Nonempty {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0}) :
    ((p : ℝ) ^ 2)⁻¹ ≤ fiberPadicDensity p a := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpos_card : (1 : ℝ) ≤
      (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ) := by
    exact_mod_cast
      Nat.card_pos (α := {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0})
  have hge := fiberPadicDensity_ge_card_nonzero ha hp hp3
  exact (le_mul_of_one_le_right (by positivity) hpos_card).trans hge

private lemma fiberPadicDensity_ge_of_ge_seven {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) :
    1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p - ((p : ℝ) ^ 2)⁻¹ ≤ fiberPadicDensity p a := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let f : {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} →
      Option {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} :=
    fun y ↦ if h : y.1 = 0 then none else some ⟨y.1, y.2, h⟩
  have hinj : Function.Injective f := by
    intro y₁ y₂ heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exact Subtype.ext (congrArg
        (Subtype.val : {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} → _)
        (Option.some.inj heq))
  have hcard_le :
      Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} ≤
        Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} + 1 := by
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    exact hle
  have hcard_sub :
      (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} : ℝ) - 1 ≤
        (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ) := by
    have : ((Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} : ℝ)) ≤
        (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p) ∧ y ≠ 0} : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith
  have hdens : ((p : ℝ) ^ 2)⁻¹ *
      (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} : ℝ) =
      1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p := by
    rw [localExpSum_prime_eq_card_sub a hp]; have hp0 := hp_pos.ne'; field_simp; ring
  have hmul := mul_le_mul_of_nonneg_left hcard_sub (inv_nonneg.mpr (sq_nonneg (p : ℝ)))
  rw [mul_sub, mul_one, hdens] at hmul
  exact hmul.trans (fiberPadicDensity_ge_card_nonzero ha hp (by omega))

private lemma rpow_neg_half_lt_of_ge_seven {p : ℕ} (hp7 : 7 ≤ p) :
    (p : ℝ) ^ (-(1 : ℝ) / 2) < (100 / 264 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp7_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hsqrt7 : (264 / 100 : ℝ) < Real.sqrt (p : ℝ) := by
    have := Real.sqrt_pos.mpr hp_pos
    nlinarith [Real.sq_sqrt hp_pos.le]
  have hrpow_inv : (p : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (p : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le]; ring_nf
  rw [hrpow_inv, inv_lt_comm₀ (Real.sqrt_pos.mpr hp_pos) (by norm_num), inv_div]
  exact hsqrt7

private lemma fiberPadicDensity_ge_uniform {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {p : ℕ} (hp : p.Prime) :
    (1 / 729 : ℝ) ≤ fiberPadicDensity p a := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨y₀, hy₀_sum, hy₀_nz⟩ := zmod_two_cube_lift_exists (a : ZMod 2)
    have hge := fiberPadicDensity_ge_of_small_prime ha hp (by decide) ⟨⟨y₀, hy₀_sum, hy₀_nz⟩⟩
    norm_num at hge; linarith
  · by_cases hp3 : p = 3
    · subst hp3
      have hev : ∀ᶠ l : ℕ in atTop,
          (1 / 729 : ℝ) ≤ ((3 : ℝ) ^ (2 * l))⁻¹ * (Nat.card {y : Fin 3 → ZMod (3 ^ l) //
            shiftedCubicForm (a : ZMod (3 ^ l)) y = 0} : ℝ) := by
        refine eventually_atTop.mpr ⟨3, fun l hl ↦ ?_⟩
        have heqv : {y : Fin 3 → ZMod (3 ^ l) // shiftedCubicForm (a : ZMod (3 ^ l)) y = 0} ≃
            {y : Fin 3 → ZMod (3 ^ l) // sumThreeCubes y = (a : ZMod (3 ^ l))} :=
          Equiv.subtypeEquivRight fun y ↦ by rw [shiftedCubicForm_def, sub_eq_zero]
        rw [Nat.card_congr heqv]
        have hcard_ge : ((3 ^ (2 * (l - 3)) : ℕ) : ℝ) ≤
            (Nat.card {y : Fin 3 → ZMod (3 ^ l) // sumThreeCubes y = (a : ZMod (3 ^ l))} : ℝ) := by
          exact_mod_cast card_hensel_lift_p3 a hmod hl
        have hpow : ((3 : ℝ) ^ (2 * l))⁻¹ * ((3 ^ (2 * (l - 3)) : ℕ) : ℝ) = (1 / 729 : ℝ) := by
          push_cast; rw [show 2 * l = 6 + 2 * (l - 3) by omega, pow_add]; norm_num; field_simp
        calc (1 / 729 : ℝ) = ((3 : ℝ) ^ (2 * l))⁻¹ * ((3 ^ (2 * (l - 3)) : ℕ) : ℝ) := hpow.symm
          _ ≤ ((3 : ℝ) ^ (2 * l))⁻¹ *
              (Nat.card {y : Fin 3 → ZMod (3 ^ l) // sumThreeCubes y = (a : ZMod (3 ^ l))} : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_ge (by positivity)
      exact ge_of_tendsto (tendsto_fiberPadicDensity ha hp) hev
    · by_cases hp5 : p = 5
      · subst hp5
        obtain ⟨y₀, hy₀_sum, hy₀_nz⟩ := zmod_five_cube_lift_exists (a : ZMod 5)
        have hge := fiberPadicDensity_ge_of_small_prime ha hp (by decide) ⟨⟨y₀, hy₀_sum, hy₀_nz⟩⟩
        norm_num at hge; linarith
      · have hp7 : 7 ≤ p := by
          have h2 := hp.two_le; by_contra! hlt; interval_cases p <;> simp_all +decide
        have hp7_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
        have hinv_lt := rpow_neg_half_lt_of_ge_seven hp7
        have heq_norm : ((p : ℝ) ^ 3)⁻¹ * |localExpSum a p| =
            (p : ℝ)⁻¹ * (((p : ℝ) ^ 2)⁻¹ * |localExpSum a p|) := by
          have hp0 := hp_pos.ne'; field_simp
        by_cases hdvd : (p : ℤ) ∣ 3 * a
        · have hdens := fiberPadicDensity_ge_of_ge_seven ha hp hp7
          have hweil := abs_normedLocalExpSum_prime_le_of_dvd_of_ne_three hp hp3 hdvd
          rw [normedLocalExpSum_def, abs_mul,
            abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos))] at hweil
          have hT : |((p : ℝ) ^ 3)⁻¹ * localExpSum a p| ≤ 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hp_pos 3)), heq_norm]
            refine (mul_le_mul_of_nonneg_left hweil (by positivity)).trans ?_
            have h1 : (p : ℝ)⁻¹ * (2 * ((p : ℝ) ^ ((1 : ℝ) / 2) - (p : ℝ) ^ (-(1 : ℝ) / 2))) ≤
                (p : ℝ)⁻¹ * (2 * (p : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.rpow_nonneg hp_pos.le (-(1 : ℝ) / 2)]) (by positivity)
            refine h1.trans (le_of_eq ?_)
            rw [show (p : ℝ)⁻¹ * (2 * (p : ℝ) ^ ((1 : ℝ) / 2)) =
                2 * ((p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2)) by
              rw [Real.rpow_neg_one]; ring, ← Real.rpow_add hp_pos]
            norm_num
          have hp2_inv : ((p : ℝ) ^ 2)⁻¹ ≤ (1 / 49 : ℝ) := by
            rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hp_pos)]; nlinarith
          have hneg := (abs_le.mp hT).1
          linarith
        · have hdens := fiberPadicDensity_ge_of_not_dvd ha hp hp7 hdvd
          have hweil := abs_normedLocalExpSum_prime_le_of_not_dvd hp hdvd
          rw [normedLocalExpSum_def, abs_mul,
            abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos))] at hweil
          have hT : |((p : ℝ) ^ 3)⁻¹ * localExpSum a p| ≤
              (6 + 2 * (100 / 264 : ℝ)) / (p : ℝ) := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hp_pos 3)), heq_norm, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (hweil.trans (by linarith)) (by positivity)
          have hdiv7 : (6 + 2 * (100 / 264 : ℝ)) / (p : ℝ) ≤ (6 + 2 * (100 / 264 : ℝ)) / 7 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp7_r
          have hneg := (abs_le.mp hT).1
          linarith

/-- Strict positivity $0 < \sigma_{p,a}$ for $a \ne 0$, $a \not\equiv \pm 4 \pmod 9$, and
prime $p$. -/
theorem fiberPadicDensity_pos {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {p : ℕ} (hp : p.Prime) :
    0 < fiberPadicDensity p a :=
  lt_of_lt_of_le (by norm_num) (fiberPadicDensity_ge_uniform ha hmod hp)

/-- Strict positivity $0 < \gamma_p(a)$ for $a \ne 0$, $a \not\equiv \pm 4 \pmod 9$, and
prime $p$. -/
theorem eulerFactorGamma_pos {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {p : ℕ} (hp : p.Prime) :
    0 < eulerFactorGamma p a := by
  rw [eulerFactorGamma_eq_fiberPadicDensity_mul ha hp]
  exact mul_pos (fiberPadicDensity_pos ha hmod hp)
    (lt_trans (by norm_num) (mollifierFactor_prime_bounds a hp).1)

/-! ### 2. Uniform Lower Bounds on Local Euler Factors $\gamma_p(a)$ -/

private lemma rpow_le_one_sub_mul_of_le_one {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hC0 : 0 ≤ C) (hCr : 2 * C * r ≤ 1) : (1 - r) ^ (2 * C) ≤ 1 - C * r := by
  have h1r : 0 < 1 - r := by linarith
  have hlog : Real.log (1 - r) ≤ -r := by
    have := Real.log_le_sub_one_of_pos h1r; linarith
  have h1 : Real.log ((1 - r) ^ (2 * C)) ≤ -(2 * C * r) := by
    rw [Real.log_rpow h1r]
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * C)]
  have hpow_pos : 0 < (1 - r) ^ (2 * C) := Real.rpow_pos_of_pos h1r _
  rw [← Real.exp_log hpow_pos]
  refine (Real.exp_le_exp.mpr h1).trans ?_
  have hCr0 : 0 ≤ C * r := mul_nonneg hC0 hr0
  have hx1 : 0 < 1 + 2 * C * r := by linarith
  have hle_inv : Real.exp (-(2 * C * r)) ≤ (1 + 2 * C * r)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) hx1, ← Real.exp_neg, neg_neg]
    linarith [Real.add_one_le_exp (2 * C * r)]
  refine hle_inv.trans ?_
  rw [inv_le_iff_one_le_mul₀ hx1]
  have hsq : 0 ≤ 2 * (C * r) * (1 - 2 * (C * r)) := by nlinarith
  nlinarith

private lemma one_sub_rpow_2000_le_inv_72900 {r : ℝ} (hr0 : (1 / 121 : ℝ) ≤ r) (hr1 : r < 1) :
    (1 - r) ^ (2000 : ℝ) ≤ (1 / 72900 : ℝ) := by
  have h1r : 0 < 1 - r := by linarith
  have hle : 1 - r ≤ Real.exp (-(1 / 121 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 121 : ℝ))]
  have hpow : (1 - r) ^ (2000 : ℝ) ≤ Real.exp (-(2000 / 121 : ℝ)) := by
    calc (1 - r) ^ (2000 : ℝ)
        ≤ (Real.exp (-(1 / 121 : ℝ))) ^ (2000 : ℝ) :=
          Real.rpow_le_rpow h1r.le hle (by norm_num)
      _ = Real.exp (-(2000 / 121 : ℝ)) := by
          rw [← Real.exp_mul]; congr 1; ring
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hexp_half 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hexp16 : (72900 : ℝ) ≤ Real.exp (2000 / 121 : ℝ) := by
    have hnum : (72900 : ℝ) ≤ (9 / 4 : ℝ) ^ (16 : ℕ) := by norm_num
    have hpow16 : (9 / 4 : ℝ) ^ (16 : ℕ) ≤ Real.exp (16 : ℕ) := by
      simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) hexp1 16
    exact hnum.trans (hpow16.trans (Real.exp_le_exp.mpr (by norm_num)))
  refine hpow.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num),
    show (1 / 72900 : ℝ)⁻¹ = 72900 by norm_num]
  exact hexp16

private lemma eulerFactorGamma_ge_small_const {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {p : ℕ} (hp : p.Prime) :
    (1 / 72900 : ℝ) ≤ eulerFactorGamma p a := by
  rw [eulerFactorGamma_eq_fiberPadicDensity_mul ha hp]
  have h1 := fiberPadicDensity_ge_uniform ha hmod hp
  have h2 := (mollifierFactor_prime_bounds a hp).1
  nlinarith

/-- Lower bound $(1 - p^{-2})^{2000} \le \gamma_p(a)$ when $a \ne 0$, $a \not\equiv \pm 4 \pmod 9$,
and $p \nmid 3a$. -/
theorem eulerFactorGamma_ge_of_not_dvd {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ ((p : ℤ) ∣ 3 * a)) :
    (1 - ((p : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) ≤ eulerFactorGamma p a := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h1r : 0 < 1 - ((p : ℝ) ^ 2)⁻¹ := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  by_cases hp13 : 13 ≤ p
  · rw [eulerFactorGamma_eq_fiberPadicDensity_mul ha hp]
    have hp7 : 7 ≤ p := by omega
    simp only [hp7, ↓reduceIte]
    have hdens := fiberPadicDensity_ge_of_not_dvd ha hp hp7 hndvd
    have hmolf := (mollifierFactor_prime_bounds a hp).1
    simp only [hp7, ↓reduceIte] at hmolf
    have hsq_eq :
        (1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) =
          1 - ((p : ℝ) ^ 2)⁻¹ * (normedLocalExpSum a p) ^ 2 := by
      rw [normedLocalExpSum_def]; have hp0 := hp_pos.ne'; field_simp; ring
    have hweil := abs_normedLocalExpSum_prime_le_of_not_dvd hp hndvd
    have hp7_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
    have hrpow : (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hnorm_le : |normedLocalExpSum a p| ≤ 8 := by linarith
    have hnorm_sq : (normedLocalExpSum a p) ^ 2 ≤ 64 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (normedLocalExpSum a p)]
    have hge_sub : 1 - 64 * ((p : ℝ) ^ 2)⁻¹ ≤
        fiberPadicDensity p a * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) := by
      calc 1 - 64 * ((p : ℝ) ^ 2)⁻¹
          ≤ 1 - ((p : ℝ) ^ 2)⁻¹ * (normedLocalExpSum a p) ^ 2 := by
            have : ((p : ℝ) ^ 2)⁻¹ * (normedLocalExpSum a p) ^ 2 ≤ 64 * ((p : ℝ) ^ 2)⁻¹ :=
              (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)).trans (le_of_eq (mul_comm _ _))
            linarith
        _ = (1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) *
              (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) := hsq_eq.symm
        _ ≤ fiberPadicDensity p a * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) :=
            mul_le_mul_of_nonneg_right hdens (by linarith)
    have h128 : 2 * (64 : ℝ) * ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
      have hp13_r : (13 : ℝ) ≤ p := by exact_mod_cast hp13
      have hsq : (169 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      rw [← div_eq_mul_inv, div_le_one (sq_pos_of_pos hp_pos)]
      linarith
    have hrpow_le := rpow_le_one_sub_mul_of_le_one (r := ((p : ℝ) ^ 2)⁻¹) (C := 64)
      (by positivity) (by linarith) (by norm_num) h128
    have h2000_le : (1 - ((p : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) ≤
        (1 - ((p : ℝ) ^ 2)⁻¹) ^ (2 * (64 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge h1r
        (by linarith [show 0 ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]) (by norm_num)
    exact (h2000_le.trans hrpow_le).trans hge_sub
  · have hp11 : p ≤ 11 := by
      have h12 : p ≠ 12 := fun h12 ↦ by subst h12; exact absurd hp (by decide)
      omega
    have hinv : (1 / 121 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by
      have hp2_le : (p : ℝ) ^ 2 ≤ 121 := by
        have : (p : ℝ) ≤ 11 := by exact_mod_cast hp11
        nlinarith
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hp2_le
    exact (one_sub_rpow_2000_le_inv_72900 hinv (by linarith)).trans
      (eulerFactorGamma_ge_small_const ha hmod hp)

/-- Lower bound $(1 - p^{-1})^{2000} \le \gamma_p(a)$ when $a \ne 0$, $a \not\equiv \pm 4 \pmod 9$,
and $p \mid 3a$. -/
theorem eulerFactorGamma_ge_of_dvd {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ 3 * a) :
    (1 - (p : ℝ)⁻¹) ^ (2000 : ℝ) ≤ eulerFactorGamma p a := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1r : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
    linarith
  by_cases hp79 : 79 ≤ p
  · rw [eulerFactorGamma_eq_fiberPadicDensity_mul ha hp]
    have hp7 : 7 ≤ p := by omega
    simp only [hp7, ↓reduceIte]
    have hdens := fiberPadicDensity_ge_of_ge_seven ha hp hp7
    have hweil := abs_normedLocalExpSum_prime_le_of_dvd hp hdvd
    rw [normedLocalExpSum_def, abs_mul,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos))] at hweil
    have hT : |((p : ℝ) ^ 3)⁻¹ * localExpSum a p| ≤ 6 * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
      have heq : ((p : ℝ) ^ 3)⁻¹ * |localExpSum a p| =
          (p : ℝ)⁻¹ * (((p : ℝ) ^ 2)⁻¹ * |localExpSum a p|) := by
        have hp0 := hp_pos.ne'; field_simp
      rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hp_pos 3)), heq]
      refine (mul_le_mul_of_nonneg_left hweil (by positivity)).trans (le_of_eq ?_)
      rw [show (p : ℝ)⁻¹ * (6 * (p : ℝ) ^ ((1 : ℝ) / 2)) =
          6 * ((p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2)) by
        rw [Real.rpow_neg_one]; ring, ← Real.rpow_add hp_pos]
      norm_num
    have hmolf := mollifierFactor_prime_bounds a hp
    simp only [hp7, ↓reduceIte] at hmolf
    have hprod_ge :
        (1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p - ((p : ℝ) ^ 2)⁻¹) *
            (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) ≤
          fiberPadicDensity p a * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) :=
      mul_le_mul_of_nonneg_right hdens (by linarith [hmolf.1])
    have hT_sq : (((p : ℝ) ^ 3)⁻¹ * localExpSum a p) ^ 2 ≤ 36 * (p : ℝ)⁻¹ := by
      have h1 : |((p : ℝ) ^ 3)⁻¹ * localExpSum a p| ^ 2 ≤ (6 * (p : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hT 2
      rw [sq_abs] at h1
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_mul_natCast hp_pos.le,
        show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one]
      norm_num
    have hsub_eq :
        (1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p - ((p : ℝ) ^ 2)⁻¹) *
            (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) =
          1 - (((p : ℝ) ^ 3)⁻¹ * localExpSum a p) ^ 2 -
            ((p : ℝ) ^ 2)⁻¹ * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) := by ring
    have hp2_le : ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (sq_pos_of_pos hp_pos) hp_pos]; nlinarith
    have hge_38 : 1 - 38 * (p : ℝ)⁻¹ ≤
        fiberPadicDensity p a * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) := by
      have h1 : ((p : ℝ) ^ 2)⁻¹ * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) ≤
          (p : ℝ)⁻¹ * (199 / 100 : ℝ) :=
        mul_le_mul hp2_le hmolf.2.le (by linarith [hmolf.1]) (inv_nonneg.mpr hp_pos.le)
      calc 1 - 38 * (p : ℝ)⁻¹
          ≤ 1 - 36 * (p : ℝ)⁻¹ - (p : ℝ)⁻¹ * (199 / 100 : ℝ) := by
            have : (p : ℝ)⁻¹ ≥ 0 := inv_nonneg.mpr hp_pos.le; linarith
        _ ≤ 1 - (((p : ℝ) ^ 3)⁻¹ * localExpSum a p) ^ 2 -
              ((p : ℝ) ^ 2)⁻¹ * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) := by linarith
        _ = _ := hsub_eq.symm
        _ ≤ _ := hprod_ge
    have h76 : 2 * (38 : ℝ) * (p : ℝ)⁻¹ ≤ 1 := by
      have hp79_r : (79 : ℝ) ≤ p := by exact_mod_cast hp79
      rw [← div_eq_mul_inv, div_le_one hp_pos]
      linarith
    have hrpow_le := rpow_le_one_sub_mul_of_le_one (r := (p : ℝ)⁻¹) (C := 38)
      (by positivity) (by linarith) (by norm_num) h76
    have h2000_le : (1 - (p : ℝ)⁻¹) ^ (2000 : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ (2 * (38 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge h1r (by linarith [inv_nonneg.mpr hp_pos.le]) (by norm_num)
    exact (h2000_le.trans hrpow_le).trans hge_38
  · have hp78 : p ≤ 78 := by omega
    have hinv : (1 / 121 : ℝ) ≤ (p : ℝ)⁻¹ := by
      have hp121 : (p : ℝ) ≤ 121 := by
        have : (p : ℝ) ≤ 78 := by exact_mod_cast hp78
        linarith
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) hp_pos hp121
    exact (one_sub_rpow_2000_le_inv_72900 hinv (by linarith)).trans
      (eulerFactorGamma_ge_small_const ha hmod hp)

/-- Uniform local Euler factor lower bounds: there exists an absolute constant $C > 0$ such that
for all $a \ne 0$, $a \not\equiv \pm 4 \pmod 9$, and prime $p$,
$(1 - p^{-2})^C \le \gamma_p(a)$ when $p \nmid 3a$ and $(1 - p^{-1})^C \le \gamma_p(a)$ when
$p \mid 3a$. -/
theorem exists_pos_eulerFactorGamma_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : ℤ}, a ≠ 0 → ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) →
        ∀ {p : ℕ}, p.Prime →
          ((¬ ((p : ℤ) ∣ 3 * a) → (1 - ((p : ℝ) ^ 2)⁻¹) ^ C ≤ eulerFactorGamma p a) ∧
            ((p : ℤ) ∣ 3 * a → (1 - (p : ℝ)⁻¹) ^ C ≤ eulerFactorGamma p a)) :=
  ⟨2000, by norm_num, fun {_} ha hmod {_} hp ↦
    ⟨fun hndvd ↦ eulerFactorGamma_ge_of_not_dvd ha hmod hp hndvd,
      fun hdvd ↦ eulerFactorGamma_ge_of_dvd ha hmod hp hdvd⟩⟩

end Papers.arxiv_2304_08674
