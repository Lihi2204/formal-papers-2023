module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dan Zhang and Staal A. Vinterbo, "A New Family of Perfect Polyphase Sequences with Low
   Cross-Correlation", arXiv:2308.04837 (v1), https://arxiv.org/abs/2308.04837v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_04837.Correlation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Generalized Frank Sequences and Master Cross-Correlation Formula

Base-$N$ two-digit decomposition on $\mathbb{Z}/N^2\mathbb{Z}$ (`ZMod (N ^ 2)`), generalized Frank
polyphase sequences, the exact cross-correlation identity between any two generalized Frank
sequences, and Kumar–Scholtz–Welch perfection (Lemma 4):

1. **Base-$N$ digit decomposition on `ZMod (N ^ 2)`**:
   `Papers.arxiv_2308_04837.lowDigit` ($t_1 = t \bmod N$), `Papers.arxiv_2308_04837.highDigit`
   ($t_2 = \lfloor t / N \rfloor$), `Papers.arxiv_2308_04837.combineDigits` ($t_1 + N \cdot t_2$),
   the canonical equivalence
   `Papers.arxiv_2308_04837.digitsEquiv : ZMod (N ^ 2) ≃ ZMod N × ZMod N`,
   and modular addition carry laws (`Papers.arxiv_2308_04837.wrapCarry`,
   `Papers.arxiv_2308_04837.lowDigit_add`, `Papers.arxiv_2308_04837.highDigit_add`).
2. **Generalized Frank sequences and master cross-correlation identity**:
   `Papers.arxiv_2308_04837.generalizedFrankSeq`
   ($s(t) = \omega_{N^2}^{N \cdot t_2 \pi(t_1) + \sigma(t_1)}$), polyphase membership
   `Papers.arxiv_2308_04837.isPolyphaseSequence_generalizedFrankSeq`, and the exact closed-form
   cross-correlation formula `Papers.arxiv_2308_04837.periodicCrossCorr_generalizedFrankSeq`.
3. **Perfection of generalized Frank sequences (Lemma 4)**:
   `Papers.arxiv_2308_04837.isPerfectSequence_generalizedFrankSeq` and
   `Papers.arxiv_2308_04837.isPerfectSequence_generalizedFrankSeq_perm`, together with
   `Papers.arxiv_2308_04837.not_isPerfectSequence_of_base_root` showing why a primitive $N^2$-th
   (rather than $N$-th) root of unity is required in the exponent formula.

## Main declarations

* `Papers.arxiv_2308_04837.lowDigit`, `Papers.arxiv_2308_04837.highDigit`,
  `Papers.arxiv_2308_04837.combineDigits`, `Papers.arxiv_2308_04837.digitsEquiv`,
  `Papers.arxiv_2308_04837.wrapCarry`, `Papers.arxiv_2308_04837.lowDigit_add`,
  `Papers.arxiv_2308_04837.highDigit_add`: base-$N$ two-digit arithmetic on `ZMod (N ^ 2)`.
* `Papers.arxiv_2308_04837.generalizedFrankSeq`,
  `Papers.arxiv_2308_04837.generalizedFrankSeq_def`,
  `Papers.arxiv_2308_04837.generalizedFrankSeq_apply`,
  `Papers.arxiv_2308_04837.norm_generalizedFrankSeq_apply`,
  `Papers.arxiv_2308_04837.isPolyphaseSequence_generalizedFrankSeq`: generalized Frank sequences
  and polyphase unit-amplitude properties.
* `Papers.arxiv_2308_04837.frankCrossTerm`,
  `Papers.arxiv_2308_04837.norm_frankCrossTerm_apply`,
  `Papers.arxiv_2308_04837.periodicCrossCorr_generalizedFrankSeq`,
  `Papers.arxiv_2308_04837.periodicCrossCorr_generalizedFrankSeq_combineDigits`: master periodic
  cross-correlation identity.
* `Papers.arxiv_2308_04837.isPerfectSequence_generalizedFrankSeq`,
  `Papers.arxiv_2308_04837.isPerfectSequence_generalizedFrankSeq_perm`,
  `Papers.arxiv_2308_04837.not_isPerfectSequence_of_base_root`: Lemma 4
  and primitive-root order verification.

## Source correspondence

* Section 2.2 (`main-final.tex`, lines 301--318) and Section 3
  (lines 385--406): all declarations in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04837

/-! ### Base-$N$ Two-Digit Decomposition on `ZMod (N ^ 2)` -/

section DigitDecomposition

/-- Low base-$N$ digit $t_1 \in \mathbb{Z}/N\mathbb{Z}$ of $t \in \mathbb{Z}/N^2\mathbb{Z}$
($t = t_1 + N \cdot t_2$ with $0 \le t_1, t_2 < N$). -/
def lowDigit (N : ℕ) (t : ZMod (N ^ 2)) : ZMod N :=
  ((t.val % N : ℕ) : ZMod N)

/-- Definitional unfolding lemma for `Papers.arxiv_2308_04837.lowDigit`. -/
theorem lowDigit_def (N : ℕ) (t : ZMod (N ^ 2)) :
    lowDigit N t = ((t.val % N : ℕ) : ZMod N) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2308_04837.lowDigit`. -/
@[grind =]
theorem lowDigit_apply (N : ℕ) (t : ZMod (N ^ 2)) :
    lowDigit N t = ((t.val % N : ℕ) : ZMod N) := by
  rfl

/-- High base-$N$ digit $t_2 \in \mathbb{Z}/N\mathbb{Z}$ of $t \in \mathbb{Z}/N^2\mathbb{Z}$
($t = t_1 + N \cdot t_2$ with $0 \le t_1, t_2 < N$). -/
def highDigit (N : ℕ) (t : ZMod (N ^ 2)) : ZMod N :=
  ((t.val / N : ℕ) : ZMod N)

/-- Definitional unfolding lemma for `Papers.arxiv_2308_04837.highDigit`. -/
theorem highDigit_def (N : ℕ) (t : ZMod (N ^ 2)) :
    highDigit N t = ((t.val / N : ℕ) : ZMod N) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2308_04837.highDigit`. -/
@[grind =]
theorem highDigit_apply (N : ℕ) (t : ZMod (N ^ 2)) :
    highDigit N t = ((t.val / N : ℕ) : ZMod N) := by
  rfl

/-- Recombine low digit `t₁ : ZMod N` and high digit `t₂ : ZMod N` into
`t₁ + N * t₂ : ZMod (N ^ 2)`. -/
def combineDigits (N : ℕ) (t₁ t₂ : ZMod N) : ZMod (N ^ 2) :=
  ((t₁.val + t₂.val * N : ℕ) : ZMod (N ^ 2))

/-- Definitional unfolding lemma for `Papers.arxiv_2308_04837.combineDigits`. -/
theorem combineDigits_def (N : ℕ) (t₁ t₂ : ZMod N) :
    combineDigits N t₁ t₂ = ((t₁.val + t₂.val * N : ℕ) : ZMod (N ^ 2)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2308_04837.combineDigits`. -/
@[grind =]
theorem combineDigits_apply (N : ℕ) (t₁ t₂ : ZMod N) :
    combineDigits N t₁ t₂ = ((t₁.val + t₂.val * N : ℕ) : ZMod (N ^ 2)) := by
  rfl

private lemma combineDigits_lt (N : ℕ) [NeZero N] (t₁ t₂ : ZMod N) :
    t₁.val + t₂.val * N < N ^ 2 := by
  have h1 : t₁.val < N := ZMod.val_lt t₁
  have h2 : t₂.val + 1 ≤ N := ZMod.val_lt t₂
  calc t₁.val + t₂.val * N
      < N + t₂.val * N := Nat.add_lt_add_right h1 _
    _ = (t₂.val + 1) * N := by ring
    _ ≤ N * N := Nat.mul_le_mul_right N h2
    _ = N ^ 2 := (sq N).symm

/-- Canonical integer representative of `combineDigits N t₁ t₂`. -/
theorem val_combineDigits (N : ℕ) [NeZero N] (t₁ t₂ : ZMod N) :
    (combineDigits N t₁ t₂).val = t₁.val + t₂.val * N := by
  rw [combineDigits_apply]
  exact ZMod.val_cast_of_lt (combineDigits_lt N t₁ t₂)

/-- Extracting the low digit of `combineDigits N t₁ t₂` recovers `t₁`. -/
@[simp]
theorem lowDigit_combineDigits (N : ℕ) [NeZero N] (t₁ t₂ : ZMod N) :
    lowDigit N (combineDigits N t₁ t₂) = t₁ := by
  rw [lowDigit_apply, val_combineDigits, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (ZMod.val_lt t₁), ZMod.natCast_zmod_val]

/-- Extracting the high digit of `combineDigits N t₁ t₂` recovers `t₂`. -/
@[simp]
theorem highDigit_combineDigits (N : ℕ) [NeZero N] (t₁ t₂ : ZMod N) :
    highDigit N (combineDigits N t₁ t₂) = t₂ := by
  rw [highDigit_apply, val_combineDigits, Nat.add_mul_div_right _ _ (NeZero.pos N),
    Nat.div_eq_of_lt (ZMod.val_lt t₁), zero_add, ZMod.natCast_zmod_val]

/-- Recombining `lowDigit N t` and `highDigit N t` recovers `t : ZMod (N ^ 2)`. -/
@[simp]
theorem combineDigits_lowDigit_highDigit (N : ℕ) [NeZero N] (t : ZMod (N ^ 2)) :
    combineDigits N (lowDigit N t) (highDigit N t) = t := by
  have hN : 0 < N := NeZero.pos N
  have h1 : (lowDigit N t).val = t.val % N := by
    rw [lowDigit_apply]
    exact ZMod.val_cast_of_lt (Nat.mod_lt _ hN)
  have hdiv_lt : t.val / N < N := by
    have ht : t.val < N * N := by
      simpa [sq] using ZMod.val_lt t
    exact Nat.div_lt_of_lt_mul ht
  have h2 : (highDigit N t).val = t.val / N := by
    rw [highDigit_apply]
    exact ZMod.val_cast_of_lt hdiv_lt
  rw [combineDigits_apply, h1, h2]
  have hdecomp : t.val % N + (t.val / N) * N = t.val := by
    rw [add_comm, mul_comm]
    exact Nat.div_add_mod t.val N
  rw [hdecomp, ZMod.natCast_zmod_val]

/-- Canonical base-$N$ two-digit bijection `ZMod (N ^ 2) ≃ ZMod N × ZMod N`. -/
def digitsEquiv (N : ℕ) [NeZero N] : ZMod (N ^ 2) ≃ ZMod N × ZMod N where
  toFun t := (lowDigit N t, highDigit N t)
  invFun p := combineDigits N p.1 p.2
  left_inv t := combineDigits_lowDigit_highDigit N t
  right_inv p := Prod.ext (lowDigit_combineDigits N p.1 p.2) (highDigit_combineDigits N p.1 p.2)

/-- Forward evaluation of `Papers.arxiv_2308_04837.digitsEquiv`. -/
@[simp]
theorem digitsEquiv_apply (N : ℕ) [NeZero N] (t : ZMod (N ^ 2)) :
    digitsEquiv N t = (lowDigit N t, highDigit N t) := by
  rfl

/-- Inverse evaluation of `Papers.arxiv_2308_04837.digitsEquiv`. -/
@[simp]
theorem digitsEquiv_symm_apply (N : ℕ) [NeZero N] (p : ZMod N × ZMod N) :
    (digitsEquiv N).symm p = combineDigits N p.1 p.2 := by
  rfl

/-- Modular wrap-around carry indicator $\delta_{t_1, \tau_1} \in \mathbb{Z}/N\mathbb{Z}$:
`1` if `N ≤ t₁.val + τ₁.val` and `0` otherwise. -/
def wrapCarry (N : ℕ) (t₁ τ₁ : ZMod N) : ZMod N :=
  if N ≤ t₁.val + τ₁.val then 1 else 0

/-- Definitional unfolding lemma for `Papers.arxiv_2308_04837.wrapCarry`. -/
theorem wrapCarry_def (N : ℕ) (t₁ τ₁ : ZMod N) :
    wrapCarry N t₁ τ₁ = if N ≤ t₁.val + τ₁.val then 1 else 0 := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2308_04837.wrapCarry`. -/
@[grind =]
theorem wrapCarry_apply (N : ℕ) (t₁ τ₁ : ZMod N) :
    wrapCarry N t₁ τ₁ = if N ≤ t₁.val + τ₁.val then 1 else 0 := by
  rfl

/-- Zero shift produces zero wrap-around carry. -/
@[simp]
theorem wrapCarry_zero_right (N : ℕ) [NeZero N] (t₁ : ZMod N) :
    wrapCarry N t₁ 0 = 0 := by
  rw [wrapCarry_apply, ZMod.val_zero, add_zero]
  have hnot : ¬ N ≤ t₁.val := Nat.not_le_of_lt (ZMod.val_lt t₁)
  simp [hnot]

private lemma natCast_mul_eq_mod_mul (N M : ℕ) :
    ((M * N : ℕ) : ZMod (N ^ 2)) = (((M % N) * N : ℕ) : ZMod (N ^ 2)) := by
  have hdiv : M = M % N + N * (M / N) := (Nat.mod_add_div M N).symm
  have hmul : M * N = (M % N) * N + (M / N) * (N ^ 2) := by
    calc M * N = (M % N + N * (M / N)) * N := congrArg (· * N) hdiv
      _ = (M % N) * N + (M / N) * (N ^ 2) := by ring
  rw [hmul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

/-- Digit decomposition of cyclic addition `t + τ` in `ZMod (N ^ 2)`. -/
theorem add_eq_combineDigits (N : ℕ) [NeZero N] (t τ : ZMod (N ^ 2)) :
    t + τ = combineDigits N (lowDigit N t + lowDigit N τ)
      (highDigit N t + highDigit N τ + wrapCarry N (lowDigit N t) (lowDigit N τ)) := by
  set t₁ := lowDigit N t
  set t₂ := highDigit N t
  set τ₁ := lowDigit N τ
  set τ₂ := highDigit N τ
  have ht : t = combineDigits N t₁ t₂ := (combineDigits_lowDigit_highDigit N t).symm
  have hτ : τ = combineDigits N τ₁ τ₂ := (combineDigits_lowDigit_highDigit N τ).symm
  have hsum_lhs : t + τ =
      (((t₁.val + τ₁.val) + (t₂.val + τ₂.val) * N : ℕ) : ZMod (N ^ 2)) := by
    conv_lhs => rw [ht, hτ, combineDigits_apply, combineDigits_apply]
    push_cast
    ring
  rw [hsum_lhs, combineDigits_apply]
  by_cases hwrap : N ≤ t₁.val + τ₁.val
  · have hw : wrapCarry N t₁ τ₁ = 1 := by simp [wrapCarry_apply, hwrap]
    have hlt_sub : t₁.val + τ₁.val - N < N := by
      have ht1 : t₁.val < N := ZMod.val_lt t₁
      have hτ1 : τ₁.val < N := ZMod.val_lt τ₁
      omega
    have hlow_val : (t₁ + τ₁).val = t₁.val + τ₁.val - N := by
      rw [ZMod.val_add, Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt hlt_sub]
    have hhigh_val : (t₂ + τ₂ + wrapCarry N t₁ τ₁).val = (t₂.val + τ₂.val + 1) % N := by
      rw [hw, ZMod.val_add, ZMod.val_add, Nat.mod_add_mod]
      by_cases hN1 : N = 1
      · subst hN1
        have h10 : (1 : ZMod 1).val = 0 := Subsingleton.elim (1 : ZMod 1) 0 ▸ ZMod.val_zero
        rw [h10]
        simp
      · have h1N : 1 < N := by omega
        have h1val : (1 : ZMod N).val = 1 := by
          simpa only [Nat.cast_one] using ZMod.val_cast_of_lt h1N
        rw [h1val]
    have hnat : (t₁.val + τ₁.val) + (t₂.val + τ₂.val) * N =
        (t₁ + τ₁).val + (t₂.val + τ₂.val + 1) * N := by
      rw [hlow_val]
      zify [hwrap]
      ring
    rw [hnat, hhigh_val, Nat.cast_add, Nat.cast_add,
      natCast_mul_eq_mod_mul N (t₂.val + τ₂.val + 1)]
  · have hw : wrapCarry N t₁ τ₁ = 0 := by simp [wrapCarry_apply, hwrap]
    have hlow_val : (t₁ + τ₁).val = t₁.val + τ₁.val := by
      rw [ZMod.val_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge hwrap)
    have hhigh_val : (t₂ + τ₂ + wrapCarry N t₁ τ₁).val = (t₂.val + τ₂.val) % N := by
      rw [hw, add_zero, ZMod.val_add]
    rw [hlow_val, hhigh_val, Nat.cast_add, Nat.cast_add,
      natCast_mul_eq_mod_mul N (t₂.val + τ₂.val)]
    push_cast
    rfl

/-- Low base-$N$ digit of a sum in `ZMod (N ^ 2)` is the sum of low digits in `ZMod N`. -/
@[simp]
theorem lowDigit_add (N : ℕ) [NeZero N] (t τ : ZMod (N ^ 2)) :
    lowDigit N (t + τ) = lowDigit N t + lowDigit N τ := by
  rw [add_eq_combineDigits N t τ, lowDigit_combineDigits]

/-- High base-$N$ digit of a sum in `ZMod (N ^ 2)` includes `wrapCarry`. -/
@[simp]
theorem highDigit_add (N : ℕ) [NeZero N] (t τ : ZMod (N ^ 2)) :
    highDigit N (t + τ) =
      highDigit N t + highDigit N τ + wrapCarry N (lowDigit N t) (lowDigit N τ) := by
  rw [add_eq_combineDigits N t τ, highDigit_combineDigits]

end DigitDecomposition

/-! ### Generalized Frank Sequences and Master Cross-Correlation Identity -/

section GeneralizedFrankSequences

/-- Generalized Frank sequence of period $N^2$:
$s(t) = \omega^{N \cdot t_2 \pi(t_1) + \sigma(t_1)}$ where $t = t_1 + N \cdot t_2$. -/
def generalizedFrankSeq (N : ℕ) (ω : ℂ) (π : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (t : ZMod (N ^ 2)) : ℂ :=
  ω ^ (N * (highDigit N t).val * (π (lowDigit N t)).val + (σ (lowDigit N t)).val)

/-- Definitional unfolding lemma for `Papers.arxiv_2308_04837.generalizedFrankSeq`. -/
theorem generalizedFrankSeq_def (N : ℕ) (ω : ℂ) (π : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) :
    generalizedFrankSeq N ω π σ = fun t : ZMod (N ^ 2) ↦
      ω ^ (N * (highDigit N t).val * (π (lowDigit N t)).val + (σ (lowDigit N t)).val) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2308_04837.generalizedFrankSeq`. -/
@[simp, grind =]
theorem generalizedFrankSeq_apply (N : ℕ) (ω : ℂ) (π : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (t : ZMod (N ^ 2)) :
    generalizedFrankSeq N ω π σ t =
      ω ^ (N * (highDigit N t).val * (π (lowDigit N t)).val + (σ (lowDigit N t)).val) := by
  rfl

private lemma norm_eq_one_of_pow_eq_one {ω : ℂ} {M : ℕ} (hM : 0 < M) (hω : ω ^ M = 1) :
    ‖ω‖ = 1 := by
  have hpow : ‖ω‖ ^ M = 1 := by
    rw [← norm_pow, hω, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hM.ne').mp hpow

private lemma ne_zero_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : ω ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hω
  exact zero_ne_one hω

private lemma star_zpow_of_norm_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) (m : ℤ) :
    star (ω ^ m) = ω ^ (-m) := by
  have hne : ω ≠ 0 := ne_zero_of_norm_eq_one hω
  have hmul : ω * star ω = 1 := by
    change ω * starRingEnd ℂ ω = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  have hstar : star ω = ω⁻¹ := mul_left_cancel₀ hne (by rw [hmul, mul_inv_cancel₀ hne])
  rw [star_zpow₀, hstar, inv_zpow, zpow_neg]

private lemma zpow_eq_of_intCast_zmod_eq {ω : ℂ} {M : ℕ} (hω : ω ^ M = 1) {a b : ℤ}
    (hab : (a : ZMod M) = (b : ZMod M)) : ω ^ a = ω ^ b := by
  by_cases hM : M = 0
  · subst hM
    exact congrArg (ω ^ ·) hab
  · have hpos : 0 < M := Nat.pos_of_ne_zero hM
    have hsub0 : ((a - b : ℤ) : ZMod M) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hab
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) M).mp hsub0
    have ha : a = b + (M : ℤ) * k := by linarith
    have hMpow : ω ^ (M : ℤ) = 1 := by
      rw [zpow_natCast]
      exact hω
    have hne : ω ≠ 0 := ne_zero_of_norm_eq_one (norm_eq_one_of_pow_eq_one hpos hω)
    rw [ha, zpow_add₀ hne, zpow_mul, hMpow, one_zpow, mul_one]

private lemma intCast_mul_zmod_sq_eq_of_zmod_eq (N : ℕ) {a b : ℤ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (N : ZMod (N ^ 2)) * (a : ZMod (N ^ 2)) = (N : ZMod (N ^ 2)) * (b : ZMod (N ^ 2)) := by
  have hsub0 : ((a - b : ℤ) : ZMod N) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hab
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) N).mp hsub0
  have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) * a - (N : ℤ) * b := by
    refine ⟨k, ?_⟩
    calc (N : ℤ) * a - (N : ℤ) * b = (N : ℤ) * (a - b) := by ring
      _ = (N : ℤ) * ((N : ℤ) * k) := by rw [hk]
      _ = ((N ^ 2 : ℕ) : ℤ) * k := by push_cast; ring
  have hzero : (((N : ℤ) * a - (N : ℤ) * b : ℤ) : ZMod (N ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N ^ 2)).mpr hdvd
  push_cast at hzero
  exact sub_eq_zero.mp hzero

/-- Every entry of `generalizedFrankSeq N ω π σ` has unit complex norm whenever
`ω ^ (N ^ 2) = 1`. -/
theorem norm_generalizedFrankSeq_apply {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ (N ^ 2) = 1)
    (π : ZMod N → ZMod N) (σ : ZMod N → ZMod (N ^ 2)) (t : ZMod (N ^ 2)) :
    ‖generalizedFrankSeq N ω π σ t‖ = 1 := by
  have hpos : 0 < N ^ 2 := pow_pos (NeZero.pos N) 2
  have h1 : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hpos hω
  rw [generalizedFrankSeq_apply, norm_pow, h1, one_pow]

/-- Every generalized Frank sequence associated with an `N^2`-th root of unity is a polyphase
sequence (`IsPolyphaseSequence`). -/
theorem isPolyphaseSequence_generalizedFrankSeq {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : ω ^ (N ^ 2) = 1) (π : ZMod N → ZMod N) (σ : ZMod N → ZMod (N ^ 2)) :
    IsPolyphaseSequence (generalizedFrankSeq N ω π σ) := by
  rw [isPolyphaseSequence_iff]
  intro t
  have hpos : 0 < N ^ 2 := pow_pos (NeZero.pos N) 2
  refine isPolyphaseValue_of_pow_eq_one hpos ?_
  rw [generalizedFrankSeq_apply, ← pow_mul, mul_comm, pow_mul, hω, one_pow]

/-- Phase factor appearing at surviving low digit `t₁` in the cross-correlation of two
generalized Frank sequences. -/
noncomputable def frankCrossTerm (N : ℕ) (ω : ℂ) (π : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (τ₁ τ₂ t₁ : ZMod N) : ℂ :=
  ω ^ ((N : ℤ) * ((τ₂ + wrapCarry N t₁ τ₁).val : ℤ) * ((π (t₁ + τ₁)).val : ℤ) +
    ((σ (t₁ + τ₁)).val : ℤ) - ((σ t₁).val : ℤ))

/-- Definitional unfolding lemma for `Papers.arxiv_2308_04837.frankCrossTerm`. -/
theorem frankCrossTerm_def (N : ℕ) (ω : ℂ) (π : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (τ₁ τ₂ t₁ : ZMod N) :
    frankCrossTerm N ω π σ τ₁ τ₂ t₁ =
      ω ^ ((N : ℤ) * ((τ₂ + wrapCarry N t₁ τ₁).val : ℤ) * ((π (t₁ + τ₁)).val : ℤ) +
        ((σ (t₁ + τ₁)).val : ℤ) - ((σ t₁).val : ℤ)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2308_04837.frankCrossTerm`. -/
@[simp, grind =]
theorem frankCrossTerm_apply (N : ℕ) (ω : ℂ) (π : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (τ₁ τ₂ t₁ : ZMod N) :
    frankCrossTerm N ω π σ τ₁ τ₂ t₁ =
      ω ^ ((N : ℤ) * ((τ₂ + wrapCarry N t₁ τ₁).val : ℤ) * ((π (t₁ + τ₁)).val : ℤ) +
        ((σ (t₁ + τ₁)).val : ℤ) - ((σ t₁).val : ℤ)) := by
  rfl

/-- Every `frankCrossTerm` value has unit complex norm whenever `ω ^ (N ^ 2) = 1`. -/
theorem norm_frankCrossTerm_apply {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ (N ^ 2) = 1)
    (π : ZMod N → ZMod N) (σ : ZMod N → ZMod (N ^ 2)) (τ₁ τ₂ t₁ : ZMod N) :
    ‖frankCrossTerm N ω π σ τ₁ τ₂ t₁‖ = 1 := by
  have hpos : 0 < N ^ 2 := pow_pos (NeZero.pos N) 2
  have h1 : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hpos hω
  rw [frankCrossTerm_apply, norm_zpow, h1, one_zpow]

private lemma isPrimitiveRoot_pow_self {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) : IsPrimitiveRoot (ω ^ N) N := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← pow_mul, ← sq, hω.pow_eq_one]
  · have hpow : ω ^ (N * l) = 1 := by
      rw [pow_mul]
      exact hl
    have hdvd : N ^ 2 ∣ N * l := hω.dvd_of_pow_eq_one (N * l) hpow
    rw [sq] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (NeZero.pos N)).mp hdvd

private lemma sum_zmod_pow_val_eq_ite {N : ℕ} [NeZero N] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (x : ZMod N) :
    (∑ t₂ : ZMod N, (ζ ^ x.val) ^ t₂.val) = if x = 0 then (N : ℂ) else 0 := by
  have hrange : (∑ t₂ : ZMod N, (ζ ^ x.val) ^ t₂.val) =
      ∑ k ∈ Finset.range N, (ζ ^ x.val) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (ζ ^ x.val) ^ k)]
    let e : Fin N ≃ ZMod N :=
      { toFun := fun t ↦ (t.val : ZMod N)
        invFun := fun t ↦ ⟨t.val, ZMod.val_lt t⟩
        left_inv := fun t ↦ Fin.ext (ZMod.val_cast_of_lt t.isLt)
        right_inv := fun t ↦ ZMod.natCast_zmod_val t }
    refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
    have hk : (e k).val = k.val := ZMod.val_cast_of_lt k.isLt
    rw [hk]
  rw [hrange]
  split_ifs with hx
  · subst hx
    simp
  · have hx_pos : 0 < x.val := by
      by_contra hle
      have hv0 : x.val = 0 := by omega
      exact hx (ZMod.val_injective N (by simpa using hv0))
    have hx_lt : x.val < N := ZMod.val_lt x
    have hne : ζ ^ x.val ≠ 1 := by
      intro h1
      have hdvd : N ∣ x.val := hζ.dvd_of_pow_eq_one x.val h1
      have hle : N ≤ x.val := Nat.le_of_dvd hx_pos hdvd
      omega
    rw [geom_sum_eq hne N]
    have hN : (ζ ^ x.val) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hN, sub_self, zero_div]

/-- **Master cross-correlation identity** for generalized Frank sequences: for any primitive
$N^2$-th root of unity `ω`, arbitrary functions `π₁ π₂ : ZMod N → ZMod N`, phase function
`σ : ZMod N → ZMod (N ^ 2)`, and cyclic shift `τ : ZMod (N ^ 2)`,
$$R_{\mathbf{s}_1, \mathbf{s}_2}(\tau) = N \sum_{\pi_1(t_1 + \tau_1) = \pi_2(t_1)}
  \omega^{N (\tau_2 + \delta_{t_1, \tau_1}) \pi_1(t_1 + \tau_1)
    + \sigma(t_1 + \tau_1) - \sigma(t_1)}.$$ -/
theorem periodicCrossCorr_generalizedFrankSeq {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (π₁ π₂ : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (τ : ZMod (N ^ 2)) :
    periodicCrossCorr (generalizedFrankSeq N ω π₁ σ)
        (generalizedFrankSeq N ω π₂ σ) τ =
      (N : ℂ) * ∑ t₁ ∈ Finset.univ.filter (fun x : ZMod N ↦
        π₁ (x + lowDigit N τ) = π₂ x),
        frankCrossTerm N ω π₁ σ (lowDigit N τ) (highDigit N τ) t₁ := by
  have hpos : 0 < N ^ 2 := pow_pos (NeZero.pos N) 2
  have hω_pow : ω ^ (N ^ 2) = 1 := hω.pow_eq_one
  have hω_norm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hpos hω_pow
  have hω_ne : ω ≠ 0 := ne_zero_of_norm_eq_one hω_norm
  set ζ : ℂ := ω ^ N
  have hζ : IsPrimitiveRoot ζ N := isPrimitiveRoot_pow_self hω
  set τ₁ := lowDigit N τ
  set τ₂ := highDigit N τ
  rw [periodicCrossCorr_apply]
  have hsplit_sum :
      (∑ t : ZMod (N ^ 2),
        generalizedFrankSeq N ω π₁ σ (t + τ) * star (generalizedFrankSeq N ω π₂ σ t)) =
      ∑ t₁ : ZMod N, ∑ t₂ : ZMod N,
        generalizedFrankSeq N ω π₁ σ (combineDigits N t₁ t₂ + τ) *
          star (generalizedFrankSeq N ω π₂ σ (combineDigits N t₁ t₂)) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (digitsEquiv N).symm _ _ fun p ↦ rfl).symm
  rw [hsplit_sum]
  have hterm : ∀ t₁ t₂ : ZMod N,
      generalizedFrankSeq N ω π₁ σ (combineDigits N t₁ t₂ + τ) *
        star (generalizedFrankSeq N ω π₂ σ (combineDigits N t₁ t₂)) =
      frankCrossTerm N ω π₁ σ τ₁ τ₂ t₁ * ((ζ ^ (π₁ (t₁ + τ₁) - π₂ t₁).val) ^ t₂.val) := by
    intro t₁ t₂
    rw [generalizedFrankSeq_apply, generalizedFrankSeq_apply,
      lowDigit_add, highDigit_add, lowDigit_combineDigits, highDigit_combineDigits]
    dsimp only [τ₁, τ₂]
    have hadd_assoc : t₂ + τ₂ + wrapCarry N t₁ τ₁ = t₂ + (τ₂ + wrapCarry N t₁ τ₁) := add_assoc _ _ _
    rw [hadd_assoc, ← zpow_natCast ω, ← zpow_natCast ω,
      star_zpow_of_norm_eq_one hω_norm, ← zpow_add₀ hω_ne]
    set E : ℤ :=
      (((N * (t₂ + (τ₂ + wrapCarry N t₁ τ₁)).val * (π₁ (t₁ + τ₁)).val +
        (σ (t₁ + τ₁)).val : ℕ) : ℤ)) +
      -(((N * t₂.val * (π₂ t₁).val + (σ t₁).val : ℕ) : ℤ))
    set E' : ℤ :=
      ((N : ℤ) * ((τ₂ + wrapCarry N t₁ τ₁).val : ℤ) * ((π₁ (t₁ + τ₁)).val : ℤ) +
        ((σ (t₁ + τ₁)).val : ℤ) - ((σ t₁).val : ℤ)) +
      (N : ℤ) * (t₂.val : ℤ) * ((π₁ (t₁ + τ₁) - π₂ t₁).val : ℤ)
    have hz1 : (((t₂ + (τ₂ + wrapCarry N t₁ τ₁)).val : ℤ) : ZMod N) =
        (((t₂.val : ℤ) + ((τ₂ + wrapCarry N t₁ τ₁).val : ℤ) : ℤ) : ZMod N) := by
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hz2 : (((π₁ (t₁ + τ₁) - π₂ t₁).val : ℤ) : ZMod N) =
        ((((π₁ (t₁ + τ₁)).val : ℤ) - ((π₂ t₁).val : ℤ) : ℤ) : ZMod N) := by
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmul1 :
        (N : ZMod (N ^ 2)) * ((t₂ + (τ₂ + wrapCarry N t₁ τ₁)).val : ZMod (N ^ 2)) =
          (N : ZMod (N ^ 2)) *
            ((t₂.val : ZMod (N ^ 2)) + ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2))) := by
      simpa only [Int.cast_add, Int.cast_natCast] using intCast_mul_zmod_sq_eq_of_zmod_eq N hz1
    have hmul2 :
        (N : ZMod (N ^ 2)) * ((π₁ (t₁ + τ₁) - π₂ t₁).val : ZMod (N ^ 2)) =
          (N : ZMod (N ^ 2)) *
            (((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) - ((π₂ t₁).val : ZMod (N ^ 2))) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using intCast_mul_zmod_sq_eq_of_zmod_eq N hz2
    have hE_eq : (E : ZMod (N ^ 2)) = (E' : ZMod (N ^ 2)) := by
      dsimp only [E, E']
      push_cast
      calc ((N : ZMod (N ^ 2)) * ((t₂ + (τ₂ + wrapCarry N t₁ τ₁)).val : ZMod (N ^ 2)) *
              ((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) +
            ((σ (t₁ + τ₁)).val : ZMod (N ^ 2))) +
            -((N : ZMod (N ^ 2)) * (t₂.val : ZMod (N ^ 2)) * ((π₂ t₁).val : ZMod (N ^ 2)) +
              ((σ t₁).val : ZMod (N ^ 2)))
          = ((N : ZMod (N ^ 2)) * ((t₂ + (τ₂ + wrapCarry N t₁ τ₁)).val : ZMod (N ^ 2))) *
              ((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) +
            ((σ (t₁ + τ₁)).val : ZMod (N ^ 2)) -
            (N : ZMod (N ^ 2)) * (t₂.val : ZMod (N ^ 2)) * ((π₂ t₁).val : ZMod (N ^ 2)) -
            ((σ t₁).val : ZMod (N ^ 2)) := by ring
        _ = ((N : ZMod (N ^ 2)) *
              ((t₂.val : ZMod (N ^ 2)) + ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2)))) *
              ((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) +
            ((σ (t₁ + τ₁)).val : ZMod (N ^ 2)) -
            (N : ZMod (N ^ 2)) * (t₂.val : ZMod (N ^ 2)) * ((π₂ t₁).val : ZMod (N ^ 2)) -
            ((σ t₁).val : ZMod (N ^ 2)) := by rw [hmul1]
        _ = ((N : ZMod (N ^ 2)) * ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2)) *
              ((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) +
              ((σ (t₁ + τ₁)).val : ZMod (N ^ 2)) - ((σ t₁).val : ZMod (N ^ 2))) +
            (t₂.val : ZMod (N ^ 2)) *
              ((N : ZMod (N ^ 2)) *
                (((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) - ((π₂ t₁).val : ZMod (N ^ 2)))) := by ring
        _ = ((N : ZMod (N ^ 2)) * ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2)) *
              ((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) +
              ((σ (t₁ + τ₁)).val : ZMod (N ^ 2)) - ((σ t₁).val : ZMod (N ^ 2))) +
            (t₂.val : ZMod (N ^ 2)) *
              ((N : ZMod (N ^ 2)) * ((π₁ (t₁ + τ₁) - π₂ t₁).val : ZMod (N ^ 2))) := by
            rw [← hmul2]
        _ = ((N : ZMod (N ^ 2)) * ((τ₂ + wrapCarry N t₁ τ₁).val : ZMod (N ^ 2)) *
              ((π₁ (t₁ + τ₁)).val : ZMod (N ^ 2)) +
              ((σ (t₁ + τ₁)).val : ZMod (N ^ 2)) - ((σ t₁).val : ZMod (N ^ 2))) +
            (N : ZMod (N ^ 2)) * (t₂.val : ZMod (N ^ 2)) *
              ((π₁ (t₁ + τ₁) - π₂ t₁).val : ZMod (N ^ 2)) := by ring
    rw [zpow_eq_of_intCast_zmod_eq hω_pow hE_eq]
    dsimp only [E']
    rw [zpow_add₀ hω_ne, frankCrossTerm_apply]
    congr 1
    have hexp : (N : ℤ) * (t₂.val : ℤ) * ((π₁ (t₁ + τ₁) - π₂ t₁).val : ℤ) =
        ((N * (π₁ (t₁ + τ₁) - π₂ t₁).val * t₂.val : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_natCast, pow_mul, pow_mul]
  have hinner_sum : ∀ t₁ : ZMod N,
      (∑ t₂ : ZMod N,
        generalizedFrankSeq N ω π₁ σ (combineDigits N t₁ t₂ + τ) *
          star (generalizedFrankSeq N ω π₂ σ (combineDigits N t₁ t₂))) =
      if π₁ (t₁ + τ₁) = π₂ t₁ then (N : ℂ) * frankCrossTerm N ω π₁ σ τ₁ τ₂ t₁ else 0 := by
    intro t₁
    rw [Finset.sum_congr rfl fun t₂ _ ↦ hterm t₁ t₂, ← Finset.mul_sum,
      sum_zmod_pow_val_eq_ite hζ (π₁ (t₁ + τ₁) - π₂ t₁)]
    by_cases hpi : π₁ (t₁ + τ₁) = π₂ t₁
    · simp [hpi, mul_comm]
    · have hsub : π₁ (t₁ + τ₁) - π₂ t₁ ≠ 0 := sub_ne_zero.mpr hpi
      simp [hpi, hsub]
  rw [Finset.sum_congr rfl fun t₁ _ ↦ hinner_sum t₁]
  rw [← Finset.sum_filter, Finset.mul_sum]

/-- Master cross-correlation identity evaluated at `τ = combineDigits N τ₁ τ₂`. -/
theorem periodicCrossCorr_generalizedFrankSeq_combineDigits {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (π₁ π₂ : ZMod N → ZMod N)
    (σ : ZMod N → ZMod (N ^ 2)) (τ₁ τ₂ : ZMod N) :
    periodicCrossCorr (generalizedFrankSeq N ω π₁ σ) (generalizedFrankSeq N ω π₂ σ)
        (combineDigits N τ₁ τ₂) =
      (N : ℂ) * ∑ t₁ ∈ Finset.univ.filter (fun x : ZMod N ↦ π₁ (x + τ₁) = π₂ x),
        frankCrossTerm N ω π₁ σ τ₁ τ₂ t₁ := by
  rw [periodicCrossCorr_generalizedFrankSeq hω π₁ π₂ σ (combineDigits N τ₁ τ₂),
    lowDigit_combineDigits, highDigit_combineDigits]

end GeneralizedFrankSequences

/-! ### Perfection of Generalized Frank Sequences (Lemma 4) -/

section Perfection

/-- **Lemma 4**: For any positive integer `N ≥ 1`, any primitive
$N^2$-th root of unity `ω`, any bijection `π : ZMod N → ZMod N`, and any function
`σ : ZMod N → ZMod (N ^ 2)`, the generalized Frank sequence `generalizedFrankSeq N ω π σ` is a
perfect sequence of period $N^2$. -/
theorem isPerfectSequence_generalizedFrankSeq {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) {π : ZMod N → ZMod N} (hπ : Function.Bijective π)
    (σ : ZMod N → ZMod (N ^ 2)) :
    IsPerfectSequence (generalizedFrankSeq N ω π σ) := by
  rw [isPerfectSequence_iff]
  intro τ hτ
  rw [periodicAutoCorr_def, periodicCrossCorr_generalizedFrankSeq hω π π σ τ]
  set τ₁ := lowDigit N τ
  set τ₂ := highDigit N τ
  by_cases hτ1 : τ₁ = 0
  · have hτ2 : τ₂ ≠ 0 := by
      intro h2
      apply hτ
      calc τ = combineDigits N τ₁ τ₂ := (combineDigits_lowDigit_highDigit N τ).symm
        _ = combineDigits N 0 0 := by rw [hτ1, h2]
        _ = 0 := by simp [combineDigits_apply]
    have hfilter : (Finset.univ.filter (fun x : ZMod N ↦ π (x + τ₁) = π x)) = Finset.univ := by
      ext x
      simp [hτ1]
    rw [hfilter]
    have hterm_eq : ∀ t₁ : ZMod N,
        frankCrossTerm N ω π σ τ₁ τ₂ t₁ = ((ω ^ N) ^ τ₂.val) ^ (π t₁).val := by
      intro t₁
      rw [frankCrossTerm_apply, hτ1, add_zero, wrapCarry_zero_right, add_zero, add_sub_cancel_right]
      have hexp : (N : ℤ) * (τ₂.val : ℤ) * ((π t₁).val : ℤ) =
          ((N * τ₂.val * (π t₁).val : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hexp, zpow_natCast, pow_mul, pow_mul]
    rw [Finset.sum_congr rfl fun t₁ _ ↦ hterm_eq t₁]
    let eπ : Equiv.Perm (ZMod N) := Equiv.ofBijective π hπ
    have hperm_sum : (∑ t₁ : ZMod N, ((ω ^ N) ^ τ₂.val) ^ (π t₁).val) =
        ∑ y : ZMod N, ((ω ^ N) ^ τ₂.val) ^ y.val :=
      Fintype.sum_equiv eπ _ _ fun _ ↦ rfl
    rw [hperm_sum]
    have hζ : IsPrimitiveRoot (ω ^ N) N := isPrimitiveRoot_pow_self hω
    have hsum0 : (∑ y : ZMod N, ((ω ^ N) ^ τ₂.val) ^ y.val) = 0 := by
      rw [sum_zmod_pow_val_eq_ite hζ τ₂]
      simp [hτ2]
    rw [hsum0, mul_zero]
  · have hfilter : (Finset.univ.filter (fun x : ZMod N ↦ π (x + τ₁) = π x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hpx
      have hx : x + τ₁ = x + 0 := (hπ.injective hpx).trans (add_zero x).symm
      exact hτ1 (add_left_cancel hx)
    rw [hfilter, Finset.sum_empty, mul_zero]

/-- **Lemma 4** stated for an explicit permutation
`π : Equiv.Perm (ZMod N)`. -/
theorem isPerfectSequence_generalizedFrankSeq_perm {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N ^ 2)) (π : Equiv.Perm (ZMod N)) (σ : ZMod N → ZMod (N ^ 2)) :
    IsPerfectSequence (generalizedFrankSeq N ω π σ) :=
  isPerfectSequence_generalizedFrankSeq hω π.bijective σ

/-- Verification of the primitive-root order in Lemma 4: if `N ≥ 2` and
`ω` is merely a primitive `N`-th root of unity (rather than an `N^2`-th root of unity) with
`σ = 0`, then `generalizedFrankSeq N ω π 0` is identically `1` and therefore not perfect. -/
theorem not_isPerfectSequence_of_base_root {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (π : ZMod N → ZMod N) :
    ¬ IsPerfectSequence (generalizedFrankSeq N ω π 0) := by
  have hconst : generalizedFrankSeq N ω π 0 = fun _ : ZMod (N ^ 2) ↦ (1 : ℂ) := by
    ext t
    rw [generalizedFrankSeq_apply]
    simp only [Pi.zero_apply, ZMod.val_zero, add_zero]
    rw [mul_assoc, pow_mul, hω.pow_eq_one, one_pow]
  rw [hconst, isPerfectSequence_iff]
  intro hperf
  have h1ne0 : (1 : ZMod (N ^ 2)) ≠ 0 := by
    intro h0
    have hdvd : N ^ 2 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (N ^ 2)).mp (by simpa using h0)
    have hle : N ^ 2 ≤ 1 := Nat.le_of_dvd one_pos hdvd
    nlinarith
  have hzero : periodicAutoCorr (fun _ : ZMod (N ^ 2) ↦ (1 : ℂ)) 0 = 0 := by
    simpa [periodicAutoCorr_apply, periodicCrossCorr_apply] using hperf 1 h1ne0
  rw [periodicAutoCorr_zero_of_norm_eq_one (fun _ ↦ norm_one)] at hzero
  have hN2pos : ((N ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact hN2pos hzero

end Perfection

end Papers.arxiv_2308_04837
