module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yagub N. Aliyev, "On integer linear combinations of terms of rational cycles for the
generalized 3x+1 problem", arXiv:2307.11990v5, https://arxiv.org/abs/2307.11990 (published in
Notes on Number Theory and Discrete Mathematics 31(3), 658-666 (2025), DOI
10.7546/nntdm.2025.31.3.658-666). Original paper copyright (c) 2023 Yagub N. Aliyev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Papers.arxiv_2307_11990.BaseAdic
public import Papers.arxiv_2307_11990.MainResults

import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Applications: Two-Type Maps, $p$-adic Digit Patterns, and Collatz Cycles
(`arXiv:2307.11990v5`, §5)

Formalization of Section 5 ("Applications") of Yagub N. Aliyev, *"On integer linear combinations
of terms of rational cycles for the generalized 3x+1 problem"* (`arXiv:2307.11990v5`):

1. Two-type generalized Collatz compositions built from $S_k(x) = (p x + k) / q$ and
   $T_k(x) = (x + k) / q$, together with the specialized integrality corollary
   $p^l x_i - p^{\sigma(i, i + b)} x_{i + b} \in \mathbb{Z}$.
2. Canonical $p$-adic digit tail agreement for pairs of $p$-adic integers differing by a rational
   integer, applied to two-type rational cycles (both in $\mathbb{Z}_p$ for prime $p$ and in
   arbitrary base $|p| > 1$ for general $p \in \mathbb{Z}$), together with two explicit
   counterexamples demonstrating the necessity of the side-conditions omitted in the informal prose
   of Section 5.
3. Complete formal verification of the worked $q = 2, p = 11, n = 7$ example, including the
   rational cycle terms, the four integer linear combination families, and all seven rows of the
   displayed $11$-adic digit table.
4. Verification of the five standard $3x + 1$ integer cycles $P_1, \dots, P_5$, refutation of the
   converse of the main integrality theorems via $P_5$, and proof that every iterated composition
   $P_i^k$ ($k \ge 1$) has the same integer fixed point $x_0$ as $P_i$.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_11990`:

- `stepS`, `stepT`, `twoTypeMul`, `step_twoTypeMul_eq_ite`, `totalSCount`, `fragSCount`,
  `mulProd_twoTypeMul`, `fragProd_twoTypeMul`, `denom_twoTypeMul`, `isCoprime_twoTypeMul`,
  `unitTerm_twoTypeMul`, `twoType_linearComb_isInt`:
  two-type compositions $S_k, T_k$, $S$-counts $m$ and $\sigma(i, i + b)$, and the specialized
  integrality theorem.
- `ratToPadicInt`, `padicInt_digit_eventually_eq_of_sub_intCast_of_not_mem_range`,
  `padicInt_digit_eventually_eq_of_sub_intCast_nonneg`,
  `padicInt_digit_eventually_eq_of_sub_intCast_neg`, `not_dvd_denom_twoTypeMul`,
  `not_dvd_den_pow_mul_cycleTerm`, `twoType_padicDigit_eventually_eq`,
  `baseAdicAppr`, `baseAdicDigit`, `baseAdicDigit_eq_padicInt_digit`,
  `twoType_baseAdicDigit_eventually_eq`:
  embedding of $p$-integral rationals into $\mathbb{Z}_p$, eventual base-$p$ digit agreement under
  integer shifts, and $p$-adic / base-$|p|$ tail agreement for two-type rational cycles.
- `ceOppIsS`, `ceOppK`, `counterexample_opposite_sign_digits_ne`, `ceZeroIsS`, `ceZeroK`,
  `counterexample_zero_s_count_norm_gt_one`:
  sharpness counterexamples for the two side-conditions omitted in the informal $p$-adic statement.
- `sec5IsS`, `sec5K`, `sec5_totalSCount`, `sec5_denom`, `sec5_cycleTerm`, `sec5_unitTerm_diffs`,
  `sec5_linearComb_isInt`, `padicInt_appr_of_rat_mul_eq`, `padicInt_digit_eq_appr_div_mod`,
  `sec5_ratToPadicInt_appr_ten`, `sec5_digits_table`, `sec5_digit_period_three_x0`:
  complete verification of the worked $q = 2, p = 11, n = 7$ example and its $11$-adic table.
- `collatzStep`, `collatzK`, `p1IsS`, `p2IsS`, `p3IsS`, `p4IsS`, `p5IsS`, `p1_denom`, `p2_denom`,
  `p3_denom`, `p4_denom`, `p5_denom`, `p1_cycleTerm_zero`, `p2_cycleTerm_zero`,
  `p3_cycleTerm_zero`, `p4_cycleTerm_zero`, `p5_cycleTerm_zero`, `collatz_known_cycles`,
  `theorem_3_1_converse_false`, `corollary_3_2_converse_false`, `repeatMask`,
  `denom_twoTypeMul_repeat_ne_zero`, `cyclicComp_repeat_eq`, `cycleTerm_repeat_zero`,
  `p1_pow_cycleTerm_zero`, `p2_pow_cycleTerm_zero`, `p3_pow_cycleTerm_zero`,
  `p4_pow_cycleTerm_zero`, `p5_pow_cycleTerm_zero`:
  standard Collatz cycles $P_1, \dots, P_5$, converse refutations, and iterated compositions
  $P_i^k$.

## Source correspondence

Anchored to `main.tex` (Section 5, lines 250–283):

- Two-type maps $S_k, T_k$, $S$-counts $m, \sigma(i, i + b)$, and the relation
  $p^l x_i - p^{\sigma(i, i + b)} x_{i + b} \in \mathbb{Z}$ (line 250):
  `stepS`, `stepT`, `twoTypeMul`, `totalSCount`, `fragSCount`, `twoType_linearComb_isInt`.
- $p$-adic digit tail agreement for $p^l x_i$ and $p^{\sigma(i, i + b)} x_{i + b}$ (line 250):
  `padicInt_digit_eventually_eq_of_sub_intCast_of_not_mem_range`,
  `twoType_padicDigit_eventually_eq`, `baseAdicDigit_eq_padicInt_digit`,
  `twoType_baseAdicDigit_eventually_eq`.
- Concrete $q = 2, p = 11, n = 7$ example and $11$-adic digit table (lines 250–263):
  `sec5IsS`, `sec5K`, `sec5_totalSCount`, `sec5_denom`, `sec5_cycleTerm`,
  `sec5_unitTerm_diffs`, `sec5_linearComb_isInt`, `sec5_ratToPadicInt_appr_ten`,
  `sec5_digits_table`, `sec5_digit_period_three_x0`.
- Known $3x + 1$ integer cycles $P_1, \dots, P_5$ (lines 266–279):
  `collatzStep`, `p1IsS` through `p5IsS`, `p1_denom` through `p5_denom`,
  `p1_cycleTerm_zero` through `p5_cycleTerm_zero`, `collatz_known_cycles`.
- Non-equivalence of the main integrality theorems (line 281):
  `theorem_3_1_converse_false`, `corollary_3_2_converse_false`.
- Iterated compositions $P_i^k$ preserving integer fixed points (line 283):
  `repeatMask`, `cyclicComp_repeat_eq`, `cycleTerm_repeat_zero`, `p1_pow_cycleTerm_zero` through
  `p5_pow_cycleTerm_zero`.
-/

public section

namespace Papers.arxiv_2307_11990

/-! ### Part A: Two-type generalized Collatz compositions ($S_k$ and $T_k$) -/

section TwoType

variable {n : ℕ}

/-- The $S$-type affine map $S_k(x) = (p x + k) / q$. -/
@[expose] def stepS (q p k : ℤ) (x : ℚ) : ℚ :=
  ((p : ℚ) * x + (k : ℚ)) / (q : ℚ)

/-- Definitional unfolding of `stepS`. -/
theorem stepS_def (q p k : ℤ) (x : ℚ) :
    stepS q p k x = ((p : ℚ) * x + (k : ℚ)) / (q : ℚ) :=
  rfl

/-- The $T$-type affine map $T_k(x) = (x + k) / q$. -/
@[expose] def stepT (q k : ℤ) (x : ℚ) : ℚ :=
  (x + (k : ℚ)) / (q : ℚ)

/-- Definitional unfolding of `stepT`. -/
theorem stepT_def (q k : ℤ) (x : ℚ) :
    stepT q k x = (x + (k : ℚ)) / (q : ℚ) :=
  rfl

/-- Multiplier function taking value $p$ at $S$-positions (`isS j = true`) and $1$ at $T$-positions
(`isS j = false`). -/
@[expose] def twoTypeMul (p : ℤ) (isS : ZMod n → Bool) (j : ZMod n) : ℤ :=
  if isS j then p else 1

/-- Definitional unfolding of `twoTypeMul`. -/
theorem twoTypeMul_def (p : ℤ) (isS : ZMod n → Bool) (j : ZMod n) :
    twoTypeMul p isS j = if isS j then p else 1 :=
  rfl

@[simp, grind =]
theorem twoTypeMul_true (p : ℤ) (isS : ZMod n → Bool) {j : ZMod n} (h : isS j = true) :
    twoTypeMul p isS j = p := by
  simp [twoTypeMul_def, h]

@[simp, grind =]
theorem twoTypeMul_false (p : ℤ) (isS : ZMod n → Bool) {j : ZMod n} (h : isS j = false) :
    twoTypeMul p isS j = 1 := by
  simp [twoTypeMul_def, h]

/-- Each step of a two-type composition equals `stepS` at $S$-positions and `stepT` at
$T$-positions. -/
theorem step_twoTypeMul_eq_ite (q p : ℤ) (isS : ZMod n → Bool) (k : ZMod n → ℤ) (i : ℤ) (x : ℚ) :
    step q (twoTypeMul p isS) k i x =
      if isS (i : ZMod n) then stepS q p (k (i : ZMod n)) x else stepT q (k (i : ZMod n)) x := by
  rw [step_def, twoTypeMul_def]
  cases h : isS (i : ZMod n)
  · simp [stepT_def]
  · simp [stepS_def]

/-- Total number $m$ of $S$-steps in a length-$n$ two-type composition. -/
@[expose] def totalSCount [NeZero n] (isS : ZMod n → Bool) : ℕ :=
  (Finset.univ.filter (fun j : ZMod n ↦ isS j = true)).card

/-- Definitional unfolding of `totalSCount`. -/
theorem totalSCount_def [NeZero n] (isS : ZMod n → Bool) :
    totalSCount isS = (Finset.univ.filter (fun j : ZMod n ↦ isS j = true)).card :=
  rfl

/-- Number $\sigma(i, i + b)$ of $S$-steps in the length-$b$ fragment
$B_i B_{i+1} \dots B_{i+b-1}$. -/
@[expose] def fragSCount (isS : ZMod n → Bool) (i : ℤ) (b : ℕ) : ℕ :=
  ((Finset.range b).filter (fun (t : ℕ) ↦ isS ((i + (t : ℤ) : ℤ) : ZMod n) = true)).card

/-- Definitional unfolding of `fragSCount`. -/
theorem fragSCount_def (isS : ZMod n → Bool) (i : ℤ) (b : ℕ) :
    fragSCount isS i b =
      ((Finset.range b).filter (fun (t : ℕ) ↦ isS ((i + (t : ℤ) : ℤ) : ZMod n) = true)).card :=
  rfl

@[simp, grind =]
theorem fragSCount_zero (isS : ZMod n → Bool) (i : ℤ) :
    fragSCount isS i 0 = 0 := by
  simp [fragSCount_def]

/-- Right-hand recurrence for `fragSCount`. -/
theorem fragSCount_succ (isS : ZMod n → Bool) (i : ℤ) (b : ℕ) :
    fragSCount isS i (b + 1) =
      fragSCount isS i b + if isS ((i + (b : ℤ) : ℤ) : ZMod n) = true then 1 else 0 := by
  rw [fragSCount_def, fragSCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Over a full period of length $n$, the fragment $S$-count equals `totalSCount`. -/
theorem fragSCount_length [NeZero n] (isS : ZMod n → Bool) (i : ℤ) :
    fragSCount isS i n = totalSCount isS := by
  rw [fragSCount_def, totalSCount_def]
  refine Finset.card_bij (fun (t : ℕ) _ ↦ ((i + (t : ℤ) : ℤ) : ZMod n)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.2⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have hsub : ((a : ℤ) : ZMod n) = ((b : ℤ) : ZMod n) := by
      have hab' : (i : ZMod n) + ((a : ℤ) : ZMod n) = (i : ZMod n) + ((b : ℤ) : ZMod n) := by
        simpa [Int.cast_add] using hab
      exact add_left_cancel hab'
    have hnat : (a : ZMod n) = (b : ZMod n) := by simpa using hsub
    have hmod : a ≡ b [MOD n] := (ZMod.natCast_eq_natCast_iff a b n).1 hnat
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(j - (i : ZMod n)).val, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
      simpa [Int.cast_add] using hj.2
    · simp [Int.cast_add]

/-- The full multiplier product of a two-type composition equals $p^m$, where $m$ is the number of
$S$-steps. -/
theorem mulProd_twoTypeMul [NeZero n] (p : ℤ) (isS : ZMod n → Bool) :
    mulProd (twoTypeMul p isS) = p ^ totalSCount isS := by
  rw [mulProd_def, totalSCount_def]
  simp_rw [twoTypeMul_def]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The fragment multiplier product of a two-type composition equals $p^{\sigma(i, i + b)}$. -/
theorem fragProd_twoTypeMul (p : ℤ) (isS : ZMod n → Bool) (i : ℤ) (b : ℕ) :
    fragProd (twoTypeMul p isS) i b = p ^ fragSCount isS i b := by
  rw [fragProd_def, fragSCount_def]
  simp_rw [twoTypeMul_def]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The cycle denominator of a two-type composition equals $q^n - p^m$. -/
theorem denom_twoTypeMul [NeZero n] (q p : ℤ) (isS : ZMod n → Bool) :
    denom q (twoTypeMul p isS) = q ^ n - p ^ totalSCount isS := by
  rw [denom_def, mulProd_twoTypeMul]

/-- If $(p, q) = 1$, then every multiplier in a two-type composition is coprime to $q$. -/
theorem isCoprime_twoTypeMul {q p : ℤ} (isS : ZMod n → Bool) (hcop : IsCoprime p q) (j : ZMod n) :
    IsCoprime (twoTypeMul p isS j) q := by
  rw [twoTypeMul_def]
  split_ifs
  · exact hcop
  · exact isCoprime_one_left

/-- The $i$-th unit term of a two-type composition equals $q^i / (q^n - p^m)$. -/
theorem unitTerm_twoTypeMul [NeZero n] (q p : ℤ) (isS : ZMod n → Bool) (i : ℕ) :
    unitTerm q (twoTypeMul p isS) i = (q : ℚ) ^ i / ((q ^ n - p ^ totalSCount isS : ℤ) : ℚ) := by
  rw [unitTerm_def, denom_twoTypeMul]

/-- Two-type specialization of `corollary_3_2`: if $p^l U_0 - U_b \in \mathbb{Z}$, then
$p^l x_i - p^{\sigma(i, i + b)} x_{i + b} \in \mathbb{Z}$ for every $i \in \mathbb{Z}$. -/
theorem twoType_linearComb_isInt [NeZero n] {q p : ℤ} {isS : ZMod n → Bool} {k : ZMod n → ℤ}
    {l b : ℕ} (hden : denom q (twoTypeMul p isS) ≠ 0)
    (hU : ∃ m : ℤ,
      (m : ℚ) = (p : ℚ) ^ l * unitTerm q (twoTypeMul p isS) 0 -
        unitTerm q (twoTypeMul p isS) b)
    (i : ℤ) :
    ∃ m : ℤ,
      (m : ℚ) = (p : ℚ) ^ l * cycleTerm q (twoTypeMul p isS) k i -
        (p : ℚ) ^ fragSCount isS i b * cycleTerm q (twoTypeMul p isS) k (i + (b : ℤ)) := by
  have hU' :
      ∃ m : ℤ,
        (m : ℚ) =
          ((p ^ l : ℤ) : ℚ) * unitTerm q (twoTypeMul p isS) 0 +
          ((-1 : ℤ) : ℚ) * unitTerm q (twoTypeMul p isS) b := by
    rcases hU with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm]
    push_cast
    ring
  rcases corollary_3_2 (k := k) hden hU' i with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [hm, fragProd_twoTypeMul]
  push_cast
  ring

end TwoType

/-! ### Part B: $p$-adic digit tail agreement and counterexamples -/

section PadicDigits

/-- Embed a rational number whose reduced denominator is not divisible by $p$ into
$\mathbb{Z}_p$. -/
@[expose]
noncomputable def ratToPadicInt {p : ℕ} [Fact p.Prime] (r : ℚ) (hr : ¬ p ∣ r.den) : ℤ_[p] :=
  ⟨(r : ℚ_[p]), Padic.norm_rat_le_one hr⟩

/-- The coercion of `ratToPadicInt r hr` to $\mathbb{Q}_p$ is `(r : ℚ_[p])`. -/
@[simp, grind =]
theorem ratToPadicInt_coe {p : ℕ} [Fact p.Prime] (r : ℚ) (hr : ¬ p ∣ r.den) :
    ((ratToPadicInt r hr : ℤ_[p]) : ℚ_[p]) = (r : ℚ_[p]) :=
  rfl

/-- A $p$-integral rational lies in the range of `Int.cast : ℤ → ℤ_[p]` if and only if it is
already an integer in $\mathbb{Q}$. -/
theorem ratToPadicInt_mem_range_intCast_iff {p : ℕ} [Fact p.Prime] (r : ℚ) (hr : ¬ p ∣ r.den) :
    ratToPadicInt r hr ∈ Set.range (Int.cast : ℤ → ℤ_[p]) ↔ ∃ m : ℤ, (m : ℚ) = r := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hqp : ((m : ℚ) : ℚ_[p]) = (r : ℚ_[p]) := by
      have hval := congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) hm
      simpa [ratToPadicInt_coe] using hval
    exact Rat.cast_injective hqp
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply PadicInt.coe_inj.1
    rw [PadicInt.coe_intCast, ratToPadicInt_coe, ← hm, Rat.cast_intCast]

private lemma padicInt_appr_eq_of_lt_of_dvd_sub {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A : ℕ}
    (hA : A < p ^ k) (hdvd : (p : ℤ_[p]) ^ k ∣ x - (A : ℤ_[p])) :
    x.appr k = A := by
  have hval := congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub k).mpr hdvd).symm
  rwa [PadicInt.val_toZModPow_eq_appr, map_natCast, ZMod.val_natCast_of_lt hA] at hval

private lemma padicInt_digit_eventually_eq_of_sub_natCast {p : ℕ} [hp : Fact p.Prime]
    {x y : ℤ_[p]} {m : ℕ} (hsub : x - y = (m : ℤ_[p]))
    (hy : ¬ ∃ N : ℕ, ∀ k ≥ N, y.digit k = p - 1) :
    ∃ N : ℕ, ∀ k ≥ N, x.digit k = y.digit k := by
  have hnot : ∀ N : ℕ, ∃ k ≥ N, y.digit k ≠ p - 1 := by
    intro N
    by_contra h
    push Not at h
    exact hy ⟨N, h⟩
  obtain ⟨M, hMK, hMne⟩ := hnot (m + 1)
  have hMlt : y.digit M < p - 1 := by
    have hlt := y.digit_lt M
    omega
  have hm_lt_pow : m < p ^ M := by
    have h1 : m < m + 1 := Nat.lt_succ_self m
    have h2 : m + 1 < p ^ (m + 1) := Nat.lt_pow_self hp.out.one_lt
    have h3 : p ^ (m + 1) ≤ p ^ M := Nat.pow_le_pow_right hp.out.pos hMK
    omega
  have happr_lt : y.appr (M + 1) + m < p ^ (M + 1) := by
    have hyM : y.appr M < p ^ M := y.appr_lt M
    have hsucc : y.appr (M + 1) = y.appr M + y.digit M * p ^ M :=
      PadicInt.appr_succ_eq_add_digit_mul_pow y M
    have hdig_le : y.digit M + 2 ≤ p := by omega
    have hmul_le : (y.digit M + 2) * p ^ M ≤ p * p ^ M := Nat.mul_le_mul_right _ hdig_le
    rw [hsucc, pow_succ']
    calc
      y.appr M + y.digit M * p ^ M + m
          < p ^ M + y.digit M * p ^ M + p ^ M := by omega
      _ = (y.digit M + 2) * p ^ M := by ring
      _ ≤ p * p ^ M := hmul_le
  have hy_split := PadicInt.eq_appr_add_pow_mul_iterate_digitShift y (M + 1)
  have hx_eq :
      x = ((y.appr (M + 1) + m : ℕ) : ℤ_[p]) +
        (p : ℤ_[p]) ^ (M + 1) * (PadicInt.digitShift (p := p))^[M + 1] y := by
    push_cast
    linear_combination hsub + hy_split
  have hx_appr : x.appr (M + 1) = y.appr (M + 1) + m :=
    padicInt_appr_eq_of_lt_of_dvd_sub happr_lt
      ⟨(PadicInt.digitShift (p := p))^[M + 1] y, by linear_combination hx_eq⟩
  have hx_split := PadicInt.eq_appr_add_pow_mul_iterate_digitShift x (M + 1)
  rw [hx_appr] at hx_split
  have hp0 : (p : ℤ_[p]) ^ (M + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hshift_eq :
      (PadicInt.digitShift (p := p))^[M + 1] x = (PadicInt.digitShift (p := p))^[M + 1] y :=
    mul_left_cancel₀ hp0 (by linear_combination -hx_split + hx_eq)
  refine ⟨M + 1, fun k hk ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm (M + 1) r, ← PadicInt.digit_iterate_digitShift,
    ← PadicInt.digit_iterate_digitShift, hshift_eq]

/-- If $x, y \in \mathbb{Z}_p$ differ by a rational integer and $y \notin \mathbb{Z}$, then their
canonical base-$p$ digit expansions agree from some place value onward. -/
theorem padicInt_digit_eventually_eq_of_sub_intCast_of_not_mem_range {p : ℕ} [Fact p.Prime]
    {x y : ℤ_[p]} {z : ℤ} (hsub : x - y = (z : ℤ_[p]))
    (hy : y ∉ Set.range (Int.cast : ℤ → ℤ_[p])) :
    ∃ N : ℕ, ∀ k ≥ N, x.digit k = y.digit k := by
  have hy_not_neg : ¬ ∃ N : ℕ, ∀ k ≥ N, y.digit k = p - 1 := by
    rw [PadicInt.exists_forall_ge_digit_eq_sub_one_iff]
    rintro ⟨a, ha⟩
    exact hy ⟨-((a + 1 : ℕ) : ℤ), by simpa using ha.symm⟩
  have hx_not_mem : x ∉ Set.range (Int.cast : ℤ → ℤ_[p]) := by
    rintro ⟨a, ha⟩
    refine hy ⟨a - z, ?_⟩
    push_cast
    linear_combination ha + hsub
  have hx_not_neg : ¬ ∃ N : ℕ, ∀ k ≥ N, x.digit k = p - 1 := by
    rw [PadicInt.exists_forall_ge_digit_eq_sub_one_iff]
    rintro ⟨a, ha⟩
    exact hx_not_mem ⟨-((a + 1 : ℕ) : ℤ), by simpa using ha.symm⟩
  rcases le_or_gt (0 : ℤ) z with hz | hz
  · lift z to ℕ using hz
    exact padicInt_digit_eventually_eq_of_sub_natCast (by simpa using hsub) hy_not_neg
  · have hneg : 0 ≤ -z := by omega
    lift -z to ℕ using hneg with m hm
    have hsub' : y - x = (m : ℤ_[p]) := by
      have hm_cast : (m : ℤ_[p]) = -(z : ℤ_[p]) := by exact_mod_cast hm
      linear_combination -hsub - hm_cast
    obtain ⟨N, hN⟩ := padicInt_digit_eventually_eq_of_sub_natCast hsub' hx_not_neg
    exact ⟨N, fun k hk ↦ (hN k hk).symm⟩

/-- Two non-negative rational integers embedded in $\mathbb{Z}_p$ have eventually equal canonical
base-$p$ digits (both tails are eventually $0$). -/
theorem padicInt_digit_eventually_eq_of_sub_intCast_nonneg {p : ℕ} [Fact p.Prime]
    {x y : ℤ_[p]} (hx : x ∈ Set.range (Nat.cast : ℕ → ℤ_[p]))
    (hy : y ∈ Set.range (Nat.cast : ℕ → ℤ_[p])) :
    ∃ N : ℕ, ∀ k ≥ N, x.digit k = y.digit k := by
  obtain ⟨Nx, hNx⟩ := (PadicInt.exists_forall_ge_digit_eq_zero_iff x).2 hx
  obtain ⟨Ny, hNy⟩ := (PadicInt.exists_forall_ge_digit_eq_zero_iff y).2 hy
  refine ⟨max Nx Ny, fun k hk ↦ ?_⟩
  rw [hNx k ((le_max_left Nx Ny).trans hk), hNy k ((le_max_right Nx Ny).trans hk)]

/-- Two negative rational integers embedded in $\mathbb{Z}_p$ have eventually equal canonical
base-$p$ digits (both tails are eventually $p - 1$). -/
theorem padicInt_digit_eventually_eq_of_sub_intCast_neg {p : ℕ} [Fact p.Prime]
    {x y : ℤ_[p]} (hx : ∃ a : ℕ, x = -((a + 1 : ℕ) : ℤ_[p]))
    (hy : ∃ b : ℕ, y = -((b + 1 : ℕ) : ℤ_[p])) :
    ∃ N : ℕ, ∀ k ≥ N, x.digit k = y.digit k := by
  obtain ⟨Nx, hNx⟩ := (PadicInt.exists_forall_ge_digit_eq_sub_one_iff x).2 hx
  obtain ⟨Ny, hNy⟩ := (PadicInt.exists_forall_ge_digit_eq_sub_one_iff y).2 hy
  refine ⟨max Nx Ny, fun k hk ↦ ?_⟩
  rw [hNx k ((le_max_left Nx Ny).trans hk), hNy k ((le_max_right Nx Ny).trans hk)]

/-- If $p$ is prime, $(p, q) = 1$, and a two-type composition contains at least one $S$-step
($m > 0$), then $p$ does not divide the cycle denominator $q^n - p^m$. -/
theorem not_dvd_denom_twoTypeMul {n p : ℕ} [NeZero n] [hp : Fact p.Prime]
    {q : ℤ} {isS : ZMod n → Bool} (hcop : IsCoprime (p : ℤ) q) (hm : 0 < totalSCount isS) :
    ¬ (p : ℤ) ∣ denom q (twoTypeMul (p : ℤ) isS) := by
  rw [denom_twoTypeMul]
  intro hdvd
  have hpow_p : (p : ℤ) ∣ (p : ℤ) ^ totalSCount isS := dvd_pow_self (p : ℤ) hm.ne'
  have hpow_q : (p : ℤ) ∣ q ^ n := by
    have hadd : (p : ℤ) ∣ (q ^ n - (p : ℤ) ^ totalSCount isS) + (p : ℤ) ^ totalSCount isS :=
      dvd_add hdvd hpow_p
    simpa using hadd
  have hcop_pow : IsCoprime (p : ℤ) (q ^ n) := hcop.pow_right
  have hunit : IsUnit (p : ℤ) := hcop_pow.isUnit_of_dvd' dvd_rfl hpow_q
  have hp1 : p = 1 := by
    have habs : ((p : ℤ)).natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 hunit
    simpa using habs
  exact hp.out.ne_one hp1

/-- Under the two-type coprimality and $m > 0$ hypotheses, $p$ does not divide the reduced
denominator of $p^e x_i$ for any exponent $e \in \mathbb{N}$ and index $i \in \mathbb{Z}$. -/
theorem not_dvd_den_pow_mul_cycleTerm {n p : ℕ} [NeZero n] [hp : Fact p.Prime]
    {q : ℤ} {isS : ZMod n → Bool} {k : ZMod n → ℤ}
    (hcop : IsCoprime (p : ℤ) q) (hm : 0 < totalSCount isS)
    (hden : denom q (twoTypeMul (p : ℤ) isS) ≠ 0) (e : ℕ) (i : ℤ) :
    ¬ p ∣ ((p : ℚ) ^ e * cycleTerm q (twoTypeMul (p : ℤ) isS) k i).den := by
  have hnot : ¬ (p : ℤ) ∣ denom q (twoTypeMul (p : ℤ) isS) :=
    not_dvd_denom_twoTypeMul hcop hm
  have hx_dvd : ((cycleTerm q (twoTypeMul (p : ℤ) isS) k i).den : ℤ) ∣
      denom q (twoTypeMul (p : ℤ) isS) := cycleTerm_den_dvd_denom hden i
  have hscaled_dvd : (((p : ℚ) ^ e * cycleTerm q (twoTypeMul (p : ℤ) isS) k i).den : ℤ) ∣
      ((cycleTerm q (twoTypeMul (p : ℤ) isS) k i).den : ℤ) := by
    set x := cycleTerm q (twoTypeMul (p : ℤ) isS) k i
    have hmul : (p : ℚ) ^ e * x = (((p : ℤ) ^ e * x.num : ℤ) : ℚ) / (x.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x]
      push_cast
      ring
    rw [hmul]
    simpa [Rat.divInt_eq_div] using Rat.den_dvd ((p : ℤ) ^ e * x.num) (x.den : ℤ)
  intro hp_dvd
  have hp_dvd_int : (p : ℤ) ∣
      (((p : ℚ) ^ e * cycleTerm q (twoTypeMul (p : ℤ) isS) k i).den : ℤ) :=
    Int.natCast_dvd_natCast.2 hp_dvd
  exact hnot (hp_dvd_int.trans (hscaled_dvd.trans hx_dvd))

/-- **Section 5 $p$-adic digit tail agreement**: for a prime $p$ coprime to $q$, a two-type
composition with at least one $S$-step ($m > 0$) and nonzero cycle denominator, if
$p^l U_0 - U_b \in \mathbb{Z}$ and the cycle term $x_i$ is not an integer, then the canonical
base-$p$ digits of $p^l x_i$ and $p^{\sigma(i, i + b)} x_{i + b}$ agree from some place value
onward. -/
theorem twoType_padicDigit_eventually_eq {n p : ℕ} [NeZero n] [hp : Fact p.Prime]
    {q : ℤ} {isS : ZMod n → Bool} {k : ZMod n → ℤ} {l b : ℕ}
    (hcop : IsCoprime (p : ℤ) q) (hm : 0 < totalSCount isS)
    (hden : denom q (twoTypeMul (p : ℤ) isS) ≠ 0)
    (hU : ∃ m : ℤ,
      (m : ℚ) = (p : ℚ) ^ l * unitTerm q (twoTypeMul (p : ℤ) isS) 0 -
        unitTerm q (twoTypeMul (p : ℤ) isS) b)
    (i : ℤ)
    (hx : ¬ ∃ m : ℤ, (m : ℚ) = cycleTerm q (twoTypeMul (p : ℤ) isS) k i) :
    ∃ N : ℕ, ∀ d ≥ N,
      (ratToPadicInt ((p : ℚ) ^ l * cycleTerm q (twoTypeMul (p : ℤ) isS) k i)
        (not_dvd_den_pow_mul_cycleTerm hcop hm hden l i)).digit d =
      (ratToPadicInt
        ((p : ℚ) ^ fragSCount isS i b * cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ)))
        (not_dvd_den_pow_mul_cycleTerm hcop hm hden
          (fragSCount isS i b) (i + (b : ℤ)))).digit d := by
  have hdiff := twoType_linearComb_isInt (k := k) hden hU i
  rcases hdiff with ⟨z, hz⟩
  set xP : ℤ_[p] :=
    ratToPadicInt ((p : ℚ) ^ l * cycleTerm q (twoTypeMul (p : ℤ) isS) k i)
      (not_dvd_den_pow_mul_cycleTerm hcop hm hden l i)
  set yP : ℤ_[p] :=
    ratToPadicInt
      ((p : ℚ) ^ fragSCount isS i b * cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ)))
      (not_dvd_den_pow_mul_cycleTerm hcop hm hden (fragSCount isS i b) (i + (b : ℤ)))
  have hsub : xP - yP = (z : ℤ_[p]) := by
    apply PadicInt.coe_inj.1
    simp only [xP, yP, PadicInt.coe_sub, ratToPadicInt_coe, PadicInt.coe_intCast]
    have hcast := congrArg (Rat.cast : ℚ → ℚ_[p]) hz.symm
    simpa using hcast
  have hy_not_int : yP ∉ Set.range (Int.cast : ℤ → ℤ_[p]) := by
    rw [ratToPadicInt_mem_range_intCast_iff]
    rintro ⟨a, ha⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, isCoprime_zero_right] at hcop
      have hp1 : p = 1 := by
        have habs : ((p : ℤ)).natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 hcop
        simpa using habs
      exact hp.out.ne_one hp1
    have hden_y : (cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ))).den = 1 := by
      have hden_dvd_pow :
          ((cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ))).den : ℤ) ∣
            (p : ℤ) ^ fragSCount isS i b := by
        set y := cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ))
        have hy_mul : (p : ℚ) ^ fragSCount isS i b * (y.num : ℚ) = (a : ℚ) * (y.den : ℚ) := by
          have h := congrArg (fun t : ℚ ↦ t * (y.den : ℚ)) ha.symm
          rw [mul_assoc, Rat.mul_den_eq_num] at h
          exact h
        have hy_int : (p : ℤ) ^ fragSCount isS i b * y.num = a * (y.den : ℤ) := by
          exact_mod_cast hy_mul
        have hdvd : (y.den : ℤ) ∣ (p : ℤ) ^ fragSCount isS i b * y.num :=
          ⟨a, by rw [hy_int, mul_comm]⟩
        have hdvd_nat : y.den ∣ ((p : ℤ) ^ fragSCount isS i b).natAbs * y.num.natAbs := by
          have hnat : (y.den : ℤ).natAbs ∣ ((p : ℤ) ^ fragSCount isS i b * y.num).natAbs :=
            Int.natAbs_dvd_natAbs.2 hdvd
          simpa [Int.natAbs_mul] using hnat
        have hdvd_nat' : y.den ∣ p ^ fragSCount isS i b := by
          have h1 := y.reduced.symm.dvd_of_dvd_mul_right hdvd_nat
          simpa using h1
        exact_mod_cast hdvd_nat'
      have hden_dvd_D :
          ((cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ))).den : ℤ) ∣
            denom q (twoTypeMul (p : ℤ) isS) := cycleTerm_den_dvd_denom hden (i + (b : ℤ))
      have hcop_p_D : IsCoprime (p : ℤ) (denom q (twoTypeMul (p : ℤ) isS)) := by
        have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
        exact hp_prime.coprime_iff_not_dvd.2 (not_dvd_denom_twoTypeMul hcop hm)
      have hcop_pow_D :
          IsCoprime ((p : ℤ) ^ fragSCount isS i b) (denom q (twoTypeMul (p : ℤ) isS)) :=
        hcop_p_D.pow_left
      have hunit : IsUnit ((cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ))).den : ℤ) :=
        hcop_pow_D.isUnit_of_dvd' hden_dvd_pow hden_dvd_D
      have habs : ((cycleTerm q (twoTypeMul (p : ℤ) isS) k (i + (b : ℤ))).den : ℤ).natAbs = 1 :=
        Int.isUnit_iff_natAbs_eq.1 hunit
      simpa using habs
    have hden_x : (cycleTerm q (twoTypeMul (p : ℤ) isS) k i).den = 1 := by
      rw [corollary_3_4 hq_ne (isCoprime_twoTypeMul isS hcop) hden (i + (b : ℤ)) i, hden_y]
    refine hx ⟨(cycleTerm q (twoTypeMul (p : ℤ) isS) k i).num, ?_⟩
    have hmul := Rat.mul_den_eq_num (cycleTerm q (twoTypeMul (p : ℤ) isS) k i)
    rw [hden_x, Nat.cast_one, mul_one] at hmul
    exact hmul.symm
  exact padicInt_digit_eventually_eq_of_sub_intCast_of_not_mem_range hsub hy_not_int

/-- **Section 5 general-base $p$-adic digit tail agreement**: for any integer $p$ with $|p| > 1$
and $(p, q) = 1$, a two-type composition with $m > 0$ and nonzero cycle denominator, if
$p^l U_0 - U_b \in \mathbb{Z}$ and $x_i \notin \mathbb{Z}$, then the canonical base-$|p|$ digits
of $p^l x_i$ and $p^{\sigma(i, i + b)} x_{i + b}$ agree from some place value onward. -/
theorem twoType_baseAdicDigit_eventually_eq {n : ℕ} [NeZero n] {q p : ℤ} (hp : 1 < p.natAbs)
    {isS : ZMod n → Bool} {k : ZMod n → ℤ} {l b : ℕ}
    (hcop : IsCoprime p q) (hm : 0 < totalSCount isS)
    (hden : denom q (twoTypeMul p isS) ≠ 0)
    (hU : ∃ m : ℤ,
      (m : ℚ) = (p : ℚ) ^ l * unitTerm q (twoTypeMul p isS) 0 -
        unitTerm q (twoTypeMul p isS) b)
    (i : ℤ)
    (hx : ¬ ∃ m : ℤ, (m : ℚ) = cycleTerm q (twoTypeMul p isS) k i) :
    ∃ N : ℕ, ∀ d ≥ N,
      baseAdicDigit p.natAbs ((p : ℚ) ^ l * cycleTerm q (twoTypeMul p isS) k i) d =
      baseAdicDigit p.natAbs
        ((p : ℚ) ^ fragSCount isS i b * cycleTerm q (twoTypeMul p isS) k (i + (b : ℤ))) d := by
  have hcop_abs : IsCoprime (p.natAbs : ℤ) q := by
    rcases Int.natAbs_eq p with hp_eq | hp_eq
    · rw [← hp_eq]; exact hcop
    · rw [show (p.natAbs : ℤ) = -p by omega]; exact hcop.neg_left
  have hnot_D : IsCoprime (p.natAbs : ℤ) (denom q (twoTypeMul p isS)) := by
    rw [denom_twoTypeMul]
    obtain ⟨u, v, huv⟩ := hcop_abs.pow_right (n := n)
    obtain ⟨w, hw⟩ := Int.natAbs_dvd.2 (dvd_pow_self p hm.ne')
    exact ⟨u + v * w, v, by linear_combination huv - v * hw⟩
  have hcop_den : ∀ e j, Nat.Coprime p.natAbs
      (((p : ℚ) ^ e * cycleTerm q (twoTypeMul p isS) k j).den) := by
    intro e j
    set r := cycleTerm q (twoTypeMul p isS) k j
    have hdvd1 : (((p : ℚ) ^ e * r).den : ℤ) ∣ (r.den : ℤ) := by
      have hmul : (p : ℚ) ^ e * r = (((p ^ e * r.num : ℤ) : ℚ) / (r.den : ℚ)) := by
        conv_lhs => rw [← Rat.num_div_den r]
        push_cast
        ring
      rw [hmul]
      simpa [Rat.divInt_eq_div] using Rat.den_dvd (p ^ e * r.num) (r.den : ℤ)
    rcases hnot_D with ⟨u, v, huv⟩
    rcases hdvd1.trans (cycleTerm_den_dvd_denom hden j) with ⟨c, hc⟩
    refine Nat.coprime_of_dvd fun t ht ht_p ht_r ↦ ?_
    have h1 : (t : ℤ) ∣ 1 := by
      rw [← huv, hc]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 ht_p) u)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 ht_r) c) v)
    have hle := Nat.le_of_dvd zero_lt_one (Int.natCast_dvd_natCast.1 h1)
    exact absurd hle (Nat.not_le_of_gt ht.one_lt)
  rcases twoType_linearComb_isInt (k := k) hden hU i with ⟨z, hz⟩
  have hy_not : ¬ ∃ a : ℤ,
      (a : ℚ) = (p : ℚ) ^ fragSCount isS i b *
        cycleTerm q (twoTypeMul p isS) k (i + (b : ℤ)) := by
    rintro ⟨a, ha⟩
    have hq_ne : q ≠ 0 := by
      rintro rfl
      rw [isCoprime_zero_right] at hcop
      have := Int.isUnit_iff_natAbs_eq.1 hcop
      omega
    have hden_y : (cycleTerm q (twoTypeMul p isS) k (i + (b : ℤ))).den = 1 := by
      set cy := cycleTerm q (twoTypeMul p isS) k (i + (b : ℤ))
      have hy_int : p ^ fragSCount isS i b * cy.num = a * (cy.den : ℤ) := by
        have h := congrArg (fun t : ℚ ↦ t * (cy.den : ℚ)) ha.symm
        rw [mul_assoc, Rat.mul_den_eq_num] at h
        exact_mod_cast h
      have hdvd_nat : cy.den ∣ p.natAbs ^ fragSCount isS i b := by
        have hd : (cy.den : ℤ) ∣ p ^ fragSCount isS i b * cy.num := ⟨a, by rw [hy_int, mul_comm]⟩
        have hn : cy.den ∣ p.natAbs ^ fragSCount isS i b * cy.num.natAbs := by
          simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hd
        exact cy.reduced.symm.dvd_of_dvd_mul_right hn
      have hunit : IsUnit (cy.den : ℤ) :=
        hnot_D.pow_left.isUnit_of_dvd'
          (by exact_mod_cast hdvd_nat) (cycleTerm_den_dvd_denom hden _)
      simpa using Int.isUnit_iff_natAbs_eq.1 hunit
    have hden_x : (cycleTerm q (twoTypeMul p isS) k i).den = 1 := by
      rw [corollary_3_4 hq_ne (isCoprime_twoTypeMul isS hcop) hden (i + (b : ℤ)) i, hden_y]
    refine hx ⟨(cycleTerm q (twoTypeMul p isS) k i).num, ?_⟩
    have hmul := Rat.mul_den_eq_num (cycleTerm q (twoTypeMul p isS) k i)
    rw [hden_x, Nat.cast_one, mul_one] at hmul
    exact hmul.symm
  exact baseAdicDigit_eventually_eq_of_sub_intCast hp (hcop_den l i)
    (hcop_den (fragSCount isS i b) (i + (b : ℤ))) hz.symm hy_not

/-! #### Counterexamples for omitted Section 5 side-conditions -/

/-- $S$-mask for the opposite-sign integer cycle counterexample ($q = 2, p = 3, n = 2$). -/
@[expose] def ceOppIsS : ZMod 2 → Bool := fun j ↦ decide (j = 0)

/-- Definitional unfolding of `ceOppIsS`. -/
theorem ceOppIsS_def (j : ZMod 2) : ceOppIsS j = decide (j = 0) := rfl

/-- Shift tuple $k = (-5, 3)$ for the opposite-sign integer cycle counterexample. -/
@[expose] def ceOppK : ZMod 2 → ℤ := fun j ↦ if j = 0 then -5 else 3

/-- Definitional unfolding of `ceOppK`. -/
theorem ceOppK_def (j : ZMod 2) : ceOppK j = if j = 0 then -5 else 3 := rfl

private lemma ce_cycleTerm_eval {n : ℕ} [NeZero n] {q p : ℤ} (isS : ZMod n → Bool)
    (k : ZMod n → ℤ) (i denVal numVal : ℤ) (hden : denom q (twoTypeMul p isS) = denVal)
    (hnum : ∑ r ∈ Finset.range n,
        (∏ t ∈ Finset.range r, twoTypeMul p isS ((i + (t : ℤ) : ℤ) : ZMod n)) *
          k ((i + (r : ℤ) : ℤ) : ZMod n) * q ^ (n - 1 - r) = numVal) :
    cycleTerm q (twoTypeMul p isS) k i = (numVal : ℚ) / (denVal : ℚ) := by
  have hnum' : cycleNum q (twoTypeMul p isS) k i = numVal := by
    simpa only [cycleNum_def, fragProd_def] using hnum
  rw [cycleTerm_def, hnum', hden]

private lemma ceOpp_denom : denom 2 (twoTypeMul 3 ceOppIsS) = 1 := by
  rw [denom_twoTypeMul, totalSCount_def]
  decide

private lemma ceOpp_cycleTerm_zero : cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 0 = -1 := by
  rw [ce_cycleTerm_eval ceOppIsS ceOppK 0 1 (-1) ceOpp_denom (by decide)]
  norm_num

private lemma ceOpp_cycleTerm_one : cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 1 = 1 := by
  rw [ce_cycleTerm_eval ceOppIsS ceOppK 1 1 1 ceOpp_denom (by decide)]
  norm_num

private lemma ceOpp_fragSCount : fragSCount ceOppIsS 0 1 = 1 := by
  rw [fragSCount_def]
  decide

/-- Counterexample to the unrestricted $p$-adic digit-agreement claim for opposite-sign integer
cycles: for $q = 2, p = 3, n = 2$, $S$ at index $0$, $k = (-5, 3)$, we have $x_0 = -1, x_1 = 1$,
$3^0 U_0 - U_1 = -1 \in \mathbb{Z}$, and $3^0 x_0 - 3^1 x_1 = -4 \in \mathbb{Z}$, yet for every
$d \ge 2$ the $d$-th $3$-adic digits of $3^0 x_0 = -1$ and $3^1 x_1 = 3$ disagree ($2 \neq 0$). -/
theorem counterexample_opposite_sign_digits_ne :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hm : 0 < totalSCount ceOppIsS := by rw [totalSCount_def]; decide
    have hden : denom 2 (twoTypeMul 3 ceOppIsS) ≠ 0 := by rw [ceOpp_denom]; norm_num
    (∃ m : ℤ,
      (m : ℚ) = (3 : ℚ) ^ 0 * unitTerm 2 (twoTypeMul 3 ceOppIsS) 0 -
        unitTerm 2 (twoTypeMul 3 ceOppIsS) 1) ∧
    (∃ m : ℤ,
      (m : ℚ) = (3 : ℚ) ^ 0 * cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 0 -
        (3 : ℚ) ^ fragSCount ceOppIsS 0 1 * cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 1) ∧
    ∀ d ≥ 2,
      (ratToPadicInt ((3 : ℚ) ^ 0 * cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 0)
        (not_dvd_den_pow_mul_cycleTerm (p := 3) hcop hm hden 0 0)).digit d ≠
      (ratToPadicInt
        ((3 : ℚ) ^ fragSCount ceOppIsS 0 1 * cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 1)
        (not_dvd_den_pow_mul_cycleTerm (p := 3) hcop hm hden
          (fragSCount ceOppIsS 0 1) 1)).digit d := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hm : 0 < totalSCount ceOppIsS := by rw [totalSCount_def]; decide
  have hden : denom 2 (twoTypeMul 3 ceOppIsS) ≠ 0 := by rw [ceOpp_denom]; norm_num
  refine ⟨⟨-1, ?_⟩, ⟨-4, ?_⟩, ?_⟩
  · rw [unitTerm_def, unitTerm_def, ceOpp_denom]
    norm_num
  · rw [ceOpp_cycleTerm_zero, ceOpp_cycleTerm_one, ceOpp_fragSCount]
    norm_num
  · intro d hd
    have hx_eq :
        ratToPadicInt ((3 : ℚ) ^ 0 * cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 0)
          (not_dvd_den_pow_mul_cycleTerm (p := 3) hcop hm hden 0 0) = (-1 : ℤ_[3]) := by
      apply PadicInt.coe_inj.1
      rw [ratToPadicInt_coe, ceOpp_cycleTerm_zero]
      norm_num
    have hy_eq :
        ratToPadicInt
          ((3 : ℚ) ^ fragSCount ceOppIsS 0 1 * cycleTerm 2 (twoTypeMul 3 ceOppIsS) ceOppK 1)
          (not_dvd_den_pow_mul_cycleTerm (p := 3) hcop hm hden (fragSCount ceOppIsS 0 1) 1) =
        ((3 : ℕ) : ℤ_[3]) := by
      apply PadicInt.coe_inj.1
      rw [ratToPadicInt_coe, PadicInt.coe_natCast, ceOpp_cycleTerm_one, ceOpp_fragSCount]
      simp
    rw [hx_eq, hy_eq, PadicInt.neg_one_digit]
    have h3_lt : 3 < 3 ^ d := by
      calc
        3 < 3 ^ 2 := by norm_num
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have h3_lt_succ : 3 < 3 ^ (d + 1) :=
      h3_lt.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self d))
    rw [PadicInt.digit_def, PadicInt.appr_natCast, PadicInt.appr_natCast,
      Nat.mod_eq_of_lt h3_lt, Nat.mod_eq_of_lt h3_lt_succ, tsub_self, Nat.zero_div]
    norm_num

/-- All-$T$ mask ($m = 0$) for the $p \mid q^n - 1$ counterexample ($q = -2, p = 3, n = 2$). -/
@[expose] def ceZeroIsS : ZMod 2 → Bool := fun _ ↦ false

/-- Definitional unfolding of `ceZeroIsS`. -/
theorem ceZeroIsS_def (j : ZMod 2) : ceZeroIsS j = false := rfl

/-- Shift tuple $k = (0, 1)$ for the $m = 0$ counterexample. -/
@[expose] def ceZeroK : ZMod 2 → ℤ := fun j ↦ if j = 0 then 0 else 1

/-- Definitional unfolding of `ceZeroK`. -/
theorem ceZeroK_def (j : ZMod 2) : ceZeroK j = if j = 0 then 0 else 1 := rfl

private lemma ceZero_totalSCount : totalSCount ceZeroIsS = 0 := by
  rw [totalSCount_def]
  decide

private lemma ceZero_denom : denom (-2) (twoTypeMul 3 ceZeroIsS) = 3 := by
  rw [denom_twoTypeMul, ceZero_totalSCount]
  norm_num

private lemma ceZero_cycleTerm_zero :
    cycleTerm (-2) (twoTypeMul 3 ceZeroIsS) ceZeroK 0 = 1 / 3 := by
  rw [ce_cycleTerm_eval ceZeroIsS ceZeroK 0 3 1 ceZero_denom (by decide)]
  norm_num

/-- Counterexample showing the need for $m > 0$ when embedding $x_i$ into $\mathbb{Z}_p$: for
$q = -2, p = 3, n = 2$, $m = 0$ (all $T$-steps), and $k = (0, 1)$, we have $(3, -2) = 1$ and
$3^0 U_0 - U_1 = 1 \in \mathbb{Z}$, yet $x_0 = 1 / 3$ satisfies $\|x_0\|_3 = 3 > 1$, so
$x_0 \notin \mathbb{Z}_3$. -/
theorem counterexample_zero_s_count_norm_gt_one :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    totalSCount ceZeroIsS = 0 ∧
    (∃ m : ℤ,
      (m : ℚ) = (3 : ℚ) ^ 0 * unitTerm (-2) (twoTypeMul 3 ceZeroIsS) 0 -
        unitTerm (-2) (twoTypeMul 3 ceZeroIsS) 1) ∧
    cycleTerm (-2) (twoTypeMul 3 ceZeroIsS) ceZeroK 0 = 1 / 3 ∧
    (1 : ℝ) < ‖((cycleTerm (-2) (twoTypeMul 3 ceZeroIsS) ceZeroK 0 : ℚ) : ℚ_[3])‖ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨ceZero_totalSCount, ⟨1, ?_⟩, ceZero_cycleTerm_zero, ?_⟩
  · rw [unitTerm_def, unitTerm_def, ceZero_denom]
    norm_num
  · rw [ceZero_cycleTerm_zero]
    have hcast : (((1 / 3 : ℚ) : ℚ_[3])) = ((3 : ℚ_[3]))⁻¹ := by
      simp
    rw [hcast, norm_inv]
    have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      simpa using Padic.norm_p (p := 3)
    rw [hnorm3, inv_inv]
    norm_num

end PadicDigits

/-! ### Part C: Concrete Section 5 worked example ($q = 2, p = 11, n = 7$) -/

section Section5Example

/-- $S$-mask for the worked Section 5 example ($n = 7$): $B_4 = S_5$, $B_6 = S_3$, and
$B_0 = B_1 = B_2 = B_3 = B_5 = T_0$. -/
@[expose] def sec5IsS : ZMod 7 → Bool :=
  fun j ↦ decide (j = 4 ∨ j = 6)

/-- Definitional unfolding of `sec5IsS`. -/
theorem sec5IsS_def (j : ZMod 7) :
    sec5IsS j = decide (j = 4 ∨ j = 6) :=
  rfl

@[simp, grind =]
theorem sec5IsS_zero : sec5IsS 0 = false := rfl

@[simp, grind =]
theorem sec5IsS_one : sec5IsS 1 = false := rfl

@[simp, grind =]
theorem sec5IsS_two : sec5IsS 2 = false := rfl

@[simp, grind =]
theorem sec5IsS_three : sec5IsS 3 = false := rfl

@[simp, grind =]
theorem sec5IsS_four : sec5IsS 4 = true := rfl

@[simp, grind =]
theorem sec5IsS_five : sec5IsS 5 = false := rfl

@[simp, grind =]
theorem sec5IsS_six : sec5IsS 6 = true := rfl

/-- Shift tuple $k = (0, 0, 0, 0, 5, 0, 3)$ on `ZMod 7` for the worked Section 5 example. -/
@[expose] def sec5K : ZMod 7 → ℤ :=
  fun j ↦ if j = 4 then 5 else if j = 6 then 3 else 0

/-- Definitional unfolding of `sec5K`. -/
theorem sec5K_def (j : ZMod 7) :
    sec5K j = if j = 4 then 5 else if j = 6 then 3 else 0 :=
  rfl

@[simp, grind =]
theorem sec5K_zero : sec5K 0 = 0 := rfl

@[simp, grind =]
theorem sec5K_one : sec5K 1 = 0 := rfl

@[simp, grind =]
theorem sec5K_two : sec5K 2 = 0 := rfl

@[simp, grind =]
theorem sec5K_three : sec5K 3 = 0 := rfl

@[simp, grind =]
theorem sec5K_four : sec5K 4 = 5 := rfl

@[simp, grind =]
theorem sec5K_five : sec5K 5 = 0 := rfl

@[simp, grind =]
theorem sec5K_six : sec5K 6 = 3 := rfl

/-- The worked Section 5 composition has $m = 2$ steps of type $S$. -/
theorem sec5_totalSCount : totalSCount sec5IsS = 2 := by
  rw [totalSCount_def]
  decide

/-- The cycle denominator of the worked Section 5 composition is $2^7 - 11^2 = 7$. -/
theorem sec5_denom : denom 2 (twoTypeMul 11 sec5IsS) = 7 := by
  rw [denom_twoTypeMul, sec5_totalSCount]
  norm_num

private lemma sec5_cycleTerm_eval (i num : ℤ)
    (h : ∑ r ∈ Finset.range 7,
        (∏ t ∈ Finset.range r, twoTypeMul 11 sec5IsS ((i + (t : ℤ) : ℤ) : ZMod 7)) *
          sec5K ((i + (r : ℤ) : ℤ) : ZMod 7) * 2 ^ (7 - 1 - r) = num) :
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K i = (num : ℚ) / 7 := by
  have hnum : cycleNum 2 (twoTypeMul 11 sec5IsS) sec5K i = num := by
    simpa only [cycleNum_def, fragProd_def] using h
  rw [cycleTerm_def, hnum, sec5_denom]
  norm_num

/-- All seven rational cycle terms $(x_0, \dots, x_6)$ of the Section 5 worked example:
$53/7, 106/7, 212/7, 424/7, 848/7, 151/7, 302/7$. -/
theorem sec5_cycleTerm :
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 0 = 53 / 7 ∧
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 1 = 106 / 7 ∧
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 2 = 212 / 7 ∧
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 3 = 424 / 7 ∧
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 4 = 848 / 7 ∧
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 5 = 151 / 7 ∧
    cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K 6 = 302 / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sec5_cycleTerm_eval 0 53 (by decide)]; norm_num
  · rw [sec5_cycleTerm_eval 1 106 (by decide)]; norm_num
  · rw [sec5_cycleTerm_eval 2 212 (by decide)]; norm_num
  · rw [sec5_cycleTerm_eval 3 424 (by decide)]; norm_num
  · rw [sec5_cycleTerm_eval 4 848 (by decide)]; norm_num
  · rw [sec5_cycleTerm_eval 5 151 (by decide)]; norm_num
  · rw [sec5_cycleTerm_eval 6 302 (by decide)]; norm_num

/-- The four integer unit-term differences in the Section 5 worked example:
$11^0 U_0 - U_3 = -1$, $11^1 U_0 - U_2 = 1$, $11^2 U_0 - U_1 = 17$, and $11^3 U_0 - U_0 = 190$. -/
theorem sec5_unitTerm_diffs :
    (11 : ℚ) ^ 0 * unitTerm 2 (twoTypeMul 11 sec5IsS) 0 -
        unitTerm 2 (twoTypeMul 11 sec5IsS) 3 = -1 ∧
    (11 : ℚ) ^ 1 * unitTerm 2 (twoTypeMul 11 sec5IsS) 0 -
        unitTerm 2 (twoTypeMul 11 sec5IsS) 2 = 1 ∧
    (11 : ℚ) ^ 2 * unitTerm 2 (twoTypeMul 11 sec5IsS) 0 -
        unitTerm 2 (twoTypeMul 11 sec5IsS) 1 = 17 ∧
    (11 : ℚ) ^ 3 * unitTerm 2 (twoTypeMul 11 sec5IsS) 0 -
        unitTerm 2 (twoTypeMul 11 sec5IsS) 0 = 190 := by
  simp only [unitTerm_def, sec5_denom]
  norm_num

/-- All four families $x_i - 11^{\sigma(i, i + 3)} x_{i + 3}$,
$11 x_i - 11^{\sigma(i, i + 2)} x_{i + 2}$, $11^2 x_i - 11^{\sigma(i, i + 1)} x_{i + 1}$, and
$11^3 x_i - x_i$ are integers for every $i \in \mathbb{Z}$. -/
theorem sec5_linearComb_isInt (i : ℤ) :
    (∃ m : ℤ,
      (m : ℚ) = (11 : ℚ) ^ 0 * cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K i -
        (11 : ℚ) ^ fragSCount sec5IsS i 3 *
          cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K (i + 3)) ∧
    (∃ m : ℤ,
      (m : ℚ) = (11 : ℚ) ^ 1 * cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K i -
        (11 : ℚ) ^ fragSCount sec5IsS i 2 *
          cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K (i + 2)) ∧
    (∃ m : ℤ,
      (m : ℚ) = (11 : ℚ) ^ 2 * cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K i -
        (11 : ℚ) ^ fragSCount sec5IsS i 1 *
          cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K (i + 1)) ∧
    (∃ m : ℤ,
      (m : ℚ) = (11 : ℚ) ^ 3 * cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K i -
        (11 : ℚ) ^ fragSCount sec5IsS i 0 *
          cycleTerm 2 (twoTypeMul 11 sec5IsS) sec5K i) := by
  have hden : denom 2 (twoTypeMul 11 sec5IsS) ≠ 0 := by rw [sec5_denom]; norm_num
  obtain ⟨h0, h1, h2, h3⟩ := sec5_unitTerm_diffs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := twoType_linearComb_isInt (p := 11) (l := 0) (b := 3) (k := sec5K) hden
      ⟨-1, by simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using h0.symm⟩ i
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h
  · have h := twoType_linearComb_isInt (p := 11) (l := 1) (b := 2) (k := sec5K) hden
      ⟨1, by simpa only [Int.cast_one, Int.cast_ofNat] using h1.symm⟩ i
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h
  · have h := twoType_linearComb_isInt (p := 11) (l := 2) (b := 1) (k := sec5K) hden
      ⟨17, by simpa only [Int.cast_ofNat] using h2.symm⟩ i
    simpa only [Int.cast_ofNat, Nat.cast_one] using h
  · have h := twoType_linearComb_isInt (p := 11) (l := 3) (b := 0) (k := sec5K) hden
      ⟨190, by simpa only [Int.cast_ofNat] using h3.symm⟩ i
    simpa only [Int.cast_ofNat, Nat.cast_zero, add_zero] using h

/-- Congruence criterion for computing the $k$-th truncation `appr k` of `ratToPadicInt r hr`:
if $0 \le A < p^k$ and $d A - a = p^k c$ with $r = a / d$ and $p \nmid d$, then
`(ratToPadicInt r hr).appr k = A`. -/
theorem padicInt_appr_of_rat_mul_eq {p : ℕ} [hp : Fact p.Prime] {r : ℚ} (hr : ¬ p ∣ r.den)
    {k A : ℕ} {a d c : ℤ} (hA : A < p ^ k) (hd : ¬ (p : ℤ) ∣ d)
    (hr_eq : r = (a : ℚ) / (d : ℚ)) (hcong : d * (A : ℤ) - a = (p : ℤ) ^ k * c) :
    (ratToPadicInt r hr).appr k = A := by
  refine padicInt_appr_eq_of_lt_of_dvd_sub hA ?_
  have hd_unit : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_intCast_iff.2 hd
  rcases hd_unit with ⟨u, hu⟩
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0
    have hd_zero : d = 0 := by exact_mod_cast h0
    exact hd (by rw [hd_zero]; exact dvd_zero _)
  have hmul_zp : (d : ℤ_[p]) * (ratToPadicInt r hr - (A : ℤ_[p])) =
      (p : ℤ_[p]) ^ k * (-(c : ℤ_[p])) := by
    apply PadicInt.coe_inj.1
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_intCast, PadicInt.coe_natCast,
      PadicInt.coe_pow, PadicInt.coe_neg, ratToPadicInt_coe]
    have hrat : (d : ℚ) * (r - (A : ℚ)) = (p : ℚ) ^ k * (-(c : ℚ)) := by
      rw [hr_eq, mul_sub, mul_div_cancel₀ _ hd0]
      have hcongQ : (d : ℚ) * (A : ℚ) - (a : ℚ) = (p : ℚ) ^ k * (c : ℚ) := by
        exact_mod_cast hcong
      linarith
    have hqp := congrArg (Rat.cast : ℚ → ℚ_[p]) hrat
    simpa using hqp
  refine ⟨↑u⁻¹ * (-(c : ℤ_[p])), ?_⟩
  calc
    ratToPadicInt r hr - (A : ℤ_[p])
        = ↑u⁻¹ * ((u : ℤ_[p]) * (ratToPadicInt r hr - (A : ℤ_[p]))) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑u⁻¹ * ((d : ℤ_[p]) * (ratToPadicInt r hr - (A : ℤ_[p]))) := by rw [hu]
    _ = ↑u⁻¹ * ((p : ℤ_[p]) ^ k * (-(c : ℤ_[p]))) := by rw [hmul_zp]
    _ = (p : ℤ_[p]) ^ k * (↑u⁻¹ * (-(c : ℤ_[p]))) := by ring

/-- Recovering the $j$-th canonical base-$p$ digit ($j < k$) directly from the $k$-th truncation
`x.appr k` via `(x.appr k / p ^ j) % p`. -/
theorem padicInt_digit_eq_appr_div_mod {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p]) {j k : ℕ}
    (hjk : j < k) :
    x.digit j = (x.appr k / p ^ j) % p := by
  have hj1 : j + 1 ≤ k := hjk
  have hmod : x.appr (j + 1) = x.appr k % p ^ (j + 1) := by
    have hdvd : (p : ℤ_[p]) ^ (j + 1) ∣ x - ((x.appr k % p ^ (j + 1) : ℕ) : ℤ_[p]) := by
      have h1 : (p : ℤ_[p]) ^ k ∣ x - (x.appr k : ℤ_[p]) := PadicInt.dvd_sub_appr x k
      have h2 : (p : ℤ_[p]) ^ (j + 1) ∣ x - (x.appr k : ℤ_[p]) :=
        (pow_dvd_pow (p : ℤ_[p]) hj1).trans h1
      have h3 : (p : ℤ_[p]) ^ (j + 1) ∣
          (x.appr k : ℤ_[p]) - ((x.appr k % p ^ (j + 1) : ℕ) : ℤ_[p]) := by
        refine ⟨((x.appr k / p ^ (j + 1) : ℕ) : ℤ_[p]), ?_⟩
        have hdiv : p ^ (j + 1) * (x.appr k / p ^ (j + 1)) + x.appr k % p ^ (j + 1) = x.appr k :=
          Nat.div_add_mod (x.appr k) (p ^ (j + 1))
        have hdiv_zp :
            (p : ℤ_[p]) ^ (j + 1) * ((x.appr k / p ^ (j + 1) : ℕ) : ℤ_[p]) +
              ((x.appr k % p ^ (j + 1) : ℕ) : ℤ_[p]) = (x.appr k : ℤ_[p]) := by
          exact_mod_cast hdiv
        linear_combination -hdiv_zp
      simpa using dvd_add h2 h3
    exact padicInt_appr_eq_of_lt_of_dvd_sub (Nat.mod_lt _ (pow_pos hp.out.pos (j + 1))) hdvd
  rw [PadicInt.digit_eq_appr_div, hmod, pow_succ, Nat.mod_mul_right_div_self]

/-- For prime $p \nmid r.\mathrm{den}$, `baseAdicAppr p r k` agrees with
`(ratToPadicInt r hr).appr k`. -/
theorem baseAdicAppr_eq_padicInt_appr {p : ℕ} [hp : Fact p.Prime] {r : ℚ} (hr : ¬ p ∣ r.den)
    (k : ℕ) :
    baseAdicAppr p r k = (ratToPadicInt r hr).appr k := by
  have hcop : Nat.Coprime p r.den := (Nat.Prime.coprime_iff_not_dvd hp.out).2 hr
  have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  have hlt : baseAdicAppr p r k < p ^ k := ZMod.val_lt _
  have hdvd : (p : ℤ) ^ k ∣ (r.den : ℤ) * (baseAdicAppr p r k : ℤ) - r.num :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (by push_cast; exact sub_eq_zero.2 (baseAdicAppr_mul_den hp.out.one_lt hcop k))
  rcases hdvd with ⟨c, hc⟩
  have hd_not : ¬ (p : ℤ) ∣ (r.den : ℤ) := fun h ↦ hr (Int.natCast_dvd_natCast.1 h)
  exact (padicInt_appr_of_rat_mul_eq hr hlt hd_not (Rat.num_div_den r).symm hc).symm

/-- For prime $p \nmid r.\mathrm{den}$, `baseAdicDigit p r d` agrees with
`(ratToPadicInt r hr).digit d`. -/
theorem baseAdicDigit_eq_padicInt_digit {p : ℕ} [hp : Fact p.Prime] {r : ℚ} (hr : ¬ p ∣ r.den)
    (d : ℕ) :
    baseAdicDigit p r d = (ratToPadicInt r hr).digit d := by
  rw [baseAdicDigit_def, baseAdicAppr_eq_padicInt_appr, ← PadicInt.digit_eq_appr_div]
  exact Nat.mod_eq_of_lt ((ratToPadicInt r hr).digit_lt d)

/-- For every integer $a$, $11$ does not divide the reduced denominator of $a / 7$. -/
theorem not_dvd_eleven_den_div_seven (a : ℤ) : ¬ 11 ∣ ((a : ℚ) / 7).den := by
  have hdvd : (((a : ℚ) / 7).den : ℤ) ∣ 7 := by
    simpa [Rat.divInt_eq_div] using Rat.den_dvd a 7
  intro h11
  have h11_dvd_7 : (11 : ℤ) ∣ 7 := (Int.natCast_dvd_natCast.2 h11).trans hdvd
  norm_num at h11_dvd_7

private lemma appr_ten_div_seven (a c : ℤ) (A : ℕ) (hA : A < 11 ^ 10)
    (hcong : 7 * (A : ℤ) - a = (11 : ℤ) ^ 10 * c) :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    (ratToPadicInt ((a : ℚ) / 7) (not_dvd_eleven_den_div_seven a)).appr 10 = A := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact padicInt_appr_of_rat_mul_eq (p := 11) (not_dvd_eleven_den_div_seven a) hA
    (by norm_num) (by norm_num) hcong

private lemma digit_list_eq_of_appr_ten {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {A : ℕ}
    {ds : List ℕ} (happr : x.appr 10 = A)
    (hds : List.ofFn (fun j : Fin 10 ↦ (A / p ^ (j : ℕ)) % p) = ds) :
    List.ofFn (fun j : Fin 10 ↦ x.digit (j : ℕ)) = ds := by
  rw [← hds]
  congr 1
  ext j
  rw [padicInt_digit_eq_appr_div_mod x j.isLt, happr]

/-- Exact $10$-digit $11$-adic truncations (`appr 10`) for all seven rational cycle terms
$53/7, 106/7, 212/7, 424/7, 848/7, 151/7, 302/7$ in the Section 5 worked example. -/
theorem sec5_ratToPadicInt_appr_ten :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    (ratToPadicInt (53 / 7) (not_dvd_eleven_den_div_seven 53)).appr 10 = 22232078237 ∧
    (ratToPadicInt (106 / 7) (not_dvd_eleven_den_div_seven 106)).appr 10 = 18526731873 ∧
    (ratToPadicInt (212 / 7) (not_dvd_eleven_den_div_seven 212)).appr 10 = 11116039145 ∧
    (ratToPadicInt (424 / 7) (not_dvd_eleven_den_div_seven 424)).appr 10 = 22232078290 ∧
    (ratToPadicInt (848 / 7) (not_dvd_eleven_den_div_seven 848)).appr 10 = 18526731979 ∧
    (ratToPadicInt (151 / 7) (not_dvd_eleven_den_div_seven 151)).appr 10 = 22232078251 ∧
    (ratToPadicInt (302 / 7) (not_dvd_eleven_den_div_seven 302)).appr 10 = 18526731901 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact appr_ten_div_seven 53 6 22232078237 (by norm_num) (by norm_num)
  · exact appr_ten_div_seven 106 5 18526731873 (by norm_num) (by norm_num)
  · exact appr_ten_div_seven 212 3 11116039145 (by norm_num) (by norm_num)
  · exact appr_ten_div_seven 424 6 22232078290 (by norm_num) (by norm_num)
  · exact appr_ten_div_seven 848 5 18526731979 (by norm_num) (by norm_num)
  · exact appr_ten_div_seven 151 6 22232078251 (by norm_num) (by norm_num)
  · exact appr_ten_div_seven 302 5 18526731901 (by norm_num) (by norm_num)

/-- Verification of the first ten $11$-adic digits $(d_0, \dots, d_9)$ (from least to most
significant place value) for all seven rows of the displayed Section 5 table. -/
theorem sec5_digits_table :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (53 / 7) (not_dvd_eleven_den_div_seven 53)).digit j) =
      [6, 8, 4, 9, 7, 4, 9, 7, 4, 9] ∧
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (302 / 7) (not_dvd_eleven_den_div_seven 302)).digit j) =
      [7, 8, 9, 7, 4, 9, 7, 4, 9, 7] ∧
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (151 / 7) (not_dvd_eleven_den_div_seven 151)).digit j) =
      [9, 9, 4, 9, 7, 4, 9, 7, 4, 9] ∧
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (848 / 7) (not_dvd_eleven_den_div_seven 848)).digit j) =
      [8, 4, 10, 7, 4, 9, 7, 4, 9, 7] ∧
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (424 / 7) (not_dvd_eleven_den_div_seven 424)).digit j) =
      [4, 2, 5, 9, 7, 4, 9, 7, 4, 9] ∧
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (212 / 7) (not_dvd_eleven_den_div_seven 212)).digit j) =
      [2, 1, 8, 4, 9, 7, 4, 9, 7, 4] ∧
    List.ofFn (fun j : Fin 10 ↦
        (ratToPadicInt (106 / 7) (not_dvd_eleven_den_div_seven 106)).digit j) =
      [1, 6, 9, 7, 4, 9, 7, 4, 9, 7] := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := sec5_ratToPadicInt_appr_ten
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact digit_list_eq_of_appr_ten h0 (by decide)
  · exact digit_list_eq_of_appr_ten h6 (by decide)
  · exact digit_list_eq_of_appr_ten h5 (by decide)
  · exact digit_list_eq_of_appr_ten h4 (by decide)
  · exact digit_list_eq_of_appr_ten h3 (by decide)
  · exact digit_list_eq_of_appr_ten h2 (by decide)
  · exact digit_list_eq_of_appr_ten h1 (by decide)

/-- Period-$3$ tail recurrence for $x_0 = 53 / 7$ in $\mathbb{Z}_{11}$: from the identity
$53 / 7 = 94 + 11^2 (-5 / 7)$ and $(11^3 - 1)(-5 / 7) = -950$, the digits from place $2$ onward
repeat $(4, 9, 7)$ periodically (`d (n + 3) = d n` for all $n \ge 2$). -/
theorem sec5_digit_period_three_x0 :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∀ n ≥ 2,
      (ratToPadicInt (53 / 7) (not_dvd_eleven_den_div_seven 53)).digit (n + 3) =
        (ratToPadicInt (53 / 7) (not_dvd_eleven_den_div_seven 53)).digit n := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  set x : ℤ_[11] := ratToPadicInt (53 / 7) (not_dvd_eleven_den_div_seven 53)
  set y : ℤ_[11] := ratToPadicInt (-5 / 7) (not_dvd_eleven_den_div_seven (-5))
  have hxy : x = ((94 : ℕ) : ℤ_[11]) + ((11 : ℕ) : ℤ_[11]) ^ 2 * y := by
    apply PadicInt.coe_inj.1
    rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_natCast]
    have hx_coe : (x : ℚ_[11]) = ((53 / 7 : ℚ) : ℚ_[11]) := rfl
    have hy_coe : (y : ℚ_[11]) = ((-5 / 7 : ℚ) : ℚ_[11]) := rfl
    rw [hx_coe, hy_coe]
    have hrat : (53 : ℚ) / 7 = (94 : ℕ) + (11 : ℕ) ^ 2 * (-5 / 7) := by norm_num
    simpa using congrArg (Rat.cast : ℚ → ℚ_[11]) hrat
  have hx_appr : x.appr 2 = 94 :=
    padicInt_appr_eq_of_lt_of_dvd_sub (by norm_num) ⟨y, by linear_combination hxy⟩
  have hshift2 : (PadicInt.digitShift (p := 11))^[2] x = y := by
    have heq := PadicInt.eq_appr_add_pow_mul_iterate_digitShift x 2
    rw [hx_appr] at heq
    have hp0 : (11 : ℤ_[11]) ^ 2 ≠ 0 := by norm_num
    exact mul_left_cancel₀ hp0 (by linear_combination -heq + hxy)
  have hy_eq : (((11 : ℕ) : ℤ_[11]) ^ 3 - 1) * y = -((950 : ℕ) : ℤ_[11]) := by
    apply PadicInt.coe_inj.1
    rw [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_one, PadicInt.coe_neg, PadicInt.coe_natCast]
    have hy_coe : (y : ℚ_[11]) = ((-5 / 7 : ℚ) : ℚ_[11]) := rfl
    rw [hy_coe]
    have hrat : ((11 : ℕ) ^ 3 - 1 : ℚ) * (-5 / 7) = -(950 : ℕ) := by norm_num
    simpa using congrArg (Rat.cast : ℚ → ℚ_[11]) hrat
  have hy_appr : y.appr 3 = 950 :=
    padicInt_appr_eq_of_lt_of_dvd_sub (by norm_num) ⟨y, by linear_combination -hy_eq⟩
  have hy_shift : (PadicInt.digitShift (p := 11))^[3] y = y := by
    have heq := PadicInt.eq_appr_add_pow_mul_iterate_digitShift y 3
    rw [hy_appr] at heq
    have hp0 : (11 : ℤ_[11]) ^ 3 ≠ 0 := by norm_num
    exact mul_left_cancel₀ hp0 (by linear_combination -heq - hy_eq)
  have hper :
      (PadicInt.digitShift (p := 11))^[2 + 3] x = (PadicInt.digitShift (p := 11))^[2] x := by
    rw [add_comm 2 3, Function.iterate_add_apply, hshift2, hy_shift]
  exact (PadicInt.forall_ge_digit_add_eq_iff_iterate_digitShift_eq x 2 3).2 hper

end Section5Example

/-! ### Part D: Standard Collatz cycles $P_1, \dots, P_5$, converse refutation, and $P_i^k$ -/

section StandardCollatz

/-- The accelerated $3x + 1$ Collatz step on $\mathbb{Z}$: $x / 2$ if $x$ is even, and
$(3 x + 1) / 2$ if $x$ is odd. -/
@[expose] def collatzStep (x : ℤ) : ℤ :=
  if Even x then x / 2 else (3 * x + 1) / 2

/-- Definitional unfolding of `collatzStep`. -/
theorem collatzStep_def (x : ℤ) :
    collatzStep x = if Even x then x / 2 else (3 * x + 1) / 2 :=
  rfl

/-- Shift tuple for a standard $3x + 1$ two-type composition: $k_j = 1$ at $S$-positions and
$k_j = 0$ at $T$-positions. -/
@[expose] def collatzK {n : ℕ} (isS : ZMod n → Bool) (j : ZMod n) : ℤ :=
  if isS j then 1 else 0

/-- Definitional unfolding of `collatzK`. -/
theorem collatzK_def {n : ℕ} (isS : ZMod n → Bool) (j : ZMod n) :
    collatzK isS j = if isS j then 1 else 0 :=
  rfl

/-- Mask for $P_1 = T$ ($n = 1$, $x_0 = 0$). -/
@[expose] def p1IsS : ZMod 1 → Bool := fun _ ↦ false

/-- Definitional unfolding of `p1IsS`. -/
theorem p1IsS_def (j : ZMod 1) : p1IsS j = false := rfl

/-- Mask for $P_2 = S$ ($n = 1$, $x_0 = -1$). -/
@[expose] def p2IsS : ZMod 1 → Bool := fun _ ↦ true

/-- Definitional unfolding of `p2IsS`. -/
theorem p2IsS_def (j : ZMod 1) : p2IsS j = true := rfl

/-- Mask for $P_3 = T \circ S$ ($n = 2$, $x_0 = 1$). -/
@[expose] def p3IsS : ZMod 2 → Bool := fun j ↦ decide (j = 1)

/-- Definitional unfolding of `p3IsS`. -/
theorem p3IsS_def (j : ZMod 2) : p3IsS j = decide (j = 1) := rfl

/-- Mask for $P_4 = T \circ S \circ S$ ($n = 3$, $x_0 = -5$). -/
@[expose] def p4IsS : ZMod 3 → Bool := fun j ↦ decide (j = 1 ∨ j = 2)

/-- Definitional unfolding of `p4IsS`. -/
theorem p4IsS_def (j : ZMod 3) : p4IsS j = decide (j = 1 ∨ j = 2) := rfl

/-- Mask for
$P_5 = T \circ T \circ T \circ S \circ S \circ S \circ T \circ S \circ S \circ S \circ S$
($n = 11$, $x_0 = -17$). -/
@[expose] def p5IsS : ZMod 11 → Bool :=
  fun j ↦ decide (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10)

/-- Definitional unfolding of `p5IsS`. -/
theorem p5IsS_def (j : ZMod 11) :
    p5IsS j = decide (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) :=
  rfl

/-- Cycle denominator for $P_1 = T$: $2^1 - 1 = 1$. -/
theorem p1_denom : denom 2 (twoTypeMul 3 p1IsS) = 1 := by
  rw [denom_twoTypeMul, totalSCount_def]
  decide

/-- Cycle denominator for $P_2 = S$: $2^1 - 3 = -1$. -/
theorem p2_denom : denom 2 (twoTypeMul 3 p2IsS) = -1 := by
  rw [denom_twoTypeMul, totalSCount_def]
  decide

/-- Cycle denominator for $P_3 = T \circ S$: $2^2 - 3 = 1$. -/
theorem p3_denom : denom 2 (twoTypeMul 3 p3IsS) = 1 := by
  rw [denom_twoTypeMul, totalSCount_def]
  decide

/-- Cycle denominator for $P_4 = T \circ S \circ S$: $2^3 - 3^2 = -1$. -/
theorem p4_denom : denom 2 (twoTypeMul 3 p4IsS) = -1 := by
  rw [denom_twoTypeMul, totalSCount_def]
  decide

/-- Cycle denominator for $P_5$: $2^{11} - 3^7 = -139$. -/
theorem p5_denom : denom 2 (twoTypeMul 3 p5IsS) = -139 := by
  rw [denom_twoTypeMul, totalSCount_def]
  have hcnt : (Finset.univ.filter (fun j : ZMod 11 ↦ p5IsS j = true)).card = 7 := by decide
  rw [hcnt]
  norm_num

private lemma collatz_cycleTerm_zero_eval {n : ℕ} [NeZero n] (isS : ZMod n → Bool)
    (denVal numVal : ℤ) (hden : denom 2 (twoTypeMul 3 isS) = denVal)
    (hnum : ∑ r ∈ Finset.range n,
        (∏ t ∈ Finset.range r, twoTypeMul 3 isS ((0 + (t : ℤ) : ℤ) : ZMod n)) *
          collatzK isS ((0 + (r : ℤ) : ℤ) : ZMod n) * 2 ^ (n - 1 - r) = numVal) :
    cycleTerm 2 (twoTypeMul 3 isS) (collatzK isS) 0 = (numVal : ℚ) / (denVal : ℚ) := by
  have hnum' : cycleNum 2 (twoTypeMul 3 isS) (collatzK isS) 0 = numVal := by
    simpa only [cycleNum_def, fragProd_def] using hnum
  rw [cycleTerm_def, hnum', hden]

/-- Fixed point of $P_1 = T$: $x_0 = 0$. -/
theorem p1_cycleTerm_zero : cycleTerm 2 (twoTypeMul 3 p1IsS) (collatzK p1IsS) 0 = 0 := by
  rw [collatz_cycleTerm_zero_eval p1IsS 1 0 p1_denom (by decide)]
  norm_num

/-- Fixed point of $P_2 = S$: $x_0 = -1$. -/
theorem p2_cycleTerm_zero : cycleTerm 2 (twoTypeMul 3 p2IsS) (collatzK p2IsS) 0 = -1 := by
  rw [collatz_cycleTerm_zero_eval p2IsS (-1) 1 p2_denom (by decide)]
  norm_num

/-- Fixed point of $P_3 = T \circ S$: $x_0 = 1$. -/
theorem p3_cycleTerm_zero : cycleTerm 2 (twoTypeMul 3 p3IsS) (collatzK p3IsS) 0 = 1 := by
  rw [collatz_cycleTerm_zero_eval p3IsS 1 1 p3_denom (by decide)]
  norm_num

/-- Fixed point of $P_4 = T \circ S \circ S$: $x_0 = -5$. -/
theorem p4_cycleTerm_zero : cycleTerm 2 (twoTypeMul 3 p4IsS) (collatzK p4IsS) 0 = -5 := by
  rw [collatz_cycleTerm_zero_eval p4IsS (-1) 5 p4_denom (by decide)]
  norm_num

/-- Fixed point of $P_5$: $x_0 = -17$. -/
theorem p5_cycleTerm_zero : cycleTerm 2 (twoTypeMul 3 p5IsS) (collatzK p5IsS) 0 = -17 := by
  rw [collatz_cycleTerm_zero_eval p5IsS (-139) 2363 p5_denom (by decide)]
  norm_num

/-- Direct verification that $0, -1, 1, -5, -17$ are periodic points of `collatzStep` with periods
$1, 1, 2, 3, 11$, respectively. -/
theorem collatz_known_cycles :
    collatzStep^[1] 0 = 0 ∧
    collatzStep^[1] (-1) = -1 ∧
    collatzStep^[2] 1 = 1 ∧
    collatzStep^[3] (-5) = -5 ∧
    collatzStep^[11] (-17) = -17 := by
  decide

private lemma p5_cycleTerm_isInt (i : ℤ) :
    ∃ m : ℤ, (m : ℚ) = cycleTerm 2 (twoTypeMul 3 p5IsS) (collatzK p5IsS) i := by
  have hcop : ∀ l, IsCoprime (twoTypeMul 3 p5IsS l) 2 :=
    isCoprime_twoTypeMul p5IsS ⟨1, -1, by norm_num⟩
  have hden : denom 2 (twoTypeMul 3 p5IsS) ≠ 0 := by rw [p5_denom]; norm_num
  exact corollary_3_5 (by norm_num) hcop hden ⟨-17, by simpa using p5_cycleTerm_zero.symm⟩ i

private lemma p5_unitTerm_zero_add_one_not_int :
    ¬ ∃ m : ℤ,
      (m : ℚ) =
        ((1 : ℤ) : ℚ) * unitTerm 2 (twoTypeMul 3 p5IsS) 0 +
        ((1 : ℤ) : ℚ) * unitTerm 2 (twoTypeMul 3 p5IsS) 1 := by
  have hden : denom 2 (twoTypeMul 3 p5IsS) ≠ 0 := by rw [p5_denom]; norm_num
  rw [exists_int_linearComb_unitTerm_iff hden, p5_denom]
  norm_num

/-- Refutation of the converse of `theorem_3_1`: even under the paper's standing hypotheses
($n > 1$, $q \neq 0$, $p_j \neq 0$, $(p_j, q) = 1$, $q^n - p_0 \cdots p_{n-1} \neq 0$,
$\alpha, \beta \neq 0$, $0 < b < n$), $P_5$ ($q = 2, n = 11$) with $(\alpha, \beta, b) = (1, 1, 1)$
satisfies $\alpha x_i + \beta (p_i \cdots p_{i + b - 1}) x_{i + b} \in \mathbb{Z}$ for all
$0 \le i < i + b < 11$, yet $\alpha U_0 + \beta U_b \notin \mathbb{Z}$. -/
theorem theorem_3_1_converse_false :
    ¬ ∀ {n : ℕ} [NeZero n] {q : ℤ} {p k : ZMod n → ℤ},
        1 < n → q ≠ 0 → (∀ j, p j ≠ 0) → (∀ j, IsCoprime (p j) q) → denom q p ≠ 0 →
        ∀ {α β : ℤ} {b : ℕ},
          α ≠ 0 → β ≠ 0 → 0 < b → b < n →
          (∀ {i : ℕ}, i < i + b → i + b < n →
            ∃ m : ℤ, (m : ℚ) =
              (α : ℚ) * cycleTerm q p k (i : ℤ) +
                (β : ℚ) * (fragProd p (i : ℤ) b : ℚ) *
                  cycleTerm q p k ((i : ℤ) + (b : ℤ))) →
          ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b := by
  intro hconv
  have hp0 : ∀ j : ZMod 11, twoTypeMul 3 p5IsS j ≠ 0 := by
    intro j
    rw [twoTypeMul_def]
    split_ifs <;> decide
  have hcop : ∀ j : ZMod 11, IsCoprime (twoTypeMul 3 p5IsS j) 2 :=
    isCoprime_twoTypeMul p5IsS ⟨1, -1, by norm_num⟩
  have hden : denom 2 (twoTypeMul 3 p5IsS) ≠ 0 := by rw [p5_denom]; norm_num
  have hU :=
    hconv (p := twoTypeMul 3 p5IsS) (k := collatzK p5IsS)
      (by decide) (by decide) hp0 hcop hden
      (α := 1) (β := 1) (b := 1) (by decide) (by decide) (by decide) (by decide)
      (fun {i} _ _ ↦ by
        rcases p5_cycleTerm_isInt (i : ℤ) with ⟨m₁, hm₁⟩
        rcases p5_cycleTerm_isInt ((i : ℤ) + (1 : ℕ)) with ⟨m₂, hm₂⟩
        refine ⟨m₁ + fragProd (twoTypeMul 3 p5IsS) (i : ℤ) 1 * m₂, ?_⟩
        rw [Int.cast_add, Int.cast_mul, hm₁, hm₂]
        simp only [Int.cast_one, one_mul])
  exact p5_unitTerm_zero_add_one_not_int hU

/-- Refutation of the converse of `corollary_3_2`: even under the paper's standing hypotheses
($n > 1$, $q \neq 0$, $p_j \neq 0$, $(p_j, q) = 1$, $q^n - p_0 \cdots p_{n-1} \neq 0$,
$\alpha, \beta \neq 0$, $0 < b < n$), $P_5$ ($q = 2, n = 11$) with $(\alpha, \beta, b) = (1, 1, 1)$
satisfies $\alpha x_i + \beta (p_i \cdots p_{i + b - 1}) x_{i + b} \in \mathbb{Z}$ for all
$i \in \mathbb{Z}$, yet $\alpha U_0 + \beta U_b \notin \mathbb{Z}$. -/
theorem corollary_3_2_converse_false :
    ¬ ∀ {n : ℕ} [NeZero n] {q : ℤ} {p k : ZMod n → ℤ},
        1 < n → q ≠ 0 → (∀ j, p j ≠ 0) → (∀ j, IsCoprime (p j) q) → denom q p ≠ 0 →
        ∀ {α β : ℤ} {b : ℕ},
          α ≠ 0 → β ≠ 0 → 0 < b → b < n →
          (∀ i : ℤ,
            ∃ m : ℤ, (m : ℚ) =
              (α : ℚ) * cycleTerm q p k i +
                (β : ℚ) * (fragProd p i b : ℚ) * cycleTerm q p k (i + (b : ℤ))) →
          ∃ m : ℤ, (m : ℚ) = (α : ℚ) * unitTerm q p 0 + (β : ℚ) * unitTerm q p b := by
  intro hconv
  have hp0 : ∀ j : ZMod 11, twoTypeMul 3 p5IsS j ≠ 0 := by
    intro j
    rw [twoTypeMul_def]
    split_ifs <;> decide
  have hcop : ∀ j : ZMod 11, IsCoprime (twoTypeMul 3 p5IsS j) 2 :=
    isCoprime_twoTypeMul p5IsS ⟨1, -1, by norm_num⟩
  have hden : denom 2 (twoTypeMul 3 p5IsS) ≠ 0 := by rw [p5_denom]; norm_num
  have hU :=
    hconv (p := twoTypeMul 3 p5IsS) (k := collatzK p5IsS)
      (by decide) (by decide) hp0 hcop hden
      (α := 1) (β := 1) (b := 1) (by decide) (by decide) (by decide) (by decide)
      (fun i ↦ by
        rcases p5_cycleTerm_isInt i with ⟨m₁, hm₁⟩
        rcases p5_cycleTerm_isInt (i + (1 : ℕ)) with ⟨m₂, hm₂⟩
        refine ⟨m₁ + fragProd (twoTypeMul 3 p5IsS) i 1 * m₂, ?_⟩
        rw [Int.cast_add, Int.cast_mul, hm₁, hm₂]
        simp only [Int.cast_one, one_mul])
  exact p5_unitTerm_zero_add_one_not_int hU

/-! #### Iterated compositions $P_i^k$ ($k \ge 1$) -/

/-- The $k$-fold periodic repetition of a length-$n$ mask `isS` to a mask on `ZMod (k * n)`. -/
@[expose] def repeatMask {n : ℕ} (k : ℕ) (isS : ZMod n → Bool) (j : ZMod (k * n)) : Bool :=
  isS ((j.val : ℤ) : ZMod n)

/-- Definitional unfolding of `repeatMask`. -/
theorem repeatMask_def {n : ℕ} (k : ℕ) (isS : ZMod n → Bool) (j : ZMod (k * n)) :
    repeatMask k isS j = isS ((j.val : ℤ) : ZMod n) :=
  rfl

private lemma repeatMask_natCast {n k : ℕ} (isS : ZMod n → Bool) (t : ℕ) :
    repeatMask k isS (t : ZMod (k * n)) = isS (t : ZMod n) := by
  rw [repeatMask_def]
  have hval : (t : ZMod (k * n)).val = t % (k * n) := ZMod.val_natCast (k * n) t
  rw [hval, Int.cast_natCast]
  congr 1
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_mod_of_dvd t (dvd_mul_left n k)]

private lemma step_repeat_natCast {n k : ℕ} (isS : ZMod n → Bool)
    (t : ℕ) (x : ℚ) :
    step 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) (t : ℤ) x =
      step 2 (twoTypeMul 3 isS) (collatzK isS) (t : ℤ) x := by
  have hmask : repeatMask k isS ((t : ℤ) : ZMod (k * n)) = isS ((t : ℤ) : ZMod n) := by
    simpa using repeatMask_natCast (k := k) isS t
  rw [step_def, step_def, twoTypeMul_def, twoTypeMul_def, collatzK_def, collatzK_def, hmask]

private lemma compFrom_repeat_eq {n k : ℕ} (isS : ZMod n → Bool)
    (i m : ℕ) (x : ℚ) :
    compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) (i : ℤ) m x =
      compFrom 2 (twoTypeMul 3 isS) (collatzK isS) (i : ℤ) m x := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [compFrom_succ, compFrom_succ, step_repeat_natCast]
    have hidx : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hidx, ih (i + 1)]

/-- For $n \ge 1$ and $k \ge 1$, the cycle denominator of the $k$-fold repeated standard Collatz
composition is nonzero. -/
theorem denom_twoTypeMul_repeat_ne_zero {n k : ℕ} [NeZero n] [NeZero k]
    (isS : ZMod n → Bool) :
    denom 2 (twoTypeMul 3 (repeatMask k isS)) ≠ 0 :=
  denom_ne_zero_of_one_lt_natAbs (by decide)
    (isCoprime_twoTypeMul (repeatMask k isS) ⟨1, -1, by norm_num⟩)

/-- The cyclic composition of a $k$-fold repeated standard Collatz mask equals the $k$-th iterate
of the original cyclic composition. -/
theorem cyclicComp_repeat_eq {n k : ℕ} (isS : ZMod n → Bool) (x : ℚ) :
    cyclicComp 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) 0 x =
      (cyclicComp 2 (twoTypeMul 3 isS) (collatzK isS) 0)^[k] x := by
  rw [cyclicComp_def]
  have hstep :
      ∀ m : ℕ, ∀ y : ℚ,
        compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) 0 (m * n) y =
          (cyclicComp 2 (twoTypeMul 3 isS) (collatzK isS) 0)^[m] y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [Nat.succ_mul, Nat.add_comm, compFrom_add, zero_add]
      have hblock :
          compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) 0 n
            (compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS))
              (n : ℤ) (m * n) y) =
          cyclicComp 2 (twoTypeMul 3 isS) (collatzK isS) 0
            (compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS))
              (n : ℤ) (m * n) y) := by
        rw [cyclicComp_def]
        exact compFrom_repeat_eq isS 0 n _
      have hshift :
          compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS))
            (n : ℤ) (m * n) y =
          compFrom 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS))
            0 (m * n) y := by
        have h0 := compFrom_repeat_eq (k := k) isS 0 (m * n) y
        rw [Nat.cast_zero] at h0
        rw [compFrom_repeat_eq isS n (m * n) y, h0]
        simpa using compFrom_add_natCast 2 (twoTypeMul 3 isS) (collatzK isS) 0 (m * n) y
      rw [hblock, hshift, ih y, Function.iterate_succ_apply']
  exact hstep k x

/-- For every $k \ge 1$, the $k$-fold iterated standard Collatz composition $P^k$ has the exact
same rational fixed point $x_0$ as $P$. -/
theorem cycleTerm_repeat_zero {n k : ℕ} [NeZero n] [NeZero k] (isS : ZMod n → Bool) :
    cycleTerm 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) 0 =
      cycleTerm 2 (twoTypeMul 3 isS) (collatzK isS) 0 := by
  have hden : denom 2 (twoTypeMul 3 isS) ≠ 0 :=
    denom_ne_zero_of_one_lt_natAbs (by decide)
      (isCoprime_twoTypeMul isS ⟨1, -1, by norm_num⟩)
  have hden_rep : denom 2 (twoTypeMul 3 (repeatMask k isS)) ≠ 0 :=
    denom_twoTypeMul_repeat_ne_zero isS
  set x₀ := cycleTerm 2 (twoTypeMul 3 isS) (collatzK isS) 0
  have hfix : cyclicComp 2 (twoTypeMul 3 isS) (collatzK isS) 0 x₀ = x₀ :=
    (cyclicComp_eq_self_iff (by norm_num) hden 0 x₀).2 rfl
  have hfix_iter : (cyclicComp 2 (twoTypeMul 3 isS) (collatzK isS) 0)^[k] x₀ = x₀ :=
    Function.IsFixedPt.iterate hfix k
  have hfix_rep :
      cyclicComp 2 (twoTypeMul 3 (repeatMask k isS)) (collatzK (repeatMask k isS)) 0 x₀ = x₀ := by
    rw [cyclicComp_repeat_eq, hfix_iter]
  exact ((cyclicComp_eq_self_iff (by norm_num) hden_rep 0 x₀).1 hfix_rep).symm

/-- Every iterated composition $P_1^k$ ($k \ge 1$) has integer fixed point $x_0 = 0$. -/
theorem p1_pow_cycleTerm_zero (k : ℕ) [NeZero k] :
    cycleTerm 2 (twoTypeMul 3 (repeatMask k p1IsS)) (collatzK (repeatMask k p1IsS)) 0 = 0 := by
  rw [cycleTerm_repeat_zero, p1_cycleTerm_zero]

/-- Every iterated composition $P_2^k$ ($k \ge 1$) has integer fixed point $x_0 = -1$. -/
theorem p2_pow_cycleTerm_zero (k : ℕ) [NeZero k] :
    cycleTerm 2 (twoTypeMul 3 (repeatMask k p2IsS)) (collatzK (repeatMask k p2IsS)) 0 = -1 := by
  rw [cycleTerm_repeat_zero, p2_cycleTerm_zero]

/-- Every iterated composition $P_3^k$ ($k \ge 1$) has integer fixed point $x_0 = 1$. -/
theorem p3_pow_cycleTerm_zero (k : ℕ) [NeZero k] :
    cycleTerm 2 (twoTypeMul 3 (repeatMask k p3IsS)) (collatzK (repeatMask k p3IsS)) 0 = 1 := by
  rw [cycleTerm_repeat_zero, p3_cycleTerm_zero]

/-- Every iterated composition $P_4^k$ ($k \ge 1$) has integer fixed point $x_0 = -5$. -/
theorem p4_pow_cycleTerm_zero (k : ℕ) [NeZero k] :
    cycleTerm 2 (twoTypeMul 3 (repeatMask k p4IsS)) (collatzK (repeatMask k p4IsS)) 0 = -5 := by
  rw [cycleTerm_repeat_zero, p4_cycleTerm_zero]

/-- Every iterated composition $P_5^k$ ($k \ge 1$) has integer fixed point $x_0 = -17$. -/
theorem p5_pow_cycleTerm_zero (k : ℕ) [NeZero k] :
    cycleTerm 2 (twoTypeMul 3 (repeatMask k p5IsS)) (collatzK (repeatMask k p5IsS)) 0 = -17 := by
  rw [cycleTerm_repeat_zero, p5_cycleTerm_zero]

end StandardCollatz

end Papers.arxiv_2307_11990
