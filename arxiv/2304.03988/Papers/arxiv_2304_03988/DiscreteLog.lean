module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_03988.TwoPowUnits

/-!
# Sequential Binary Pohlig–Hellman Discrete Logarithm in `ZMod (2 ^ r)`

This module formalizes the sequential binary Pohlig–Hellman discrete logarithm base `5` in
`ZMod (2 ^ r)` and its `O(r ^ 2)` operation bound from Igor S. Sergeev's Construction section
(`main.tex`, `arXiv:2304.03988`).

For `3 ≤ r`, the unique order-`2` element of `⟨5⟩ ≤ (ZMod (2 ^ r))ˣ` is
`5 ^ (2 ^ (r - 3)) = 2 ^ (r - 1) + 1`, enabling bit-by-bit extraction of `log_5 x` in
`r - 2` sequential stages using at most `2 * r ^ 2` modular multiplications and squarings.

## Main declarations

* Arithmetic primitives: `twoPowSqPow`, `twoPowBinPow`, `twoPowBinPowOpCount`, and their
  correctness and complexity lemmas `twoPowSqPow_eq`, `twoPowBinPow_eq`,
  `twoPowBinPowOpCount_le`.
* Sequential Pohlig–Hellman loop and driver: `twoPowDLog5Loop`, `twoPowDLog5LoopOpCount`,
  `twoPowDLog5Steps`, `twoPowDLog5Steps_eq_some_iff`, `twoPowDLog5Steps_eq_none_iff`,
  `twoPowDLog5Steps_pow`, `twoPowDLog5Steps_one`,
  `twoPowDLog5Steps_or_neg_eq_some_twoPowUnitLog5`.
* Complexity bounds and concrete witnesses: `twoPowDLog5OpCount`, `twoPowDLog5ExecOpCount`,
  `twoPowDLog5ExecOpCount_le`, `twoPowDLog5OpCount_le`, `twoPowDLog5Steps_three_witness`,
  `twoPowDLog5Steps_four_witness`.

## Source correspondence

* `main.tex`, `Construction` section:
  * Sequential binary discrete logarithm extraction `a_0, ..., a_{r-3}` and `O(r^2)` operation
    bound: `twoPowDLog5Steps`, `twoPowDLog5Steps_eq_some_iff`, `twoPowDLog5Steps_eq_none_iff`,
    `twoPowDLog5Steps_or_neg_eq_some_twoPowUnitLog5`, `twoPowDLog5OpCount`,
    `twoPowDLog5ExecOpCount_le`, `twoPowDLog5OpCount_le`.
-/

public section

namespace Papers.arxiv_2304_03988

section BinaryDiscreteLog

/-- Repeated squaring `k` times in `ZMod m`, computing `z ^ (2 ^ k)` in `k` modular squarings. -/
@[expose]
def twoPowSqPow {m : ℕ} (z : ZMod m) : ℕ → ZMod m
  | 0 => z
  | k + 1 => twoPowSqPow (z * z) k

/-- Base equation for `twoPowSqPow`. -/
@[simp]
theorem twoPowSqPow_zero {m : ℕ} (z : ZMod m) : twoPowSqPow z 0 = z := rfl

/-- Step equation for `twoPowSqPow`. -/
@[simp]
theorem twoPowSqPow_succ {m : ℕ} (z : ZMod m) (k : ℕ) :
    twoPowSqPow z (k + 1) = twoPowSqPow (z * z) k := rfl

/-- `twoPowSqPow z k` evaluates to `z ^ (2 ^ k)`. -/
theorem twoPowSqPow_eq {m : ℕ} (z : ZMod m) (k : ℕ) :
    twoPowSqPow z k = z ^ (2 ^ k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [twoPowSqPow_succ, ih, pow_succ', pow_mul, sq]

/-- Binary exponentiation of `z : ZMod m` over `k` low-order bits of `e`. -/
@[expose]
def twoPowBinPow {m : ℕ} (z : ZMod m) (e : ℕ) : ℕ → ZMod m
  | 0 => 1
  | k + 1 =>
    let half := twoPowBinPow z (e / 2) k
    let sq := half * half
    if e % 2 = 1 then sq * z else sq

/-- Base equation for `twoPowBinPow`. -/
@[simp]
theorem twoPowBinPow_zero {m : ℕ} (z : ZMod m) (e : ℕ) : twoPowBinPow z e 0 = 1 := rfl

/-- Step equation for `twoPowBinPow`. -/
@[simp]
theorem twoPowBinPow_succ {m : ℕ} (z : ZMod m) (e k : ℕ) :
    twoPowBinPow z e (k + 1) =
      let half := twoPowBinPow z (e / 2) k
      let sq := half * half
      if e % 2 = 1 then sq * z else sq := rfl

/-- When `e < 2 ^ k`, `twoPowBinPow z e k` equals `z ^ e`. -/
theorem twoPowBinPow_eq {m : ℕ} (z : ZMod m) (e k : ℕ) (he : e < 2 ^ k) :
    twoPowBinPow z e k = z ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp
  | succ k ih =>
    have hdiv : e / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']
      exact he
    rw [twoPowBinPow_succ, ih (e / 2) hdiv]
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
    · split_ifs
      · omega
      · rw [← pow_add, ← two_mul]
        congr 1; omega
    · split_ifs
      rw [← pow_add, ← two_mul, ← pow_succ]
      congr 1; omega

/-- Exact count of modular multiplications and squarings performed by `twoPowBinPow`
on exponent `e` with `k` bit steps. -/
@[expose]
def twoPowBinPowOpCount (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => twoPowBinPowOpCount (e / 2) k + 1 + if e % 2 = 1 then 1 else 0

/-- Base equation for `twoPowBinPowOpCount`. -/
@[simp]
theorem twoPowBinPowOpCount_zero (e : ℕ) : twoPowBinPowOpCount e 0 = 0 := rfl

/-- Step equation for `twoPowBinPowOpCount`. -/
@[simp]
theorem twoPowBinPowOpCount_succ (e k : ℕ) :
    twoPowBinPowOpCount e (k + 1) =
      twoPowBinPowOpCount (e / 2) k + 1 + if e % 2 = 1 then 1 else 0 := rfl

/-- `twoPowBinPowOpCount e k` is bounded by `2 * k`. -/
theorem twoPowBinPowOpCount_le (e k : ℕ) : twoPowBinPowOpCount e k ≤ 2 * k := by
  induction k generalizing e with
  | zero => simp [twoPowBinPowOpCount]
  | succ k ih =>
    simp only [twoPowBinPowOpCount]
    have ih' := ih (e / 2)
    split_ifs <;> omega

/-- Sequential `rem`-step binary bit-extraction loop for discrete logarithm base `5` in
`ZMod (2 ^ r)`, starting at bit index `j` with accumulated prefix `s`. -/
@[expose]
def twoPowDLog5Loop {r : ℕ} (x inv5 g2 : ZMod (2 ^ r)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, s => some s
  | rem + 1, j, s =>
    let y := twoPowSqPow (twoPowBinPow inv5 s j * x) rem
    if y = 1 then
      twoPowDLog5Loop x inv5 g2 rem (j + 1) s
    else if y = g2 then
      twoPowDLog5Loop x inv5 g2 rem (j + 1) (s + 2 ^ j)
    else
      none

/-- Base equation for `twoPowDLog5Loop` at `0` remaining steps. -/
@[simp]
theorem twoPowDLog5Loop_zero {r : ℕ} (x inv5 g2 : ZMod (2 ^ r)) (j s : ℕ) :
    twoPowDLog5Loop x inv5 g2 0 j s = some s := rfl

/-- Step equation for `twoPowDLog5Loop` at `rem + 1` remaining steps. -/
@[simp]
theorem twoPowDLog5Loop_succ {r : ℕ} (x inv5 g2 : ZMod (2 ^ r)) (rem j s : ℕ) :
    twoPowDLog5Loop x inv5 g2 (rem + 1) j s =
      let y := twoPowSqPow (twoPowBinPow inv5 s j * x) rem
      if y = 1 then
        twoPowDLog5Loop x inv5 g2 rem (j + 1) s
      else if y = g2 then
        twoPowDLog5Loop x inv5 g2 rem (j + 1) (s + 2 ^ j)
      else
        none := rfl

/-- Exact number of modular multiplications and squarings executed during `twoPowDLog5Loop`. -/
@[expose]
def twoPowDLog5LoopOpCount {r : ℕ} (x inv5 g2 : ZMod (2 ^ r)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | rem + 1, j, s =>
    let stepOps := twoPowBinPowOpCount s j + 1 + rem
    let y := twoPowSqPow (twoPowBinPow inv5 s j * x) rem
    if y = 1 then
      stepOps + twoPowDLog5LoopOpCount x inv5 g2 rem (j + 1) s
    else if y = g2 then
      stepOps + twoPowDLog5LoopOpCount x inv5 g2 rem (j + 1) (s + 2 ^ j)
    else
      stepOps

/-- Sequential binary Pohlig–Hellman discrete logarithm base `5` in `ZMod (2 ^ r)`. For `3 ≤ r`,
it extracts the `r - 2` bits `a_0, ..., a_{r-3}` sequentially via
`y_j = ((5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1) ^ s_j * x) ^ (2 ^ (r - 3 - j))` and compares
`y_j` against `1` (bit `0`) and `2 ^ (r - 1) + 1` (bit `1`), returning `none` if both fail. For
`r < 3` (where `2 ^ (r - 2) = 1`), it returns `some 0` when `x = 1` and `none` otherwise. -/
@[expose]
def twoPowDLog5Steps (r : ℕ) (x : ZMod (2 ^ r)) : Option ℕ :=
  if r < 3 then
    if x = 1 then some 0 else none
  else
    let inv5 : ZMod (2 ^ r) := twoPowBinPow 5 (2 ^ (r - 2) - 1) (r - 2)
    let g2 : ZMod (2 ^ r) := ((2 ^ (r - 1) + 1 : ℕ) : ZMod (2 ^ r))
    twoPowDLog5Loop x inv5 g2 (r - 2) 0 0

/-- Unfolding identity for `twoPowDLog5Steps`. -/
theorem twoPowDLog5Steps_def (r : ℕ) (x : ZMod (2 ^ r)) :
    twoPowDLog5Steps r x =
      if r < 3 then
        if x = 1 then some 0 else none
      else
        let inv5 : ZMod (2 ^ r) := twoPowBinPow 5 (2 ^ (r - 2) - 1) (r - 2)
        let g2 : ZMod (2 ^ r) := ((2 ^ (r - 1) + 1 : ℕ) : ZMod (2 ^ r))
        twoPowDLog5Loop x inv5 g2 (r - 2) 0 0 := rfl

private lemma five_pow_two_pow_sub_two_eq_one (r : ℕ) :
    (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2)) = 1 := by
  rcases Nat.lt_or_ge r 3 with hr | hr
  · have hsub : r - 2 = 0 := by omega
    rw [hsub, pow_zero, pow_one]
    have hcase : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcase with rfl | rfl | rfl <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
    have hsub : k + 3 - 2 = k + 1 := by omega
    have h3 : k + 3 - 3 = k := by omega
    rw [hsub, pow_succ 2 k, pow_mul, ← h3, five_pow_two_pow_sub_three hr]
    exact two_pow_pred_add_one_sq (by omega)

private lemma five_mul_inv5_eq_one (r : ℕ) :
    (5 : ZMod (2 ^ r)) * (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1) = 1 := by
  have hpos : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
  rw [← pow_succ', Nat.sub_add_cancel hpos]
  exact five_pow_two_pow_sub_two_eq_one r

private lemma inv5_pow_mul_five_pow (r s : ℕ) :
    ((5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1)) ^ s * (5 : ZMod (2 ^ r)) ^ s = 1 := by
  rw [← mul_pow, mul_comm, five_mul_inv5_eq_one r, one_pow]

private lemma g2_pow_mod_two {r : ℕ} (hr : 3 ≤ r) (q : ℕ) :
    ((2 : ZMod (2 ^ r)) ^ (r - 1) + 1) ^ q =
      if q % 2 = 0 then 1 else ((2 : ZMod (2 ^ r)) ^ (r - 1) + 1) := by
  have hsq : ((2 : ZMod (2 ^ r)) ^ (r - 1) + 1) ^ 2 = 1 := two_pow_pred_add_one_sq (by omega)
  have hdiv : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · split_ifs
    conv_lhs => rw [hdiv, h0, add_zero, pow_mul, hsq, one_pow]
  · split_ifs
    · omega
    · conv_lhs => rw [hdiv, h1, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

private lemma mod_two_pow_succ_of_mod {a j s : ℕ} (hs : s < 2 ^ j) (hmod : a % 2 ^ j = s) :
    (a / 2 ^ j) % 2 = 0 ∧ a % 2 ^ (j + 1) = s ∨
      (a / 2 ^ j) % 2 = 1 ∧ a % 2 ^ (j + 1) = s + 2 ^ j := by
  have hdiv : a = 2 ^ j * (a / 2 ^ j) + s := by
    conv_lhs => rw [← Nat.div_add_mod a (2 ^ j), hmod]
  let q := a / 2 ^ j
  have hq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · refine Or.inl ⟨h0, ?_⟩
    have ha : a = 2 ^ (j + 1) * (q / 2) + s := by
      calc a = 2 ^ j * q + s := hdiv
        _ = 2 ^ j * (2 * (q / 2) + 0) + s := by rw [← h0]; conv_lhs => rw [hq]
        _ = 2 ^ (j + 1) * (q / 2) + s := by rw [add_zero, pow_succ']; ring
    rw [ha, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr ⟨h1, ?_⟩
    have ha : a = 2 ^ (j + 1) * (q / 2) + (s + 2 ^ j) := by
      calc a = 2 ^ j * q + s := hdiv
        _ = 2 ^ j * (2 * (q / 2) + 1) + s := by rw [← h1]; conv_lhs => rw [hq]
        _ = 2 ^ (j + 1) * (q / 2) + (s + 2 ^ j) := by rw [pow_succ']; ring
    rw [ha, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]

private lemma twoPowDLog5Loop_eq_some_iff {r : ℕ} (hr : 3 ≤ r) (x : ZMod (2 ^ r)) :
    ∀ rem' j s a : ℕ, j + (rem' + 1) = r - 2 → s < 2 ^ j →
      (twoPowDLog5Loop x ((5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1))
          (2 ^ (r - 1) + 1) (rem' + 1) j s = some a ↔
        a < 2 ^ (r - 2) ∧ a % 2 ^ j = s ∧ (5 : ZMod (2 ^ r)) ^ a = x) := by
  intro rem'
  induction rem' with
  | zero =>
    intro j s a hj hs
    have hj_eq : j = r - 3 := by omega
    have hr2_eq : 2 ^ (r - 2) = 2 * 2 ^ j := by
      rw [← pow_succ', show j + 1 = r - 2 by omega]
    set inv5 : ZMod (2 ^ r) := (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1)
    set g2 : ZMod (2 ^ r) := (2 : ZMod (2 ^ r)) ^ (r - 1) + 1
    have hg2_eq : (5 : ZMod (2 ^ r)) ^ (2 ^ j) = g2 := by
      rw [hj_eq]; exact five_pow_two_pow_sub_three hr
    have hg2_ne : g2 ≠ 1 := two_pow_pred_add_one_ne_one (by omega)
    rw [twoPowDLog5Loop_succ, twoPowSqPow_zero, twoPowBinPow_eq inv5 s j hs,
      twoPowDLog5Loop_zero, twoPowDLog5Loop_zero]
    constructor
    · intro h
      dsimp only at h
      split_ifs at h with hy1 hy2
      · cases h
        refine ⟨by omega, Nat.mod_eq_of_lt hs, ?_⟩
        calc (5 : ZMod (2 ^ r)) ^ s = (5 : ZMod (2 ^ r)) ^ s * (inv5 ^ s * x) := by
              rw [hy1, mul_one]
          _ = (inv5 ^ s * (5 : ZMod (2 ^ r)) ^ s) * x := by ring
          _ = x := by rw [inv5_pow_mul_five_pow r s, one_mul]
      · cases h
        refine ⟨by omega, by rw [add_comm, Nat.add_mod_left, Nat.mod_eq_of_lt hs], ?_⟩
        calc (5 : ZMod (2 ^ r)) ^ (s + 2 ^ j)
            = (5 : ZMod (2 ^ r)) ^ s * (5 : ZMod (2 ^ r)) ^ (2 ^ j) := pow_add _ _ _
          _ = (5 : ZMod (2 ^ r)) ^ s * (inv5 ^ s * x) := by rw [hg2_eq, hy2]
          _ = (inv5 ^ s * (5 : ZMod (2 ^ r)) ^ s) * x := by ring
          _ = x := by rw [inv5_pow_mul_five_pow r s, one_mul]
    · rintro ⟨ha_lt, ha_mod, hax⟩
      have ha_div : a = 2 ^ j * (a / 2 ^ j) + s := by
        conv_lhs => rw [← Nat.div_add_mod a (2 ^ j), ha_mod]
      have hq_lt : a / 2 ^ j < 2 := by
        rw [hr2_eq, mul_comm] at ha_lt
        exact Nat.div_lt_of_lt_mul ha_lt
      dsimp only
      cases hq : a / 2 ^ j with
      | zero =>
        have has : a = s := by rw [ha_div, hq, mul_zero, zero_add]
        have hy : inv5 ^ s * x = 1 := by rw [← hax, has, inv5_pow_mul_five_pow r s]
        split_ifs
        rw [has]
      | succ q =>
        cases q with
        | zero =>
          have has : a = s + 2 ^ j := by rw [ha_div, hq]; ring
          have hy : inv5 ^ s * x = g2 := by
            calc inv5 ^ s * x = inv5 ^ s * (5 : ZMod (2 ^ r)) ^ (s + 2 ^ j) := by rw [← hax, has]
              _ = (inv5 ^ s * (5 : ZMod (2 ^ r)) ^ s) * (5 : ZMod (2 ^ r)) ^ (2 ^ j) := by
                rw [pow_add]; ring
              _ = g2 := by rw [inv5_pow_mul_five_pow r s, one_mul, hg2_eq]
          split_ifs
          · exfalso; exact hg2_ne (by rwa [← hy])
          · rw [has]
        | succ _ =>
          rw [hq] at hq_lt
          omega
  | succ rem' ih =>
    intro j s a hj hs
    set inv5 : ZMod (2 ^ r) := (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1)
    set g2 : ZMod (2 ^ r) := (2 : ZMod (2 ^ r)) ^ (r - 1) + 1
    have hg2_ne : g2 ≠ 1 := two_pow_pred_add_one_ne_one (by omega)
    have hj_succ : (j + 1) + (rem' + 1) = r - 2 := by omega
    have hs_lt1 : s < 2 ^ (j + 1) := lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
    have hs_lt2 : s + 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; omega
    have hdvd : 2 ^ j ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [twoPowDLog5Loop_succ, twoPowSqPow_eq, twoPowBinPow_eq inv5 s j hs]
    constructor
    · intro h
      dsimp only at h
      split_ifs at h with hy1 hy2
      · obtain ⟨ha_lt, ha_mod1, hax⟩ := (ih (j + 1) s a hj_succ hs_lt1).mp h
        refine ⟨ha_lt, ?_, hax⟩
        rw [← Nat.mod_mod_of_dvd a hdvd, ha_mod1, Nat.mod_eq_of_lt hs]
      · obtain ⟨ha_lt, ha_mod1, hax⟩ := (ih (j + 1) (s + 2 ^ j) a hj_succ hs_lt2).mp h
        refine ⟨ha_lt, ?_, hax⟩
        rw [← Nat.mod_mod_of_dvd a hdvd, ha_mod1, add_comm, Nat.add_mod_left,
          Nat.mod_eq_of_lt hs]
    · rintro ⟨ha_lt, ha_mod, hax⟩
      have ha_div : a = 2 ^ j * (a / 2 ^ j) + s := by
        conv_lhs => rw [← Nat.div_add_mod a (2 ^ j), ha_mod]
      have hy_val : (inv5 ^ s * x) ^ 2 ^ (rem' + 1) = g2 ^ (a / 2 ^ j) := by
        have hstep : inv5 ^ s * x = (5 : ZMod (2 ^ r)) ^ (2 ^ j * (a / 2 ^ j)) := by
          calc inv5 ^ s * x = inv5 ^ s * (5 : ZMod (2 ^ r)) ^ a := by rw [hax]
            _ = inv5 ^ s * (5 : ZMod (2 ^ r)) ^ (2 ^ j * (a / 2 ^ j) + s) :=
                congrArg (fun e ↦ inv5 ^ s * (5 : ZMod (2 ^ r)) ^ e) ha_div
            _ = (inv5 ^ s * (5 : ZMod (2 ^ r)) ^ s) * (5 : ZMod (2 ^ r)) ^ (2 ^ j * (a / 2 ^ j)) :=
                by rw [pow_add]; ring
            _ = (5 : ZMod (2 ^ r)) ^ (2 ^ j * (a / 2 ^ j)) := by
                rw [inv5_pow_mul_five_pow r s, one_mul]
        rw [hstep, ← pow_mul, show 2 ^ j * (a / 2 ^ j) * 2 ^ (rem' + 1) =
            (2 ^ (r - 3)) * (a / 2 ^ j) by
          have hexp : j + (rem' + 1) = r - 3 := by omega
          rw [mul_right_comm, ← pow_add, hexp]]
        rw [pow_mul, five_pow_two_pow_sub_three hr]
      dsimp only
      rcases mod_two_pow_succ_of_mod hs ha_mod with ⟨hq0, hmod1⟩ | ⟨hq1, hmod1⟩
      · have hy1 : (inv5 ^ s * x) ^ 2 ^ (rem' + 1) = 1 := by
          rw [hy_val, g2_pow_mod_two hr, ite_eq_left (by omega)]
        split_ifs
        exact (ih (j + 1) s a hj_succ hs_lt1).mpr ⟨ha_lt, hmod1, hax⟩
      · have hy2 : (inv5 ^ s * x) ^ 2 ^ (rem' + 1) = g2 := by
          rw [hy_val, g2_pow_mod_two hr, ite_eq_right (by omega)]
        split_ifs
        · exfalso; exact hg2_ne (by rwa [← hy2])
        · exact (ih (j + 1) (s + 2 ^ j) a hj_succ hs_lt2).mpr ⟨ha_lt, hmod1, hax⟩

/-- Soundness and completeness of `twoPowDLog5Steps`: `twoPowDLog5Steps r x = some a` if and
only if `a < 2 ^ (r - 2)` and `(5 : ZMod (2 ^ r)) ^ a = x`. -/
theorem twoPowDLog5Steps_eq_some_iff {r : ℕ} (x : ZMod (2 ^ r)) (a : ℕ) :
    twoPowDLog5Steps r x = some a ↔ a < 2 ^ (r - 2) ∧ (5 : ZMod (2 ^ r)) ^ a = x := by
  rw [twoPowDLog5Steps_def]
  rcases Nat.lt_or_ge r 3 with hr | hr
  · have hr2 : r - 2 = 0 := by omega
    simp only [hr, ↓reduceIte, hr2, pow_zero]
    by_cases hx : x = 1
    · subst hx
      simp only [↓reduceIte, Option.some.injEq]
      exact ⟨fun h ↦ ⟨by omega, by simp [← h]⟩, fun ⟨ha, _⟩ ↦ by omega⟩
    · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro ha hax
      have ha0 : a = 0 := by omega
      subst ha0
      rw [pow_zero] at hax
      exact hx hax.symm
  · have hnot : ¬ r < 3 := by omega
    simp only [hnot, ↓reduceIte]
    have hinv : twoPowBinPow (5 : ZMod (2 ^ r)) (2 ^ (r - 2) - 1) (r - 2) =
        (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2) - 1) := by
      apply twoPowBinPow_eq
      have hpos : 0 < 2 ^ (r - 2) := Nat.two_pow_pos _
      omega
    have hg2 : ((2 ^ (r - 1) + 1 : ℕ) : ZMod (2 ^ r)) = (2 : ZMod (2 ^ r)) ^ (r - 1) + 1 := by
      push_cast; rfl
    have hrem : r - 2 = (r - 3) + 1 := by omega
    rw [hinv, hg2]
    nth_rw 2 [hrem]
    have hiff := twoPowDLog5Loop_eq_some_iff hr x (r - 3) 0 0 a (by omega) (by omega)
    simpa only [pow_zero, Nat.mod_one, true_and] using hiff

/-- Failure characterization of `twoPowDLog5Steps`: `twoPowDLog5Steps r x = none` if and
only if `x` is not a power of `5` in `ZMod (2 ^ r)`. -/
theorem twoPowDLog5Steps_eq_none_iff {r : ℕ} (x : ZMod (2 ^ r)) :
    twoPowDLog5Steps r x = none ↔ ∀ a : ℕ, (5 : ZMod (2 ^ r)) ^ a ≠ x := by
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · intro h a hax
    have hmod : (5 : ZMod (2 ^ r)) ^ (a % 2 ^ (r - 2)) = x := by
      rw [← hax]
      conv_rhs => rw [← Nat.div_add_mod a (2 ^ (r - 2))]
      rw [pow_add, pow_mul, five_pow_two_pow_sub_two_eq_one, one_pow, one_mul]
    have hlt : a % 2 ^ (r - 2) < 2 ^ (r - 2) := Nat.mod_lt a (Nat.two_pow_pos _)
    exact h (a % 2 ^ (r - 2)) ((twoPowDLog5Steps_eq_some_iff x (a % 2 ^ (r - 2))).mpr ⟨hlt, hmod⟩)
  · intro h a hsome
    obtain ⟨-, hax⟩ := (twoPowDLog5Steps_eq_some_iff x a).mp hsome
    exact h a hax

/-- On `5 ^ a` with `a < 2 ^ (r - 2)`, `twoPowDLog5Steps` returns `some a`. -/
theorem twoPowDLog5Steps_pow {r a : ℕ} (ha : a < 2 ^ (r - 2)) :
    twoPowDLog5Steps r ((5 : ZMod (2 ^ r)) ^ a) = some a :=
  (twoPowDLog5Steps_eq_some_iff ((5 : ZMod (2 ^ r)) ^ a) a).mpr ⟨ha, rfl⟩

/-- On `1 : ZMod (2 ^ r)`, `twoPowDLog5Steps` returns `some 0`. -/
@[simp]
theorem twoPowDLog5Steps_one (r : ℕ) : twoPowDLog5Steps r 1 = some 0 := by
  simpa using twoPowDLog5Steps_pow (r := r) (a := 0) (Nat.two_pow_pos _)

/-- Bridge between `twoPowDLog5Steps` and `twoPowUnitLog5`: for every unit
`u : (ZMod (2 ^ r))ˣ`, either `twoPowDLog5Steps r u` or `twoPowDLog5Steps r (-u)` returns
`some (twoPowUnitLog5 r u)`. -/
theorem twoPowDLog5Steps_or_neg_eq_some_twoPowUnitLog5 {r : ℕ} (u : (ZMod (2 ^ r))ˣ) :
    twoPowDLog5Steps r (u : ZMod (2 ^ r)) = some (twoPowUnitLog5 r u) ∨
      twoPowDLog5Steps r (-u : ZMod (2 ^ r)) = some (twoPowUnitLog5 r u) := by
  have hu := eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 u
  have hlt := twoPowUnitLog5_lt u
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (twoPowUnitSign r u) with hs0 | hs1
  · left
    rw [twoPowDLog5Steps_eq_some_iff]
    refine ⟨hlt, ?_⟩
    have hcoe := congrArg Units.val hu
    rw [hs0, ZMod.val_zero, pow_zero, one_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitFive] at hcoe
    exact hcoe.symm
  · right
    rw [twoPowDLog5Steps_eq_some_iff]
    refine ⟨hlt, ?_⟩
    have hcoe := congrArg Units.val hu
    rw [hs1, ZMod.val_one'' (by decide), pow_one, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitFive] at hcoe
    rw [hcoe, neg_neg]

/-- Worst-case number of modular multiplications and squarings performed by
`twoPowDLog5Steps r`. -/
@[expose]
def twoPowDLog5OpCount (r : ℕ) : ℕ :=
  if r < 3 then 0
  else 2 * (r - 2) + ∑ j ∈ Finset.range (r - 2), (2 * j + 1 + (r - 3 - j))

/-- Unfolding identity for `twoPowDLog5OpCount`. -/
theorem twoPowDLog5OpCount_def (r : ℕ) :
    twoPowDLog5OpCount r =
      if r < 3 then 0
      else 2 * (r - 2) + ∑ j ∈ Finset.range (r - 2), (2 * j + 1 + (r - 3 - j)) := rfl

/-- Exact number of modular multiplications and squarings executed by
`twoPowDLog5Steps r x`. -/
@[expose]
def twoPowDLog5ExecOpCount (r : ℕ) (x : ZMod (2 ^ r)) : ℕ :=
  if r < 3 then 0
  else
    let inv5 : ZMod (2 ^ r) := twoPowBinPow 5 (2 ^ (r - 2) - 1) (r - 2)
    let g2 : ZMod (2 ^ r) := ((2 ^ (r - 1) + 1 : ℕ) : ZMod (2 ^ r))
    twoPowBinPowOpCount (2 ^ (r - 2) - 1) (r - 2) +
      twoPowDLog5LoopOpCount x inv5 g2 (r - 2) 0 0

/-- Unfolding identity for `twoPowDLog5ExecOpCount`. -/
theorem twoPowDLog5ExecOpCount_def (r : ℕ) (x : ZMod (2 ^ r)) :
    twoPowDLog5ExecOpCount r x =
      if r < 3 then 0
      else
        let inv5 : ZMod (2 ^ r) := twoPowBinPow 5 (2 ^ (r - 2) - 1) (r - 2)
        let g2 : ZMod (2 ^ r) := ((2 ^ (r - 1) + 1 : ℕ) : ZMod (2 ^ r))
        twoPowBinPowOpCount (2 ^ (r - 2) - 1) (r - 2) +
          twoPowDLog5LoopOpCount x inv5 g2 (r - 2) 0 0 := rfl

private lemma twoPowDLog5LoopOpCount_le {r : ℕ} (x inv5 g2 : ZMod (2 ^ r)) :
    ∀ rem j s : ℕ, twoPowDLog5LoopOpCount x inv5 g2 rem j s ≤
      ∑ k ∈ Finset.range rem, (2 * (j + k) + 1 + (rem - 1 - k)) := by
  intro rem
  induction rem with
  | zero => intro j s; simp [twoPowDLog5LoopOpCount]
  | succ rem ih =>
    intro j s
    simp only [twoPowDLog5LoopOpCount]
    have hbin : twoPowBinPowOpCount s j ≤ 2 * j := twoPowBinPowOpCount_le s j
    have hsplit : ∑ k ∈ Finset.range (rem + 1), (2 * (j + k) + 1 + (rem + 1 - 1 - k)) =
        (2 * j + 1 + rem) +
          ∑ k ∈ Finset.range rem, (2 * ((j + 1) + k) + 1 + (rem - 1 - k)) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero, Nat.add_sub_cancel, add_comm (2 * j + 1 + rem)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      · congr 1; ring
      · omega
    rw [hsplit]
    split_ifs
    · have ih' := ih (j + 1) s; omega
    · have ih' := ih (j + 1) (s + 2 ^ j); omega
    · omega

/-- The actual operation count of `twoPowDLog5Steps r x` never exceeds
`twoPowDLog5OpCount r`. -/
theorem twoPowDLog5ExecOpCount_le (r : ℕ) (x : ZMod (2 ^ r)) :
    twoPowDLog5ExecOpCount r x ≤ twoPowDLog5OpCount r := by
  rw [twoPowDLog5ExecOpCount, twoPowDLog5OpCount_def]
  split_ifs with hr
  · exact le_rfl
  · have hbin := twoPowBinPowOpCount_le (2 ^ (r - 2) - 1) (r - 2)
    have hloop := twoPowDLog5LoopOpCount_le x
      (twoPowBinPow (5 : ZMod (2 ^ r)) (2 ^ (r - 2) - 1) (r - 2))
      ((2 ^ (r - 1) + 1 : ℕ) : ZMod (2 ^ r)) (r - 2) 0 0
    have hsum : ∑ k ∈ Finset.range (r - 2), (2 * (0 + k) + 1 + (r - 2 - 1 - k)) =
        ∑ j ∈ Finset.range (r - 2), (2 * j + 1 + (r - 3 - j)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zero_add, show r - 2 - 1 - k = r - 3 - k by omega]
    dsimp only
    omega

/-- Quadratic complexity bound: `twoPowDLog5OpCount r ≤ 2 * r ^ 2` (`O(r ^ 2)`). -/
theorem twoPowDLog5OpCount_le (r : ℕ) : twoPowDLog5OpCount r ≤ 2 * r ^ 2 := by
  rw [twoPowDLog5OpCount_def]
  split_ifs with hr
  · exact Nat.zero_le _
  · have hbound : ∑ j ∈ Finset.range (r - 2), (2 * j + 1 + (r - 3 - j)) ≤
        (r - 2) * (2 * r - 5) := by
      calc ∑ j ∈ Finset.range (r - 2), (2 * j + 1 + (r - 3 - j))
          ≤ ∑ _j ∈ Finset.range (r - 2), (2 * r - 5) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            omega
        _ = (r - 2) * (2 * r - 5) := by simp [Finset.sum_const, smul_eq_mul]
    have hquad : 2 * (r - 2) + (r - 2) * (2 * r - 5) ≤ 2 * r ^ 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
      have h1 : k + 3 - 2 = k + 1 := by omega
      have h2 : 2 * (k + 3) - 5 = 2 * k + 1 := by omega
      rw [h1, h2]
      nlinarith
    omega

/-! ### Concrete Witnesses (`r = 3` and `r = 4`) -/

/-- Modulo `8` (`r = 3`), `5 ^ 1 = 5`, `twoPowDLog5Steps 3` recovers `0, 1` on `⟨5⟩ = {1, 5}` and
returns `none` off `⟨5⟩`, and the operation count satisfies the quadratic bound. -/
theorem twoPowDLog5Steps_three_witness :
    (5 : ZMod (2 ^ 3)) ^ 2 ^ (3 - 3) = 2 ^ (3 - 1) + 1 ∧
    twoPowDLog5Steps 3 1 = some 0 ∧
    twoPowDLog5Steps 3 5 = some 1 ∧
    twoPowDLog5Steps 3 3 = none ∧
    twoPowDLog5Steps 3 7 = none ∧
    (∀ x : ZMod 8, (twoPowDLog5Steps 3 x).isSome ↔ x = 1 ∨ x = 5) ∧
    twoPowDLog5OpCount 3 ≤ 2 * 3 ^ 2 := by
  decide

/-- Modulo `16` (`r = 4`), `5 ^ 2 = 9`, `twoPowDLog5Steps 4` recovers `0, 1, 2, 3` on
`⟨5⟩ = {1, 5, 9, 13}` and returns `none` on all other residues, within `2 * 4 ^ 2` ops. -/
theorem twoPowDLog5Steps_four_witness :
    (5 : ZMod (2 ^ 4)) ^ 2 ^ (4 - 3) = 2 ^ (4 - 1) + 1 ∧
    twoPowDLog5Steps 4 1 = some 0 ∧
    twoPowDLog5Steps 4 5 = some 1 ∧
    twoPowDLog5Steps 4 9 = some 2 ∧
    twoPowDLog5Steps 4 13 = some 3 ∧
    twoPowDLog5Steps 4 7 = none ∧
    twoPowDLog5Steps 4 15 = none ∧
    (∀ x : ZMod 16, (twoPowDLog5Steps 4 x).isSome ↔ x = 1 ∨ x = 5 ∨ x = 9 ∨ x = 13) ∧
    twoPowDLog5OpCount 4 ≤ 2 * 4 ^ 2 := by
  decide

end BinaryDiscreteLog

end Papers.arxiv_2304_03988
