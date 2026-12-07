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

public import Papers.arxiv_2307_11990.MainResults
import Mathlib.Tactic.NormNum

/-!
# Worked Rational-Cycle Examples (`arXiv:2307.11990v5`, Section 4)

Formalization of the concrete $q = 3$, $n = 4$ generalized Collatz composition
$P = B_0 \circ B_1 \circ B_2 \circ B_3$, its rational fixed-point cycle $(x_0, x_1, x_2, x_3)$,
unit terms $U_i$, and the two worked integer linear combination tables from Section 4 of
Yagub N. Aliyev, *"On integer linear combinations of terms of rational cycles for the generalized
3x+1 problem"* (`arXiv:2307.11990v5`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_11990`:

- `sec4P`, `sec4K`, `sec4KSource`:
  multiplier tuple $p = (-5, 2, 7, -1)$, repaired shift tuple $k = (-2, 1, 6, -3)$, and literal
  printed shift tuple $k_{\mathrm{source}} = (-2, 1, 6, 3)$.
- `sec4_isCoprime`, `sec4_denom`, `sec4_unitTerm`:
  pairwise coprimality $(p_j, 3) = 1$, cycle denominator
  $3^4 - (-5) \cdot 2 \cdot 7 \cdot (-1) = 11$, and unit terms $U_i = 3^i / 11$.
- `sec4Source_step_three_at_neg69_div_11`, `sec4Source_step_three_at_neg69_div_11_ne`,
  `sec4Source_cycleTerm_zero`, `sec4Source_cycleTerm_zero_ne`, `sec4Source_cycleTerm_one`,
  `sec4Source_cycleTerm_two`, `sec4Source_cycleTerm_three`, `sec4_unitTerm_two_ne`,
  `sec4_two_pow_combo_ne_two`:
  discrepancy witnesses for the two Section 4 typographical slips.
- `sec4_step_three_at_neg69_div_11`, `sec4_cycleTerm_zero`, `sec4_cycleTerm_one`,
  `sec4_cycleTerm_two`, `sec4_cycleTerm_three`, `sec4_cycleTerm_four`, `sec4_cycleTerm_five`,
  `sec4_cyclicComp_fixed`, `sec4_cycleTerm_den`:
  repaired rational fixed-point cycle $(-69/11, 37/11, 50/11, 12/11)$, fixed-point identity, and
  common reduced denominator $11$.
- `sec4_unitTerm_combo_one`, `sec4_combo_one_isInt`, `sec4_combo_one_val_zero`,
  `sec4_combo_one_val_one`, `sec4_combo_one_val_two`, `sec4_combo_one_val_three`,
  `sec4_combo_one_val_four`:
  first worked linear combination ($\alpha = 4, \beta = 2, b = 2$) with values
  $-116, 44, 106, 38$ (and $-116$ at $i = 4$).
- `sec4_unitTerm_combo_two`, `sec4_combo_two_isInt`, `sec4_combo_two_val_zero`,
  `sec4_combo_two_val_one`, `sec4_combo_two_val_two`, `sec4_combo_two_val_three`:
  second worked linear combination ($\alpha = -5, \beta = -13, b = 1$) with values
  $250, -135, -122, -87$.

## Source correspondence

Anchored to `main.tex` (Section 4, lines 223–249):

- Step parameters $q = 3, n = 4, p = (-5, 2, 7, -1)$, shift parameters, and cycle denominator $11$
  (line 224): `sec4P`, `sec4K`, `sec4KSource`, `sec4_isCoprime`, `sec4_denom`.
- Fixed points $x_0 = x_4 = -69/11$, $x_1 = x_5 = 37/11$, $x_2 = 50/11$, $x_3 = 12/11$ and unit
  terms $U_i$ (line 226): `sec4_cycleTerm_zero`, `sec4_cycleTerm_one`, `sec4_cycleTerm_two`,
  `sec4_cycleTerm_three`, `sec4_cycleTerm_four`, `sec4_cycleTerm_five`, `sec4_cyclicComp_fixed`,
  `sec4_cycleTerm_den`, `sec4_unitTerm`.
- First worked example $4 U_0 + 2 U_2 = 2$ and table of $4 x_i + 2 p_i p_{i+1} x_{i+2}$
  (lines 226–236): `sec4_unitTerm_combo_one`, `sec4_combo_one_isInt`, `sec4_combo_one_val_zero`,
  `sec4_combo_one_val_one`, `sec4_combo_one_val_two`, `sec4_combo_one_val_three`,
  `sec4_combo_one_val_four`.
- Second worked example $-5 U_0 - 13 U_1 = -4$ and table of $-5 x_i - 13 p_i x_{i+1}$
  (lines 238–249): `sec4_unitTerm_combo_two`, `sec4_combo_two_isInt`, `sec4_combo_two_val_zero`,
  `sec4_combo_two_val_one`, `sec4_combo_two_val_two`, `sec4_combo_two_val_three`.
-/

public section

namespace Papers.arxiv_2307_11990

/-! ### Section 4 step parameters -/

/-- Multiplier tuple $p = (-5, 2, 7, -1)$ on `ZMod 4` for the worked $q = 3$, $n = 4$ example. -/
@[expose] def sec4P : ZMod 4 → ℤ :=
  fun j ↦ if j = 0 then -5 else if j = 1 then 2 else if j = 2 then 7 else -1

/-- Definitional unfolding of `sec4P`. -/
theorem sec4P_def (j : ZMod 4) :
    sec4P j = if j = 0 then -5 else if j = 1 then 2 else if j = 2 then 7 else -1 :=
  rfl

@[simp, grind =]
theorem sec4P_zero : sec4P 0 = -5 := rfl

@[simp, grind =]
theorem sec4P_one : sec4P 1 = 2 := rfl

@[simp, grind =]
theorem sec4P_two : sec4P 2 = 7 := rfl

@[simp, grind =]
theorem sec4P_three : sec4P 3 = -1 := rfl

/-- Repaired shift tuple $k = (-2, 1, 6, -3)$ on `ZMod 4` generating the rational cycle
$(-69/11, 37/11, 50/11, 12/11)$ for $q = 3$ and multipliers `sec4P`. -/
@[expose] def sec4K : ZMod 4 → ℤ :=
  fun j ↦ if j = 0 then -2 else if j = 1 then 1 else if j = 2 then 6 else -3

/-- Definitional unfolding of `sec4K`. -/
theorem sec4K_def (j : ZMod 4) :
    sec4K j = if j = 0 then -2 else if j = 1 then 1 else if j = 2 then 6 else -3 :=
  rfl

@[simp, grind =]
theorem sec4K_zero : sec4K 0 = -2 := rfl

@[simp, grind =]
theorem sec4K_one : sec4K 1 = 1 := rfl

@[simp, grind =]
theorem sec4K_two : sec4K 2 = 6 := rfl

@[simp, grind =]
theorem sec4K_three : sec4K 3 = -3 := rfl

/-- Literal shift tuple $k_{\mathrm{source}} = (-2, 1, 6, 3)$ on `ZMod 4` with $k_3 = 3$. -/
@[expose] def sec4KSource : ZMod 4 → ℤ :=
  fun j ↦ if j = 0 then -2 else if j = 1 then 1 else if j = 2 then 6 else 3

/-- Definitional unfolding of `sec4KSource`. -/
theorem sec4KSource_def (j : ZMod 4) :
    sec4KSource j = if j = 0 then -2 else if j = 1 then 1 else if j = 2 then 6 else 3 :=
  rfl

@[simp, grind =]
theorem sec4KSource_zero : sec4KSource 0 = -2 := rfl

@[simp, grind =]
theorem sec4KSource_one : sec4KSource 1 = 1 := rfl

@[simp, grind =]
theorem sec4KSource_two : sec4KSource 2 = 6 := rfl

@[simp, grind =]
theorem sec4KSource_three : sec4KSource 3 = 3 := rfl

/-! ### Basic properties and private evaluation helpers -/

/-- Every multiplier in `sec4P = (-5, 2, 7, -1)` is coprime to $q = 3$. -/
theorem sec4_isCoprime : ∀ j : ZMod 4, IsCoprime (sec4P j) 3 := by
  intro j
  rw [sec4P_def]
  split_ifs
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨-1, 1, by norm_num⟩
  · exact ⟨1, -2, by norm_num⟩
  · exact ⟨-1, 0, by norm_num⟩

/-- For $q = 3$ and multipliers `sec4P = (-5, 2, 7, -1)`, the cycle denominator
$3^4 - (-5) \cdot 2 \cdot 7 \cdot (-1)$ equals $11$. -/
theorem sec4_denom : denom 3 sec4P = 11 := by
  rw [denom_def, mulProd_def]
  decide

private lemma sec4_denom_ne_zero : denom 3 sec4P ≠ 0 := by
  rw [sec4_denom]
  decide

/-- For $q = 3$ and multipliers `sec4P`, the $i$-th unit term is $U_i = 3^i / 11$. -/
theorem sec4_unitTerm (i : ℕ) : unitTerm 3 sec4P i = (3 : ℚ) ^ i / 11 := by
  rw [unitTerm_def, sec4_denom]
  norm_num

private lemma sec4_fragProd_eq (i : ℤ) (b : ℕ) (val : ℤ)
    (h : ∏ t ∈ Finset.range b, sec4P ((i + (t : ℤ) : ℤ) : ZMod 4) = val) :
    fragProd sec4P i b = val := by
  simpa only [fragProd_def] using h

private lemma sec4_cycleTerm_eq (k : ZMod 4 → ℤ) (i num : ℤ)
    (h : ∑ r ∈ Finset.range 4,
        (∏ t ∈ Finset.range r, sec4P ((i + (t : ℤ) : ℤ) : ZMod 4)) *
          k ((i + (r : ℤ) : ℤ) : ZMod 4) * 3 ^ (4 - 1 - r) = num) :
    cycleTerm 3 sec4P k i = (num : ℚ) / 11 := by
  have hnum : cycleNum 3 sec4P k i = num := by
    simpa only [cycleNum_def, fragProd_def] using h
  rw [cycleTerm_def, hnum, sec4_denom]
  norm_num

/-! ### Discrepancy witnesses for the literal source parameters -/

/-- Under the literal shift $k_3 = 3$ (`sec4KSource`), evaluating $B_3(x) = (-x + 3) / 3$ at
$x_0 = -69 / 11$ yields $34 / 11$. -/
theorem sec4Source_step_three_at_neg69_div_11 :
    step 3 sec4P sec4KSource 3 (-69 / 11) = 34 / 11 := by
  rw [step_def]
  have hp : sec4P ((3 : ℤ) : ZMod 4) = -1 := rfl
  have hk : sec4KSource ((3 : ℤ) : ZMod 4) = 3 := rfl
  rw [hp, hk]
  norm_num

/-- Under the literal shift $k_3 = 3$ (`sec4KSource`), $B_3(-69 / 11)$ is not equal to $12 / 11$. -/
theorem sec4Source_step_three_at_neg69_div_11_ne :
    step 3 sec4P sec4KSource 3 (-69 / 11) ≠ 12 / 11 := by
  rw [sec4Source_step_three_at_neg69_div_11]
  norm_num

/-- Under the literal shift tuple `sec4KSource = (-2, 1, 6, 3)`, the $0$-th cycle term is
$-489 / 11$. -/
theorem sec4Source_cycleTerm_zero : cycleTerm 3 sec4P sec4KSource 0 = -489 / 11 := by
  rw [sec4_cycleTerm_eq sec4KSource 0 (-489) (by decide)]
  norm_num

/-- Under the literal shift tuple `sec4KSource = (-2, 1, 6, 3)`, the $0$-th cycle term is not
$-69 / 11$. -/
theorem sec4Source_cycleTerm_zero_ne : cycleTerm 3 sec4P sec4KSource 0 ≠ -69 / 11 := by
  rw [sec4Source_cycleTerm_zero]
  norm_num

/-- Under the literal shift tuple `sec4KSource = (-2, 1, 6, 3)`, the $1$-st cycle term is
$289 / 11$. -/
theorem sec4Source_cycleTerm_one : cycleTerm 3 sec4P sec4KSource 1 = 289 / 11 := by
  rw [sec4_cycleTerm_eq sec4KSource 1 289 (by decide)]
  norm_num

/-- Under the literal shift tuple `sec4KSource = (-2, 1, 6, 3)`, the $2$-nd cycle term is
$428 / 11$. -/
theorem sec4Source_cycleTerm_two : cycleTerm 3 sec4P sec4KSource 2 = 428 / 11 := by
  rw [sec4_cycleTerm_eq sec4KSource 2 428 (by decide)]
  norm_num

/-- Under the literal shift tuple `sec4KSource = (-2, 1, 6, 3)`, the $3$-rd cycle term is
$174 / 11$. -/
theorem sec4Source_cycleTerm_three : cycleTerm 3 sec4P sec4KSource 3 = 174 / 11 := by
  rw [sec4_cycleTerm_eq sec4KSource 3 174 (by decide)]
  norm_num

/-- For $q = 3$ and multipliers `sec4P`, the unit term $U_2 = 9 / 11$ differs from $2^2 / 11$. -/
theorem sec4_unitTerm_two_ne : unitTerm 3 sec4P 2 ≠ (2 : ℚ) ^ 2 / 11 := by
  rw [sec4_unitTerm]
  norm_num

/-- Substituting $2^i / 11$ in place of $3^i / 11$ in $4 U_0 + 2 U_2$ gives $12 / 11 \neq 2$. -/
theorem sec4_two_pow_combo_ne_two : (4 : ℚ) * ((2 : ℚ) ^ 0 / 11) + 2 * ((2 : ℚ) ^ 2 / 11) ≠ 2 := by
  norm_num

/-! ### Repaired fixed-point cycle -/

/-- Under the repaired shift $k_3 = -3$ (`sec4K`), evaluating $B_3(x) = (-x - 3) / 3$ at
$x_0 = -69 / 11$ yields $x_3 = 12 / 11$. -/
theorem sec4_step_three_at_neg69_div_11 : step 3 sec4P sec4K 3 (-69 / 11) = 12 / 11 := by
  rw [step_def]
  have hp : sec4P ((3 : ℤ) : ZMod 4) = -1 := rfl
  have hk : sec4K ((3 : ℤ) : ZMod 4) = -3 := rfl
  rw [hp, hk]
  norm_num

/-- For $q = 3$, multipliers `sec4P`, and shifts `sec4K`, the $0$-th cycle term is
$x_0 = -69 / 11$. -/
theorem sec4_cycleTerm_zero : cycleTerm 3 sec4P sec4K 0 = -69 / 11 := by
  rw [sec4_cycleTerm_eq sec4K 0 (-69) (by decide)]
  norm_num

/-- By periodicity modulo $4$, the $4$-th cycle term equals $x_4 = x_0 = -69 / 11$. -/
theorem sec4_cycleTerm_four : cycleTerm 3 sec4P sec4K 4 = -69 / 11 := by
  simpa using (cycleTerm_add_natCast 3 sec4P sec4K 0).trans sec4_cycleTerm_zero

/-- For $q = 3$, multipliers `sec4P`, and shifts `sec4K`, the $1$-st cycle term is
$x_1 = 37 / 11$. -/
theorem sec4_cycleTerm_one : cycleTerm 3 sec4P sec4K 1 = 37 / 11 := by
  rw [sec4_cycleTerm_eq sec4K 1 37 (by decide)]
  norm_num

/-- By periodicity modulo $4$, the $5$-th cycle term equals $x_5 = x_1 = 37 / 11$. -/
theorem sec4_cycleTerm_five : cycleTerm 3 sec4P sec4K 5 = 37 / 11 := by
  simpa using (cycleTerm_add_natCast 3 sec4P sec4K 1).trans sec4_cycleTerm_one

/-- For $q = 3$, multipliers `sec4P`, and shifts `sec4K`, the $2$-nd cycle term is
$x_2 = 50 / 11$. -/
theorem sec4_cycleTerm_two : cycleTerm 3 sec4P sec4K 2 = 50 / 11 := by
  rw [sec4_cycleTerm_eq sec4K 2 50 (by decide)]
  norm_num

/-- For $q = 3$, multipliers `sec4P`, and shifts `sec4K`, the $3$-rd cycle term is
$x_3 = 12 / 11$. -/
theorem sec4_cycleTerm_three : cycleTerm 3 sec4P sec4K 3 = 12 / 11 := by
  rw [sec4_cycleTerm_eq sec4K 3 12 (by decide)]
  norm_num

/-- Each rational cycle term $x_i$ of `(3, sec4P, sec4K)` is fixed by the cyclic composition
$B_i \circ B_{i+1} \circ B_{i+2} \circ B_{i+3}$. -/
theorem sec4_cyclicComp_fixed (i : ℤ) :
    cyclicComp 3 sec4P sec4K i (cycleTerm 3 sec4P sec4K i) = cycleTerm 3 sec4P sec4K i :=
  (cyclicComp_eq_self_iff (by norm_num) sec4_denom_ne_zero i (cycleTerm 3 sec4P sec4K i)).2 rfl

/-- Every rational cycle term $x_i$ of `(3, sec4P, sec4K)` has reduced denominator $11$. -/
theorem sec4_cycleTerm_den (i : ℤ) : (cycleTerm 3 sec4P sec4K i).den = 11 := by
  rw [corollary_3_4 (by norm_num) sec4_isCoprime sec4_denom_ne_zero 0 i]
  have hdvdZ : ((cycleTerm 3 sec4P sec4K 0).den : ℤ) ∣ 11 := by
    simpa [sec4_denom] using cycleTerm_den_dvd_denom (k := sec4K) sec4_denom_ne_zero 0
  have hdvd : (cycleTerm 3 sec4P sec4K 0).den ∣ 11 := Int.ofNat_dvd.1 hdvdZ
  have h11 : Nat.Prime 11 := by decide
  refine (h11.eq_one_or_self_of_dvd _ hdvd).resolve_left ?_
  intro h1
  have hmul := Rat.mul_den_eq_num (cycleTerm 3 sec4P sec4K 0)
  rw [h1, sec4_cycleTerm_zero] at hmul
  have hZ : (11 : ℤ) * (-69 / 11 : ℚ).num = -69 := by
    have hQ : (11 : ℚ) * ((-69 / 11 : ℚ).num : ℚ) = -69 := by
      rw [← hmul]
      norm_num
    exact_mod_cast hQ
  omega

/-! ### First worked linear combination ($\alpha = 4, \beta = 2, b = 2$) -/

/-- For $q = 3$ and multipliers `sec4P`, the unit-term combination $4 U_0 + 2 U_2$ equals $2$. -/
theorem sec4_unitTerm_combo_one : 4 * unitTerm 3 sec4P 0 + 2 * unitTerm 3 sec4P 2 = 2 := by
  rw [sec4_unitTerm, sec4_unitTerm]
  norm_num

/-- For every $i \in \mathbb{Z}$, the linear combination
$4 x_i + 2 p_i p_{i+1} x_{i+2}$ of `(3, sec4P, sec4K)` is an integer. -/
theorem sec4_combo_one_isInt (i : ℤ) :
    ∃ m : ℤ,
      (m : ℚ) =
        4 * cycleTerm 3 sec4P sec4K i +
          2 * (fragProd sec4P i 2 : ℚ) * cycleTerm 3 sec4P sec4K (i + 2) := by
  have hU : ∃ m : ℤ, (m : ℚ) = ((4 : ℤ) : ℚ) * unitTerm 3 sec4P 0 +
      ((2 : ℤ) : ℚ) * unitTerm 3 sec4P 2 :=
    ⟨2, by simpa using sec4_unitTerm_combo_one.symm⟩
  simpa using corollary_3_2 (k := sec4K) sec4_denom_ne_zero hU i

/-- Evaluation $4 x_0 + 2 p_0 p_1 x_2 = -116$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_one_val_zero :
    4 * cycleTerm 3 sec4P sec4K 0 +
      2 * (fragProd sec4P 0 2 : ℚ) * cycleTerm 3 sec4P sec4K 2 = -116 := by
  rw [sec4_cycleTerm_zero, sec4_cycleTerm_two, sec4_fragProd_eq 0 2 (-10) (by decide)]
  norm_num

/-- Evaluation $4 x_1 + 2 p_1 p_2 x_3 = 44$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_one_val_one :
    4 * cycleTerm 3 sec4P sec4K 1 +
      2 * (fragProd sec4P 1 2 : ℚ) * cycleTerm 3 sec4P sec4K 3 = 44 := by
  rw [sec4_cycleTerm_one, sec4_cycleTerm_three, sec4_fragProd_eq 1 2 14 (by decide)]
  norm_num

/-- Evaluation $4 x_2 + 2 p_2 p_3 x_4 = 106$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_one_val_two :
    4 * cycleTerm 3 sec4P sec4K 2 +
      2 * (fragProd sec4P 2 2 : ℚ) * cycleTerm 3 sec4P sec4K 4 = 106 := by
  rw [sec4_cycleTerm_two, sec4_cycleTerm_four, sec4_fragProd_eq 2 2 (-7) (by decide)]
  norm_num

/-- Evaluation $4 x_3 + 2 p_3 p_4 x_5 = 38$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_one_val_three :
    4 * cycleTerm 3 sec4P sec4K 3 +
      2 * (fragProd sec4P 3 2 : ℚ) * cycleTerm 3 sec4P sec4K 5 = 38 := by
  rw [sec4_cycleTerm_three, sec4_cycleTerm_five, sec4_fragProd_eq 3 2 5 (by decide)]
  norm_num

/-- Evaluation $4 x_4 + 2 p_4 p_5 x_6 = -116$ at $i = 4$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_one_val_four :
    4 * cycleTerm 3 sec4P sec4K 4 +
      2 * (fragProd sec4P 4 2 : ℚ) * cycleTerm 3 sec4P sec4K 6 = -116 := by
  have h6 : cycleTerm 3 sec4P sec4K 6 = 50 / 11 := by
    simpa using (cycleTerm_add_natCast 3 sec4P sec4K 2).trans sec4_cycleTerm_two
  rw [sec4_cycleTerm_four, h6, sec4_fragProd_eq 4 2 (-10) (by decide)]
  norm_num

/-! ### Second worked linear combination ($\alpha = -5, \beta = -13, b = 1$) -/

/-- For $q = 3$ and multipliers `sec4P`, the unit-term combination $-5 U_0 - 13 U_1$ equals $-4$. -/
theorem sec4_unitTerm_combo_two : -5 * unitTerm 3 sec4P 0 + (-13) * unitTerm 3 sec4P 1 = -4 := by
  rw [sec4_unitTerm, sec4_unitTerm]
  norm_num

/-- For every $i \in \mathbb{Z}$, the linear combination
$-5 x_i - 13 p_i x_{i+1}$ of `(3, sec4P, sec4K)` is an integer. -/
theorem sec4_combo_two_isInt (i : ℤ) :
    ∃ m : ℤ,
      (m : ℚ) =
        -5 * cycleTerm 3 sec4P sec4K i +
          (-13) * (fragProd sec4P i 1 : ℚ) * cycleTerm 3 sec4P sec4K (i + 1) := by
  have hU : ∃ m : ℤ, (m : ℚ) = ((-5 : ℤ) : ℚ) * unitTerm 3 sec4P 0 +
      ((-13 : ℤ) : ℚ) * unitTerm 3 sec4P 1 :=
    ⟨-4, by simpa using sec4_unitTerm_combo_two.symm⟩
  simpa using corollary_3_2 (k := sec4K) sec4_denom_ne_zero hU i

/-- Evaluation $-5 x_0 - 13 p_0 x_1 = 250$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_two_val_zero :
    -5 * cycleTerm 3 sec4P sec4K 0 +
      (-13) * (fragProd sec4P 0 1 : ℚ) * cycleTerm 3 sec4P sec4K 1 = 250 := by
  rw [sec4_cycleTerm_zero, sec4_cycleTerm_one, sec4_fragProd_eq 0 1 (-5) (by decide)]
  norm_num

/-- Evaluation $-5 x_1 - 13 p_1 x_2 = -135$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_two_val_one :
    -5 * cycleTerm 3 sec4P sec4K 1 +
      (-13) * (fragProd sec4P 1 1 : ℚ) * cycleTerm 3 sec4P sec4K 2 = -135 := by
  rw [sec4_cycleTerm_one, sec4_cycleTerm_two, sec4_fragProd_eq 1 1 2 (by decide)]
  norm_num

/-- Evaluation $-5 x_2 - 13 p_2 x_3 = -122$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_two_val_two :
    -5 * cycleTerm 3 sec4P sec4K 2 +
      (-13) * (fragProd sec4P 2 1 : ℚ) * cycleTerm 3 sec4P sec4K 3 = -122 := by
  rw [sec4_cycleTerm_two, sec4_cycleTerm_three, sec4_fragProd_eq 2 1 7 (by decide)]
  norm_num

/-- Evaluation $-5 x_3 - 13 p_3 x_4 = -87$ for `(3, sec4P, sec4K)`. -/
theorem sec4_combo_two_val_three :
    -5 * cycleTerm 3 sec4P sec4K 3 +
      (-13) * (fragProd sec4P 3 1 : ℚ) * cycleTerm 3 sec4P sec4K 4 = -87 := by
  rw [sec4_cycleTerm_three, sec4_cycleTerm_four, sec4_fragProd_eq 3 1 (-1) (by decide)]
  norm_num

end Papers.arxiv_2307_11990
