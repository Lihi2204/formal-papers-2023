module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajai Choudhry, Bibekananda Maji, "Finite
   sequences of integers expressible as sums of two squares", arXiv:2310.13317,
   https://arxiv.org/abs/2310.13317. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13317.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Five-Term Sequences via Negative and Generalized Pell Equations

Formalizes Sections 3.3 and 3.4 (Theorems 4 and 5, `\label{Thmn1245}` and `\label{ThmAP}`) and
all explicit numerical examples of Ajai Choudhry and Bibekananda Maji, *Finite sequences of
integers expressible as sums of two squares* (`arXiv:2310.13317`).

## Main declarations

* `Papers.arxiv_2310_13317.negPellSol`: powers `(1 + √2)^(2r - 1)` in `ℤ√2` solving the
  negative Pell equation `β^2 - 2α^2 = -1` (`\eqref{negPell}`).
* `Papers.arxiv_2310_13317.thm4_five_term_1245`: Theorem 4, proving that
  infinitely many integers `n` satisfy that `n, n + 1, n + 2, n + 4, n + 5` are all sums of
  two nonzero squares.
* `Papers.arxiv_2310_13317.genPellSol`: solutions `(3 + 3√3)(2 + √3)^r` in `ℤ√3` to the
  generalized Pell equation `β^2 - 3α^2 = -18` (`\eqref{Pellgen}`).
* `Papers.arxiv_2310_13317.thm5_five_term_ap4`: Theorem 5, proving that
  infinitely many integers `n` satisfy that all five terms `n + 4j` (`j = 0, …, 4`) of the
  arithmetic progression with common difference `4` are sums of two nonzero squares.

## Source correspondence

* Section 3.3 (`main.tex`, lines 224–300): Theorem 4, Eqs.
  `\eqref{equv}`–`\eqref{negPell}`, and the five explicit numerical solutions.
* Section 3.4 (`main.tex`, lines 301–383): Theorem 5, Eqs.
  `\eqref{tryxyAP}`–`\eqref{largen}`, and the three explicit arithmetic-progression examples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13317

private theorem zsqrtd_norm_pow (d : ℤ) (z : ℤ√d) (n : ℕ) :
    Zsqrtd.norm (z ^ n) = (Zsqrtd.norm z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-! ### Section 3.3: Sequences `n, n + 1, n + 2, n + 4, n + 5` -/

/-- The `r`-th positive solution `(β_r, α_r)` (`r ≥ 1`, 1-indexed) to the negative Pell
equation `β^2 - 2α^2 = -1` (`\eqref{negPell}`), defined in `ℤ√2` by
`⟨1, 1⟩ * ⟨3, 2⟩ ^ (r - 1)`, representing `(1 + √2)^(2r - 1)`. -/
def negPellSol (r : ℕ) : ℤ√2 :=
  ⟨1, 1⟩ * ⟨3, 2⟩ ^ (r - 1)

theorem negPellSol_one : negPellSol 1 = ⟨1, 1⟩ := by
  simp [negPellSol]

theorem negPellSol_two : negPellSol 2 = ⟨7, 5⟩ := by
  decide

theorem negPellSol_three : negPellSol 3 = ⟨41, 29⟩ := by
  decide

theorem negPellSol_four : negPellSol 4 = ⟨239, 169⟩ := by
  decide

theorem negPellSol_six : negPellSol 6 = ⟨8119, 5741⟩ := by
  decide

theorem negPellSol_seven : negPellSol 7 = ⟨47321, 33461⟩ := by
  decide

theorem negPellSol_nine : negPellSol 9 = ⟨1607521, 1136689⟩ := by
  decide

/-- Every `negPellSol r` (`r ≥ 1`) satisfies the negative Pell equation `β^2 - 2α^2 = -1`. -/
theorem negPellSol_norm (r : ℕ) :
    (negPellSol r).re ^ 2 - 2 * (negPellSol r).im ^ 2 = -1 := by
  have hnorm : Zsqrtd.norm (negPellSol r) = -1 := by
    simp only [negPellSol, Zsqrtd.norm_mul, zsqrtd_norm_pow]
    have h1 : Zsqrtd.norm (⟨1, 1⟩ : ℤ√2) = -1 := by decide
    have h2 : Zsqrtd.norm (⟨3, 2⟩ : ℤ√2) = 1 := by decide
    rw [h1, h2]
    ring
  simpa only [Zsqrtd.norm_def, sq, mul_assoc] using hnorm

/-- Three-step recurrence `(β_{m+3} + α_{m+3}√2) = (99 + 70√2)(β_m + α_m√2)` (line 260). -/
theorem negPellSol_add_three {m : ℕ} (hm : 1 ≤ m) :
    negPellSol (m + 3) = ⟨99, 70⟩ * negPellSol m := by
  have hexp : m + 3 - 1 = (m - 1) + 3 := by omega
  have hcube : (⟨3, 2⟩ : ℤ√2) ^ 3 = ⟨99, 70⟩ := by decide
  simp only [negPellSol, hexp, pow_add, hcube]
  ring

theorem negPellSol_im_add_three {m : ℕ} (hm : 1 ≤ m) :
    (negPellSol (m + 3)).im = 99 * (negPellSol m).im + 70 * (negPellSol m).re := by
  rw [negPellSol_add_three hm]
  simp only [Zsqrtd.im_mul]

/-- Modulo `5` invariance of `α^2 (mod 5)` under `m ↦ m + 3` (line 262). -/
theorem negPellSol_im_sq_mod_five_add_three {m : ℕ} (hm : 1 ≤ m) :
    (negPellSol (m + 3)).im ^ 2 % 5 = (negPellSol m).im ^ 2 % 5 := by
  rw [negPellSol_im_add_three hm]
  set a := (negPellSol m).im
  set b := (negPellSol m).re
  have heq : (99 * a + 70 * b) ^ 2 - a ^ 2 =
      5 * (1960 * a ^ 2 + 2772 * a * b + 980 * b ^ 2) := by ring
  omega

/-- For every `k : ℕ`, `negPellSol (3 * k + 3)` satisfies `α^2 % 5 = 1`. -/
theorem negPellSol_three_mul_add_three_mod_five (k : ℕ) :
    (negPellSol (3 * k + 3)).im ^ 2 % 5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have heq : 3 * (k + 1) + 3 = (3 * k + 3) + 3 := by omega
    rw [heq, negPellSol_im_sq_mod_five_add_three (by omega), ih]

/-- Positivity and strict monotonicity of `(negPellSol r).re` and `(negPellSol r).im`. -/
theorem negPellSol_pos_and_strictMono :
    (∀ r : ℕ, 1 ≤ r → 0 < (negPellSol r).re ∧ 0 < (negPellSol r).im) ∧
    (∀ r : ℕ, 1 ≤ r → (negPellSol r).im < (negPellSol (r + 1)).im) := by
  have hpos : ∀ r : ℕ, 1 ≤ r → 0 < (negPellSol r).re ∧ 0 < (negPellSol r).im := by
    intro r hr
    obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
    induction d with
    | zero => decide
    | succ d ih =>
      obtain ⟨hre, him⟩ := ih (by omega)
      have hexp : d + 1 + 1 - 1 = (d + 1 - 1) + 1 := by omega
      have hstep : negPellSol (d + 1 + 1) = negPellSol (d + 1) * ⟨3, 2⟩ := by
        simp only [negPellSol, hexp, pow_succ]
        ring
      rw [hstep]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor <;> nlinarith
  refine ⟨hpos, fun r hr => ?_⟩
  obtain ⟨hre, him⟩ := hpos r hr
  have hexp : r + 1 - 1 = (r - 1) + 1 := by omega
  have hstep : negPellSol (r + 1) = negPellSol r * ⟨3, 2⟩ := by
    simp only [negPellSol, hexp, pow_succ]
    ring
  rw [hstep]
  simp only [Zsqrtd.im_mul]
  nlinarith

/-- Any solution `(α, β)` to `β^2 - 2α^2 = -1` with `α ≥ 29` and `α^2 % 5 = 1` yields
`n = ((α^2 - 1)/2)^2` such that `n, n + 1, n + 2, n + 4, n + 5` are all sums of two nonzero
squares. -/
theorem five_term_1245_of_negPell {α β : ℤ}
    (hpell : β ^ 2 - 2 * α ^ 2 = -1) (hα_ge : 29 ≤ α) (hmod5 : α ^ 2 % 5 = 1) :
    let x := (α ^ 2 - 1) / 2
    let n := x ^ 2
    IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + 1) ∧ IsSumTwoNonzeroSq (n + 2) ∧
      IsSumTwoNonzeroSq (n + 4) ∧ IsSumTwoNonzeroSq (n + 5) := by
  dsimp only
  have hα_odd : α % 2 = 1 := by
    have h2 : α % 2 = 0 ∨ α % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · obtain ⟨q, rfl⟩ : ∃ q, α = 2 * q := ⟨α / 2, by omega⟩
      have hβ2 : β % 2 = 0 ∨ β % 2 = 1 := by omega
      rcases hβ2 with b0 | b1
      · obtain ⟨p, rfl⟩ : ∃ p, β = 2 * p := ⟨β / 2, by omega⟩
        ring_nf at hpell; omega
      · obtain ⟨p, rfl⟩ : ∃ p, β = 2 * p + 1 := ⟨β / 2, by omega⟩
        ring_nf at hpell; omega
    · exact h1
  have h2_dvd : 2 ∣ α ^ 2 - 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, α = 2 * q + 1 := ⟨α / 2, by omega⟩
    refine ⟨2 * q ^ 2 + 2 * q, ?_⟩
    ring
  set x : ℤ := (α ^ 2 - 1) / 2
  have hx_eq : 2 * x = α ^ 2 - 1 := Int.mul_ediv_cancel' h2_dvd
  have hx_ge : 420 ≤ x := by nlinarith
  have h5_dvd_x : 5 ∣ x := by omega
  obtain ⟨z, hz⟩ := h5_dvd_x
  have hz_pos : 0 < z := by omega
  have hβ_ne : β ≠ 0 := by
    intro hβ0; rw [hβ0] at hpell; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isSumTwoNonzeroSq_of_pos (x := 3 * z) (y := 4 * z)
      (by positivity) (by positivity) ?_
    rw [hz]; ring
  · exact isSumTwoNonzeroSq_of_pos (x := 1) (y := x) one_pos (by omega) (by ring)
  · refine isSumTwoNonzeroSq_of_pos (x := α) (y := x - 1) (by omega) (by omega) ?_
    calc
      x ^ 2 + 2 = x ^ 2 + (α ^ 2 - 2 * x + 1) := by linarith
      _ = α ^ 2 + (x - 1) ^ 2 := by ring
  · exact isSumTwoNonzeroSq_of_pos (x := 2) (y := x) (by decide) (by omega) (by ring)
  · refine isSumTwoNonzeroSq_of_ne_zero (x := β) (y := x - 2) hβ_ne (by omega) ?_
    have hβ2 : β ^ 2 = 2 * α ^ 2 - 1 := by linarith
    calc
      x ^ 2 + 5 = x ^ 2 + (2 * α ^ 2 - 1) - 4 * x + 4 := by linarith
      _ = β ^ 2 + (x - 2) ^ 2 := by rw [hβ2]; ring

/-- **Theorem 4** (`\label{Thmn1245}`, Section 3.3): There exist infinitely many integers `n`
such that the five integers `n`, `n + 1`, `n + 2`, `n + 4`, and `n + 5` are all expressible as
sums of squares of two nonzero integers. -/
theorem thm4_five_term_1245 :
    {n : ℤ | IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + 1) ∧ IsSumTwoNonzeroSq (n + 2) ∧
      IsSumTwoNonzeroSq (n + 4) ∧ IsSumTwoNonzeroSq (n + 5)}.Infinite := by
  have hmono : ∀ a b : ℕ, 1 ≤ a → a < b → (negPellSol a).im < (negPellSol b).im := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact negPellSol_pos_and_strictMono.2 a ha
      · exact lt_trans (ih hlt) (negPellSol_pos_and_strictMono.2 b (by omega))
  have him_ge : ∀ k : ℕ, 29 + (k : ℤ) ≤ (negPellSol (3 * k + 3)).im := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hlt : (negPellSol (3 * k + 3)).im < (negPellSol (3 * (k + 1) + 3)).im :=
        hmono _ _ (by omega) (by omega)
      omega
  apply set_infinite_of_unbounded_above
  intro B
  let k : ℕ := B.natAbs
  let r : ℕ := 3 * k + 3
  have hα_ge : 29 ≤ (negPellSol r).im := by linarith [him_ge k]
  have h5 := five_term_1245_of_negPell (negPellSol_norm r) hα_ge
    (negPellSol_three_mul_add_three_mod_five k)
  set x : ℤ := ((negPellSol r).im ^ 2 - 1) / 2
  refine ⟨x ^ 2, h5, ?_⟩
  have hx_ge : 420 + (k : ℤ) ≤ x := by
    have h2 : 2 * x = (negPellSol r).im ^ 2 - 1 := by
      have : 2 ∣ (negPellSol r).im ^ 2 - 1 := by
        have hp := negPellSol_norm r
        have hmod : (negPellSol r).im % 2 = 0 ∨ (negPellSol r).im % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · obtain ⟨q, hq⟩ : ∃ q, (negPellSol r).im = 2 * q := ⟨(negPellSol r).im / 2, by omega⟩
          have hβ2 : (negPellSol r).re % 2 = 0 ∨ (negPellSol r).re % 2 = 1 := by omega
          rcases hβ2 with b0 | b1
          · obtain ⟨p, hp'⟩ : ∃ p, (negPellSol r).re = 2 * p :=
              ⟨(negPellSol r).re / 2, by omega⟩
            rw [hp', hq] at hp; ring_nf at hp; omega
          · obtain ⟨p, hp'⟩ : ∃ p, (negPellSol r).re = 2 * p + 1 :=
              ⟨(negPellSol r).re / 2, by omega⟩
            rw [hp', hq] at hp; ring_nf at hp; omega
        · obtain ⟨q, hq⟩ : ∃ q, (negPellSol r).im = 2 * q + 1 := ⟨(negPellSol r).im / 2, by omega⟩
          refine ⟨2 * q ^ 2 + 2 * q, ?_⟩; rw [hq]; ring
      exact Int.mul_ediv_cancel' this
    have him := him_ge k
    nlinarith
  have hB : B ≤ (k : ℤ) := Int.le_natAbs
  nlinarith

/-- Explicit numerical verification of the first three nontrivial examples in Section 3.3
(lines 269–299): `n = 420^2 = 176400`, `n = 14280^2 = 203918400`, and
`n = 16479540^2 = 271575238611600`. -/
theorem section3_3_numerical_examples :
    (176400 = (252 : ℤ) ^ 2 + 336 ^ 2 ∧ 176401 = (1 : ℤ) ^ 2 + 420 ^ 2 ∧
      176402 = (29 : ℤ) ^ 2 + 419 ^ 2 ∧ 176404 = (2 : ℤ) ^ 2 + 420 ^ 2 ∧
      176405 = (41 : ℤ) ^ 2 + 418 ^ 2) ∧
    (203918400 = (8568 : ℤ) ^ 2 + 11424 ^ 2 ∧ 203918401 = (1 : ℤ) ^ 2 + 14280 ^ 2 ∧
      203918402 = (169 : ℤ) ^ 2 + 14279 ^ 2 ∧ 203918404 = (2 : ℤ) ^ 2 + 14280 ^ 2 ∧
      203918405 = (239 : ℤ) ^ 2 + 14278 ^ 2) ∧
    (271575238611600 = (9887724 : ℤ) ^ 2 + 13183632 ^ 2 ∧
      271575238611601 = (1 : ℤ) ^ 2 + 16479540 ^ 2 ∧
      271575238611602 = (5741 : ℤ) ^ 2 + 16479539 ^ 2 ∧
      271575238611604 = (2 : ℤ) ^ 2 + 16479540 ^ 2 ∧
      271575238611605 = (8119 : ℤ) ^ 2 + 16479538 ^ 2) := by
  norm_num

/-! ### Section 3.4: Arithmetic progressions `n, n + 4, n + 8, n + 12, n + 16` -/

/-- Solutions `(β_r, α_r)` (`r ≥ 1`, 1-indexed) to the generalized Pell equation
`β^2 - 3α^2 = -18` (`\eqref{Pellgen}`), defined in `ℤ√3` by `⟨3, 3⟩ * ⟨2, 1⟩ ^ r`,
representing `(3 + 3√3)(2 + √3)^r`. -/
def genPellSol (r : ℕ) : ℤ√3 :=
  ⟨3, 3⟩ * ⟨2, 1⟩ ^ r

theorem genPellSol_one : genPellSol 1 = ⟨15, 9⟩ := by
  decide

/-- Every `genPellSol r` satisfies the generalized Pell equation `β^2 - 3α^2 = -18`. -/
theorem genPellSol_norm (r : ℕ) :
    (genPellSol r).re ^ 2 - 3 * (genPellSol r).im ^ 2 = -18 := by
  have hnorm : Zsqrtd.norm (genPellSol r) = -18 := by
    simp only [genPellSol, Zsqrtd.norm_mul, zsqrtd_norm_pow]
    have h1 : Zsqrtd.norm (⟨3, 3⟩ : ℤ√3) = -18 := by decide
    have h2 : Zsqrtd.norm (⟨2, 1⟩ : ℤ√3) = 1 := by decide
    rw [h1, h2]
    ring
  simpa only [Zsqrtd.norm_def, sq, mul_assoc] using hnorm

/-- Eighteen-step recurrence `(β_{18+m} + α_{18+m}√3) = (9863382151 + 5694626340√3)(β_m + α_m√3)`
(line 342). -/
theorem genPellSol_add_eighteen (m : ℕ) :
    genPellSol (18 + m) = ⟨9863382151, 5694626340⟩ * genPellSol m := by
  have h18 : (⟨2, 1⟩ : ℤ√3) ^ 18 = ⟨9863382151, 5694626340⟩ := by decide
  simp only [genPellSol, pow_add, h18]
  ring

theorem genPellSol_im_add_eighteen (m : ℕ) :
    (genPellSol (18 + m)).im =
      9863382151 * (genPellSol m).im + 5694626340 * (genPellSol m).re := by
  rw [genPellSol_add_eighteen m]
  simp only [Zsqrtd.im_mul]

/-- Modulo `37` invariance of `α^2 (mod 37)` under `m ↦ 18 + m` (line 347). -/
theorem genPellSol_im_sq_mod_37_add_eighteen (m : ℕ) :
    (genPellSol (18 + m)).im ^ 2 % 37 = (genPellSol m).im ^ 2 % 37 := by
  rw [genPellSol_im_add_eighteen m]
  set a := (genPellSol m).im
  set b := (genPellSol m).re
  have heq : (9863382151 * a + 5694626340 * b) ^ 2 - a ^ 2 =
      37 * ((266577896 * a + 153908820 * b) *
        (9863382150 * a + 5694626340 * b)) := by
    ring
  omega

/-- For every `k : ℕ`, `genPellSol (18 * k + 1)` satisfies `α^2 % 37 = 7`. -/
theorem genPellSol_eighteen_mul_add_one_mod_37 (k : ℕ) :
    (genPellSol (18 * k + 1)).im ^ 2 % 37 = 7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have heq : 18 * (k + 1) + 1 = 18 + (18 * k + 1) := by omega
    rw [heq, genPellSol_im_sq_mod_37_add_eighteen, ih]

/-- Positivity and strict monotonicity of `(genPellSol r).re` and `(genPellSol r).im`. -/
theorem genPellSol_pos_and_strictMono :
    (∀ r : ℕ, 0 < (genPellSol r).re ∧ 0 < (genPellSol r).im) ∧
    (∀ r : ℕ, (genPellSol r).im < (genPellSol (r + 1)).im) := by
  have hpos : ∀ r : ℕ, 0 < (genPellSol r).re ∧ 0 < (genPellSol r).im := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      obtain ⟨hre, him⟩ := ih
      have hstep : genPellSol (r + 1) = genPellSol r * ⟨2, 1⟩ := by
        simp only [genPellSol, pow_succ]
        ring
      rw [hstep]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      constructor <;> nlinarith
  refine ⟨hpos, fun r => ?_⟩
  obtain ⟨hre, him⟩ := hpos r
  have hstep : genPellSol (r + 1) = genPellSol r * ⟨2, 1⟩ := by
    simp only [genPellSol, pow_succ]
    ring
  rw [hstep]
  simp only [Zsqrtd.im_mul]
  nlinarith

/-- Any solution `(α, β)` to `β^2 - 3α^2 = -18` with `α ≥ 9`, `β ≥ 15`, and `α^2 % 37 = 7`
yields `n = ((α^2 - 7)/2)^2` such that all five terms `n, n + 4, n + 8, n + 12, n + 16` are
sums of two nonzero squares. -/
theorem five_term_ap4_of_genPell {α β : ℤ}
    (hpell : β ^ 2 - 3 * α ^ 2 = -18) (hα_ge : 9 ≤ α) (hβ_ge : 15 ≤ β)
    (hmod37 : α ^ 2 % 37 = 7) :
    let x := (α ^ 2 - 7) / 2
    let n := x ^ 2
    ∀ j ∈ ({0, 1, 2, 3, 4} : Finset ℤ), IsSumTwoNonzeroSq (n + 4 * j) := by
  dsimp only
  have hα_odd : α % 2 = 1 := by
    have h2 : α % 2 = 0 ∨ α % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · obtain ⟨q, rfl⟩ : ∃ q, α = 2 * q := ⟨α / 2, by omega⟩
      have hβ_even : β % 2 = 0 := by
        have hβ2 : β % 2 = 0 ∨ β % 2 = 1 := by omega
        rcases hβ2 with b0 | b1
        · exact b0
        · obtain ⟨p, rfl⟩ : ∃ p, β = 2 * p + 1 := ⟨β / 2, by omega⟩
          have : (2 * p + 1) ^ 2 - 3 * (2 * q) ^ 2 = -18 := hpell
          ring_nf at this
          omega
      obtain ⟨p, rfl⟩ : ∃ p, β = 2 * p := ⟨β / 2, by omega⟩
      have : (2 * p) ^ 2 - 3 * (2 * q) ^ 2 = -18 := hpell
      ring_nf at this
      omega
    · exact h1
  have h2_dvd : 2 ∣ α ^ 2 - 7 := by
    obtain ⟨q, rfl⟩ : ∃ q, α = 2 * q + 1 := ⟨α / 2, by omega⟩
    refine ⟨2 * q ^ 2 + 2 * q - 3, ?_⟩
    ring
  set x : ℤ := (α ^ 2 - 7) / 2
  have hx_eq : 2 * x = α ^ 2 - 7 := Int.mul_ediv_cancel' h2_dvd
  have hx_ge : 37 ≤ x := by nlinarith
  have h37_dvd_x : 37 ∣ x := by omega
  obtain ⟨z, hz⟩ := h37_dvd_x
  have hz_pos : 0 < z := by omega
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · refine isSumTwoNonzeroSq_of_pos (x := 12 * z) (y := 35 * z)
      (by positivity) (by positivity) ?_
    rw [hz]; ring
  · exact isSumTwoNonzeroSq_of_pos (x := 2) (y := x) (by decide) (by omega) (by ring)
  · refine isSumTwoNonzeroSq_of_pos (x := α) (y := x - 1) (by omega) (by omega) ?_
    calc
      x ^ 2 + 4 * 2 = x ^ 2 + (α ^ 2 - 2 * x + 1) := by linarith
      _ = α ^ 2 + (x - 1) ^ 2 := by ring
  · refine isSumTwoNonzeroSq_of_pos (x := β) (y := x - 3) (by omega) (by omega) ?_
    have hβ2 : β ^ 2 = 3 * α ^ 2 - 18 := by linarith
    calc
      x ^ 2 + 4 * 3 = x ^ 2 + (3 * α ^ 2 - 18) - 6 * x + 9 := by linarith
      _ = β ^ 2 + (x - 3) ^ 2 := by rw [hβ2]; ring
  · exact isSumTwoNonzeroSq_of_pos (x := 4) (y := x) (by decide) (by omega) (by ring)

/-- **Theorem 5** (`\label{ThmAP}`, Section 3.4): There exist infinitely many integers `n` such
that all five terms of the arithmetic progression `n, n + 4, n + 8, n + 12, n + 16` are
expressible as sums of squares of two nonzero integers. -/
theorem thm5_five_term_ap4 :
    {n : ℤ | ∀ j ∈ ({0, 1, 2, 3, 4} : Finset ℤ), IsSumTwoNonzeroSq (n + 4 * j)}.Infinite := by
  have hmono : ∀ a b : ℕ, a < b → (genPellSol a).im < (genPellSol b).im := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact genPellSol_pos_and_strictMono.2 a
      · exact lt_trans (ih hlt) (genPellSol_pos_and_strictMono.2 b)
  have him_ge : ∀ k : ℕ, 9 + (k : ℤ) ≤ (genPellSol (18 * k + 1)).im := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hlt : (genPellSol (18 * k + 1)).im < (genPellSol (18 * (k + 1) + 1)).im :=
        hmono _ _ (by omega)
      omega
  apply set_infinite_of_unbounded_above
  intro B
  let k : ℕ := B.natAbs
  let r : ℕ := 18 * k + 1
  have hα_ge : 9 ≤ (genPellSol r).im := by linarith [him_ge k]
  have hβ_ge : 15 ≤ (genPellSol r).re := by
    have hp := genPellSol_norm r
    have hβ_pos := (genPellSol_pos_and_strictMono.1 r).1
    nlinarith
  have h5 := five_term_ap4_of_genPell (genPellSol_norm r) hα_ge hβ_ge
    (genPellSol_eighteen_mul_add_one_mod_37 k)
  set x : ℤ := ((genPellSol r).im ^ 2 - 7) / 2
  refine ⟨x ^ 2, h5, ?_⟩
  have hx_ge : 37 + (k : ℤ) ≤ x := by
    have h2 : 2 * x = (genPellSol r).im ^ 2 - 7 := by
      have : 2 ∣ (genPellSol r).im ^ 2 - 7 := by
        have hmod : (genPellSol r).im % 2 = 0 ∨ (genPellSol r).im % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · obtain ⟨q, hq⟩ : ∃ q, (genPellSol r).im = 2 * q := ⟨(genPellSol r).im / 2, by omega⟩
          have hp := genPellSol_norm r
          have hβ_even : (genPellSol r).re % 2 = 0 := by
            have hβ2 : (genPellSol r).re % 2 = 0 ∨ (genPellSol r).re % 2 = 1 := by omega
            rcases hβ2 with b0 | b1
            · exact b0
            · obtain ⟨p, hp'⟩ : ∃ p, (genPellSol r).re = 2 * p + 1 :=
                ⟨(genPellSol r).re / 2, by omega⟩
              rw [hp', hq] at hp; ring_nf at hp; omega
          obtain ⟨p, hp'⟩ : ∃ p, (genPellSol r).re = 2 * p := ⟨(genPellSol r).re / 2, by omega⟩
          rw [hp', hq] at hp; ring_nf at hp; omega
        · obtain ⟨q, hq⟩ : ∃ q, (genPellSol r).im = 2 * q + 1 := ⟨(genPellSol r).im / 2, by omega⟩
          refine ⟨2 * q ^ 2 + 2 * q - 3, ?_⟩; rw [hq]; ring
      exact Int.mul_ediv_cancel' this
    have him := him_ge k
    nlinarith
  have hB : B ≤ (k : ℤ) := Int.le_natAbs
  nlinarith

/-- Explicit numerical verification of the three arithmetic-progression examples in Section 3.4
(lines 353–382): `n = 37^2`, `n = 15171049214426911911337^2`, and
`n = 5903741433259753755776680512005460787523437^2`. -/
theorem section3_4_numerical_examples :
    ((37 : ℤ) ^ 2 = 12 ^ 2 + 35 ^ 2 ∧
      (37 : ℤ) ^ 2 + 8 = 36 ^ 2 + 9 ^ 2 ∧
      (37 : ℤ) ^ 2 + 12 = 15 ^ 2 + 34 ^ 2) ∧
    ((15171049214426911911337 : ℤ) ^ 2 =
        4920340285760079538812 ^ 2 + 14350992500133565321535 ^ 2 ∧
      (15171049214426911911337 : ℤ) ^ 2 + 8 =
        174189834459 ^ 2 + 15171049214426911911336 ^ 2 ∧
      (15171049214426911911337 : ℤ) ^ 2 + 12 =
        301705643445 ^ 2 + 15171049214426911911334 ^ 2) ∧
    ((5903741433259753755776680512005460787523437 : ℤ) ^ 2 =
        1914726951327487704576220706596365660818412 ^ 2 +
          5584620274705172471680643727572733177387035 ^ 2 ∧
      (5903741433259753755776680512005460787523437 : ℤ) ^ 2 + 8 =
        3436201808177090682609 ^ 2 +
          5903741433259753755776680512005460787523436 ^ 2 ∧
      (5903741433259753755776680512005460787523437 : ℤ) ^ 2 + 12 =
        5951676116822766300375 ^ 2 +
          5903741433259753755776680512005460787523434 ^ 2) := by
  norm_num

end Papers.arxiv_2310_13317
