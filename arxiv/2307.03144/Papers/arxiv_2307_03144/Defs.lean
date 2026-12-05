module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Klinger-Logan, Ksenia Fedosova,
   "Shifted convolution sums motivated by string theory", arXiv:2307.03144,
   https://arxiv.org/abs/2307.03144, DOI: https://doi.org/10.1016/j.jnt.2024.01.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Ramanujan

/-!
# Core Definitions and Diophantine Parameters (`arXiv:2307.03144`, Section 1.1 & Section 2)

This module defines the arithmetic indicators, integer complex divisor sums, linear Diophantine
solution cosets, choice-free minimal-modulus representatives $b^*, a^*$, shift-scale parameters
$u_{c, d}, v_{c, d}$, and nonzero Diophantine solution carrier used throughout Ksenia Fedosova and
Kim Klinger-Logan, *"Shifted convolution sums motivated by string theory"* (`arXiv:2307.03144`):

1. **Integer complex divisor sum and indicators**: $\sigma_\nu(n) = \sum_{d \mid |n|} d^\nu$
   (`intSigma`), parity indicator $\delta_{2 \mid P}$ (`evenDelta`) together with its entire
   continuations $e^{\pi i P} + 1$ (`evenDeltaCont`) and $\cos(\pi P) + 1$ (`evenDeltaCosCont`),
   and divisibility indicator $\delta_{c \mid n}$ (`dvdDelta`).
2. **Diophantine cosets and shift-scale parameters**: solution coset $B$ (`diophantineCoset`),
   canonical representative $b^* \in (-L / 2, L / 2]$ where $L = d / \gcd(c, d)$ (`minBStar`),
   partner $a^* = (n + b^* c) / d$ (`aStar`), shift $u_{c, d} = b^* \gcd(c, d) / d$ (`shiftU`),
   and scale $v_{c, d} = c d / \gcd(c, d)$ (`scaleV`).
3. **Diophantine solution carrier**: `DiophantinePair`, `diophantineSum` ($\mathcal{T}_n(c, d)$),
   `diophantineB`, and `diophantineA`.

## Main declarations

- `Papers.«arxiv-2307.03144».intSigma`, `Papers.«arxiv-2307.03144».evenDelta`,
  `Papers.«arxiv-2307.03144».evenDeltaCont`, `Papers.«arxiv-2307.03144».evenDeltaCosCont`,
  `Papers.«arxiv-2307.03144».dvdDelta`
- `Papers.«arxiv-2307.03144».diophantineCoset`, `Papers.«arxiv-2307.03144».minBStar`,
  `Papers.«arxiv-2307.03144».aStar`, `Papers.«arxiv-2307.03144».shiftU`,
  `Papers.«arxiv-2307.03144».scaleV`
- `Papers.«arxiv-2307.03144».DiophantinePair`, `Papers.«arxiv-2307.03144».diophantineSum`,
  `Papers.«arxiv-2307.03144».diophantineB`, `Papers.«arxiv-2307.03144».diophantineA`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 1.1:
  - `\eqref{eq:definition_B}`: `diophantineCoset`, `diophantineCoset_nonempty_iff`,
    `diophantineCoset_add_mul_self`, `mem_diophantineCoset_sub_self_iff`.
  - `\eqref{def:bstar}`: `minBStar`, `minBStar_mem_diophantineCoset`, `two_mul_minBStar_bounds`,
    `abs_minBStar_le`, `eq_minBStar_of_mem_of_bounds`, `minBStar_eq_zero_of_dvd`,
    `minBStar_ne_zero_of_not_dvd`, `minBStar_add_mul_self`,
    `mem_diophantineCoset_iff_exists_add_mul`, `aStar`, `aStar_mul_sub_minBStar_mul`.
  - `\eqref{def:xn}`, `\eqref{eq:gcd_doesnt_change_much}`: `shiftU`, `shiftU_eq_zero_of_dvd`,
    `shiftU_mem_Ioc`, `shiftU_ne_int_of_not_dvd`, `shiftU_add_mul_self`, `shiftU_sub_self_add_int`,
    `shiftU_sub_self_of_ne_half`.
  - Parity indicator and Footnotes 1–2: `evenDelta`, `evenDeltaCont`, `evenDeltaCosCont`.
- `Draft3.tex` (`arXiv:2307.03144`), Section 2:
  - `\eqref{def:yn}` and `\eqref{eq:amdef}`: `scaleV`, `add_shiftU_mul_scaleV`, `dvdDelta`,
    `DiophantinePair`, `diophantineSum`, `diophantineB`, `diophantineA`,
    `diophantineA_eq_aStar_add_mul`.
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Set Finset
open scoped ArithmeticFunction.sigma

/-! ### 1. Integer Complex Divisor Sum `intSigma` -/

/-- Complex divisor-power sum $\sigma_\nu(n) = \sum_{d \mid |n|} d^\nu$ on integers (`0` at `0`). -/
noncomputable def intSigma (ν : ℂ) (n : ℤ) : ℂ :=
  ArithmeticFunction.complexSigma ν n.natAbs

/-- Definitional unfolding of `intSigma`. -/
theorem intSigma_def (ν : ℂ) (n : ℤ) :
    intSigma ν n = ArithmeticFunction.complexSigma ν n.natAbs := by rfl

@[simp, grind =]
theorem intSigma_neg (ν : ℂ) (n : ℤ) : intSigma ν (-n) = intSigma ν n := by
  simp [intSigma_def]

@[simp, grind =]
theorem intSigma_zero_right (ν : ℂ) : intSigma ν 0 = 0 := by
  simp [intSigma_def]

@[simp, grind =]
theorem intSigma_one_right (ν : ℂ) : intSigma ν 1 = 1 := by
  simp [intSigma_def]

@[simp, grind =]
theorem intSigma_natCast_right (ν : ℂ) (m : ℕ) :
    intSigma ν (m : ℤ) = ArithmeticFunction.complexSigma ν m := by
  simp [intSigma_def]

/-- At a natural-number exponent `k : ℕ`, `intSigma (k : ℂ) n` agrees with `(σ k n.natAbs : ℂ)`. -/
@[simp]
theorem intSigma_natCast_left (k : ℕ) (n : ℤ) :
    intSigma (k : ℂ) n = (σ k n.natAbs : ℂ) := by
  rw [intSigma_def, ArithmeticFunction.complexSigma_natCast]

/-- Explicit finite divisor-sum formula `intSigma ν n = ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ ν`. -/
theorem intSigma_eq_sum_divisors (ν : ℂ) (n : ℤ) :
    intSigma ν n = ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ ν := by
  rw [intSigma_def, ArithmeticFunction.complexSigma_apply]

/-- For `n ≠ 0` and `ν : ℂ`, the divisibility-restricted series over `c : ℕ+` is summable. -/
theorem summable_pnat_cpow_dvd {n : ℤ} (hn : n ≠ 0) (ν : ℂ) :
    Summable (fun c : ℕ+ ↦ if ((c : ℕ) : ℤ) ∣ n then ((c : ℕ) : ℂ) ^ ν else 0) := by
  let g : ℕ → ℂ := fun d ↦ if d ≠ 0 ∧ (d : ℤ) ∣ n then (d : ℂ) ^ ν else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := n.natAbs.divisors) fun d hd ↦ by
    dsimp only [g]; rw [ite_eq_right_iff]; rintro ⟨_, hdn⟩
    exact absurd (Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hdn, Int.natAbs_ne_zero.mpr hn⟩) hd
  exact (summable_pnat_iff_summable_nat.mpr hg).congr fun c ↦ by simp [g, c.ne_zero]

/-- For `n ≠ 0` and `ν : ℂ`, summing `c ^ ν` over `c : ℕ+` dividing `n` equals `intSigma ν n`. -/
theorem summable_pnat_cpow_dvd_eq_intSigma {n : ℤ} (hn : n ≠ 0) (ν : ℂ) :
    (∑' c : ℕ+, if ((c : ℕ) : ℤ) ∣ n then ((c : ℕ) : ℂ) ^ ν else 0) = intSigma ν n := by
  let g : ℕ → ℂ := fun d ↦ if d ≠ 0 ∧ (d : ℤ) ∣ n then (d : ℂ) ^ ν else 0
  have hcongr : (fun c : ℕ+ ↦ if ((c : ℕ) : ℤ) ∣ n then ((c : ℕ) : ℂ) ^ ν else 0) =
      fun c : ℕ+ ↦ g (c : ℕ) := funext fun c ↦ by simp [g, c.ne_zero]
  rw [hcongr, tsum_pnat_eq_tsum_of_eq_zero (by simp [g] : g 0 = 0),
    tsum_eq_sum (s := n.natAbs.divisors) fun d hd ↦ by
      dsimp only [g]; rw [ite_eq_right_iff]; rintro ⟨_, hdn⟩
      exact absurd (Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hdn, Int.natAbs_ne_zero.mpr hn⟩) hd,
    intSigma_eq_sum_divisors]
  exact Finset.sum_congr rfl fun d hd ↦ by
    simp [g, (Nat.pos_of_mem_divisors hd).ne', Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_divisors hd)]

/-! ### 2. Parity and Divisibility Indicators -/

/-- Parity indicator $\delta_{2 \mid P}$ on integers, equal to `1` if `2 ∣ P` and `0` otherwise. -/
def evenDelta (P : ℤ) : ℂ := if (2 : ℤ) ∣ P then 1 else 0

/-- Definitional unfolding of `evenDelta`. -/
theorem evenDelta_def (P : ℤ) : evenDelta P = if (2 : ℤ) ∣ P then 1 else 0 := by rfl

@[simp, grind =]
theorem evenDelta_zero : evenDelta 0 = 1 := by simp [evenDelta_def]

@[simp, grind =]
theorem evenDelta_neg (P : ℤ) : evenDelta (-P) = evenDelta P := by simp [evenDelta_def]

/-- Evaluation of `evenDelta P` as `1` when `(2 : ℤ) ∣ P`. -/
theorem evenDelta_of_dvd {P : ℤ} (hP : (2 : ℤ) ∣ P) : evenDelta P = 1 := by
  rw [evenDelta_def, ite_eq_left hP]

/-- Evaluation of `evenDelta P` as `0` when `¬ (2 : ℤ) ∣ P`. -/
theorem evenDelta_of_not_dvd {P : ℤ} (hP : ¬ (2 : ℤ) ∣ P) : evenDelta P = 0 := by
  rw [evenDelta_def, ite_eq_right hP]

/-- Algebraic identity `(1 : ℂ) + (-1 : ℂ) ^ P = 2 * evenDelta P` for every integer `P : ℤ`. -/
theorem one_add_neg_one_zpow_eq_two_mul_evenDelta (P : ℤ) :
    (1 : ℂ) + (-1 : ℂ) ^ P = 2 * evenDelta P := by
  rcases Int.even_or_odd P with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [evenDelta_of_dvd ⟨k, by ring⟩, show k + k = 2 * k by ring, zpow_mul, zpow_two]; norm_num
  · rw [evenDelta_of_not_dvd (by omega), zpow_add₀ (by norm_num), zpow_mul, zpow_two, zpow_one]
    norm_num

/-- Exponential entire continuation $e^{\pi i P} + 1$ of $2\,\delta_{2 \mid P}$ on $\mathbb{C}$. -/
noncomputable def evenDeltaCont (P : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * P) + 1

/-- Definitional unfolding of `evenDeltaCont`. -/
theorem evenDeltaCont_def (P : ℂ) :
    evenDeltaCont P = Complex.exp ((Real.pi : ℂ) * Complex.I * P) + 1 := by rfl

private lemma inv_neg_one_zpow (P : ℤ) : ((-1 : ℂ) ^ P)⁻¹ = (-1 : ℂ) ^ P := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma exp_pi_mul_I_mul_intCast (P : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [mul_comm ((Real.pi : ℂ) * Complex.I) (P : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma cos_pi_mul_intCast (P : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [Complex.cos, show (Real.pi : ℂ) * (P : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I * (P : ℂ) by ring,
    show -((Real.pi : ℂ) * (P : ℂ)) * Complex.I =
      (Real.pi : ℂ) * Complex.I * ((-P : ℤ) : ℂ) by push_cast; ring,
    exp_pi_mul_I_mul_intCast P, exp_pi_mul_I_mul_intCast (-P), zpow_neg, inv_neg_one_zpow]
  ring

/-- At any integer `P : ℤ`, `evenDeltaCont (P : ℂ)` evaluates to `2 * evenDelta P`. -/
@[simp]
theorem evenDeltaCont_intCast (P : ℤ) : evenDeltaCont (P : ℂ) = 2 * evenDelta P := by
  rw [evenDeltaCont_def, exp_pi_mul_I_mul_intCast, add_comm,
    one_add_neg_one_zpow_eq_two_mul_evenDelta]

/-- `evenDeltaCont` is complex differentiable on all of `ℂ`. -/
theorem differentiable_evenDeltaCont : Differentiable ℂ evenDeltaCont := by
  have h : evenDeltaCont = fun P ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * P) + 1 :=
    funext evenDeltaCont_def
  rw [h]
  exact ((differentiable_id.const_mul ((Real.pi : ℂ) * Complex.I)).cexp).add
    (differentiable_const 1)

/-- Even real-symmetric entire continuation $\cos(\pi P) + 1$ of $2\,\delta_{2 \mid P}$ on `ℂ`. -/
noncomputable def evenDeltaCosCont (P : ℂ) : ℂ := Complex.cos ((Real.pi : ℂ) * P) + 1

/-- Definitional unfolding of `evenDeltaCosCont`. -/
theorem evenDeltaCosCont_def (P : ℂ) :
    evenDeltaCosCont P = Complex.cos ((Real.pi : ℂ) * P) + 1 := by rfl

/-- At any integer `P : ℤ`, `evenDeltaCosCont (P : ℂ)` evaluates to `2 * evenDelta P`. -/
@[simp]
theorem evenDeltaCosCont_intCast (P : ℤ) : evenDeltaCosCont (P : ℂ) = 2 * evenDelta P := by
  rw [evenDeltaCosCont_def, cos_pi_mul_intCast, add_comm,
    one_add_neg_one_zpow_eq_two_mul_evenDelta]

@[simp, grind =]
theorem evenDeltaCosCont_neg (P : ℂ) : evenDeltaCosCont (-P) = evenDeltaCosCont P := by
  simp [evenDeltaCosCont_def]

/-- `evenDeltaCosCont` is complex differentiable on all of `ℂ`. -/
theorem differentiable_evenDeltaCosCont : Differentiable ℂ evenDeltaCosCont := by
  have h : evenDeltaCosCont = fun P ↦ Complex.cos ((Real.pi : ℂ) * P) + 1 :=
    funext evenDeltaCosCont_def
  rw [h]
  exact ((differentiable_id.const_mul (Real.pi : ℂ)).ccos).add (differentiable_const 1)

/-- Divisibility indicator $\delta_{c \mid n}$ (`1` if `(c : ℤ) ∣ n`, `0` otherwise). -/
def dvdDelta (c : ℕ) (n : ℤ) : ℂ := if (c : ℤ) ∣ n then 1 else 0

/-- Definitional unfolding of `dvdDelta`. -/
theorem dvdDelta_def (c : ℕ) (n : ℤ) : dvdDelta c n = if (c : ℤ) ∣ n then 1 else 0 := by rfl

/-- Evaluation of `dvdDelta c n` as `1` when `(c : ℤ) ∣ n`. -/
theorem dvdDelta_of_dvd {c : ℕ} {n : ℤ} (h : (c : ℤ) ∣ n) : dvdDelta c n = 1 := by
  rw [dvdDelta_def, ite_eq_left h]

/-- Evaluation of `dvdDelta c n` as `0` when `¬ (c : ℤ) ∣ n`. -/
theorem dvdDelta_of_not_dvd {c : ℕ} {n : ℤ} (h : ¬ (c : ℤ) ∣ n) : dvdDelta c n = 0 := by
  rw [dvdDelta_def, ite_eq_right h]

@[simp, grind =]
theorem dvdDelta_one_left (n : ℤ) : dvdDelta 1 n = 1 := by simp [dvdDelta_def]

@[simp, grind =]
theorem dvdDelta_zero_right (c : ℕ) : dvdDelta c 0 = 1 := by simp [dvdDelta_def]

@[simp, grind =]
theorem dvdDelta_neg_right (c : ℕ) (n : ℤ) : dvdDelta c (-n) = dvdDelta c n := by
  simp [dvdDelta_def]

/-- For `n ≠ 0` and `ν : ℂ`, `∑' c : ℕ+, c ^ ν * dvdDelta c n = intSigma ν n`. -/
theorem tsum_pnat_cpow_mul_dvdDelta_eq_intSigma {n : ℤ} (hn : n ≠ 0) (ν : ℂ) :
    (∑' c : ℕ+, ((c : ℕ) : ℂ) ^ ν * dvdDelta (c : ℕ) n) = intSigma ν n := by
  rw [← summable_pnat_cpow_dvd_eq_intSigma hn ν]
  exact tsum_congr fun c ↦ by by_cases h : ((c : ℕ) : ℤ) ∣ n <;> simp [dvdDelta_def, h]

/-! ### 3. Diophantine Cosets, Canonical `minBStar`, `aStar`, `shiftU`, and `scaleV` -/

/-- The Diophantine solution coset $B = \{b \in \mathbb{Z} : \exists a \in \mathbb{Z},\,
a d - b c = n\}$. -/
def diophantineCoset (n : ℤ) (c d : ℕ) : Set ℤ :=
  {b : ℤ | ∃ a : ℤ, a * (d : ℤ) - b * (c : ℤ) = n}

/-- Definitional unfolding of `diophantineCoset`. -/
theorem diophantineCoset_def (n : ℤ) (c d : ℕ) :
    diophantineCoset n c d = {b : ℤ | ∃ a : ℤ, a * (d : ℤ) - b * (c : ℤ) = n} := by rfl

@[simp, grind =]
theorem mem_diophantineCoset_iff {n : ℤ} {c d : ℕ} {b : ℤ} :
    b ∈ diophantineCoset n c d ↔ ∃ a : ℤ, a * (d : ℤ) - b * (c : ℤ) = n := by rfl

/-- `diophantineCoset n c d` is nonempty if and only if `(Nat.gcd c d : ℤ) ∣ n`. -/
theorem diophantineCoset_nonempty_iff (n : ℤ) (c d : ℕ) :
    (diophantineCoset n c d).Nonempty ↔ ((Nat.gcd c d : ℤ) ∣ n) := by
  constructor
  · rintro ⟨b, a, rfl⟩
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c d)) a)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c d)) b)
  · rintro ⟨k, rfl⟩
    refine ⟨-(k * Int.gcdA (c : ℤ) (d : ℤ)), k * Int.gcdB (c : ℤ) (d : ℤ), ?_⟩
    have hbez := Int.gcd_eq_gcd_ab (c : ℤ) (d : ℤ)
    rw [Int.gcd_natCast_natCast] at hbez
    linear_combination -k * hbez

/-- Shifting `c` by a multiple `j * d` leaves `diophantineCoset n c d` unchanged. -/
theorem diophantineCoset_add_mul_self (n : ℤ) (c d j : ℕ) :
    diophantineCoset n (c + j * d) d = diophantineCoset n c d := by
  ext b; simp only [mem_diophantineCoset_iff, Nat.cast_add, Nat.cast_mul]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a - b * (j : ℤ), by linear_combination ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a + b * (j : ℤ), by linear_combination ha⟩⟩

/-- For `c ≤ d`, `b ∈ diophantineCoset n (d - c) d` iff `-b ∈ diophantineCoset n c d`. -/
theorem mem_diophantineCoset_sub_self_iff {n : ℤ} {c d : ℕ} (hc : c ≤ d) {b : ℤ} :
    b ∈ diophantineCoset n (d - c) d ↔ -b ∈ diophantineCoset n c d := by
  simp only [mem_diophantineCoset_iff, Nat.cast_sub hc]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a - b, by linear_combination ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a + b, by linear_combination ha⟩⟩

private lemma gcd_pos_of_ne_zero (c : ℕ) {d : ℕ} (hd : d ≠ 0) : 0 < Nat.gcd c d :=
  Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero hd)

private lemma div_gcd_nat_pos (c : ℕ) {d : ℕ} (hd : d ≠ 0) : 0 < d / Nat.gcd c d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.gcd_dvd_right c d))
    (gcd_pos_of_ne_zero c hd)

private lemma div_gcd_pos_of_ne_zero (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    0 < ((d / Nat.gcd c d : ℕ) : ℤ) := Nat.cast_pos.mpr (div_gcd_nat_pos c hd)

private lemma div_gcd_pos_real (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (0 : ℝ) < ((d / Nat.gcd c d : ℕ) : ℝ) := Nat.cast_pos.mpr (div_gcd_nat_pos c hd)

private lemma div_gcd_mul_comm (c d : ℕ) :
    ((c / Nat.gcd c d : ℕ) : ℤ) * (d : ℤ) = ((d / Nat.gcd c d : ℕ) : ℤ) * (c : ℤ) := by
  have hcg : ((c / Nat.gcd c d : ℕ) : ℤ) * (Nat.gcd c d : ℤ) = (c : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left c d)
  have hdg : ((d / Nat.gcd c d : ℕ) : ℤ) * (Nat.gcd c d : ℤ) = (d : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right c d)
  rw [← hcg, ← hdg]; ring

private lemma coset_add_mul_div_gcd {n : ℤ} {c d : ℕ} {b : ℤ}
    (hb : b ∈ diophantineCoset n c d) (m : ℤ) :
    b + m * ((d / Nat.gcd c d : ℕ) : ℤ) ∈ diophantineCoset n c d := by
  obtain ⟨a, ha⟩ := hb
  exact ⟨a + m * ((c / Nat.gcd c d : ℕ) : ℤ),
    by linear_combination ha + m * div_gcd_mul_comm c d⟩

private lemma coprime_div_gcd (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    Nat.Coprime (d / Nat.gcd c d) (c / Nat.gcd c d) := by
  set g := Nat.gcd c d
  rw [Nat.Coprime]
  refine Nat.eq_of_mul_eq_mul_right (gcd_pos_of_ne_zero c hd) ?_
  rw [← Nat.gcd_mul_right, Nat.div_mul_cancel (Nat.gcd_dvd_right c d),
    Nat.div_mul_cancel (Nat.gcd_dvd_left c d), Nat.gcd_comm, one_mul]

private lemma dvd_sub_of_mem_diophantineCoset {n : ℤ} {c d : ℕ} (hd : d ≠ 0) {b₁ b₂ : ℤ}
    (hb₁ : b₁ ∈ diophantineCoset n c d) (hb₂ : b₂ ∈ diophantineCoset n c d) :
    ((d / Nat.gcd c d : ℕ) : ℤ) ∣ (b₁ - b₂) := by
  obtain ⟨a₁, ha₁⟩ := hb₁; obtain ⟨a₂, ha₂⟩ := hb₂
  set g := Nat.gcd c d
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos_of_ne_zero c hd).ne'
  have hcg : ((c / g : ℕ) : ℤ) * (g : ℤ) = (c : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left c d)
  have hdg : ((d / g : ℕ) : ℤ) * (g : ℤ) = (d : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right c d)
  have heq : (b₁ - b₂) * ((c / g : ℕ) : ℤ) * (g : ℤ) =
      (a₁ - a₂) * ((d / g : ℕ) : ℤ) * (g : ℤ) := by
    rw [mul_assoc, hcg, mul_assoc, hdg]; linear_combination ha₂ - ha₁
  exact (coprime_div_gcd c hd).isCoprime.dvd_of_dvd_mul_right
    ⟨a₁ - a₂, by linear_combination mul_right_cancel₀ hg_ne heq⟩

/-- Canonical choice-free minimal-norm representative $b^*$ of `diophantineCoset n c d` in
`(-L / 2, L / 2]` where `L = d / Nat.gcd c d` (`0` when `d = 0` or `¬ (gcd(c, d) ∣ n)`). -/
def minBStar (n : ℤ) (c d : ℕ) : ℤ :=
  if d ≠ 0 ∧ ((Nat.gcd c d : ℤ) ∣ n) then
    let g : ℕ := Nat.gcd c d
    let L : ℤ := ((d / g : ℕ) : ℤ)
    let b₀ : ℤ := -((n / (g : ℤ)) * Int.gcdA (c : ℤ) (d : ℤ))
    let r : ℤ := b₀ % L
    if 2 * r ≤ L then r else r - L
  else 0

/-- Definitional unfolding of `minBStar`. -/
theorem minBStar_def (n : ℤ) (c d : ℕ) :
    minBStar n c d =
      if d ≠ 0 ∧ ((Nat.gcd c d : ℤ) ∣ n) then
        let g : ℕ := Nat.gcd c d
        let L : ℤ := ((d / g : ℕ) : ℤ)
        let b₀ : ℤ := -((n / (g : ℤ)) * Int.gcdA (c : ℤ) (d : ℤ))
        let r : ℤ := b₀ % L
        if 2 * r ≤ L then r else r - L
      else 0 := by rfl

/-- Whenever `d ≠ 0` and `(Nat.gcd c d : ℤ) ∣ n`, `minBStar n c d ∈ diophantineCoset n c d`. -/
theorem minBStar_mem_diophantineCoset {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) :
    minBStar n c d ∈ diophantineCoset n c d := by
  rw [minBStar_def, ite_eq_left ⟨hd, hgcd⟩]; dsimp only
  set g : ℕ := Nat.gcd c d
  set L : ℤ := ((d / g : ℕ) : ℤ)
  set b₀ : ℤ := -((n / (g : ℤ)) * Int.gcdA (c : ℤ) (d : ℤ))
  have hb₀ : b₀ ∈ diophantineCoset n c d := by
    refine ⟨(n / (g : ℤ)) * Int.gcdB (c : ℤ) (d : ℤ), ?_⟩
    have hbez := Int.gcd_eq_gcd_ab (c : ℤ) (d : ℤ)
    rw [Int.gcd_natCast_natCast] at hbez; dsimp only [b₀]
    linear_combination -(n / (g : ℤ)) * hbez + Int.ediv_mul_cancel hgcd
  have hdiv := Int.emod_add_mul_ediv b₀ L
  have hr_eq : b₀ % L = b₀ + (-(b₀ / L)) * L := by linear_combination hdiv
  have hrL_eq : b₀ % L - L = b₀ + (-(b₀ / L) - 1) * L := by linear_combination hdiv
  split_ifs
  · rw [hr_eq]; exact coset_add_mul_div_gcd hb₀ _
  · rw [hrL_eq]; exact coset_add_mul_div_gcd hb₀ _

/-- Half-open interval bounds `-L < 2 * minBStar n c d ∧ 2 * minBStar n c d ≤ L` where
`L = d / Nat.gcd c d` (`d ≠ 0`, `(Nat.gcd c d : ℤ) ∣ n`). -/
theorem two_mul_minBStar_bounds {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) :
    -((d / Nat.gcd c d : ℕ) : ℤ) < 2 * minBStar n c d ∧
      2 * minBStar n c d ≤ ((d / Nat.gcd c d : ℕ) : ℤ) := by
  rw [minBStar_def, ite_eq_left ⟨hd, hgcd⟩]; dsimp only
  set L : ℤ := ((d / Nat.gcd c d : ℕ) : ℤ)
  have hL : 0 < L := div_gcd_pos_of_ne_zero c hd
  set b₀ : ℤ := -((n / (Nat.gcd c d : ℤ)) * Int.gcdA (c : ℤ) (d : ℤ))
  have hr0 : 0 ≤ b₀ % L := Int.emod_nonneg b₀ hL.ne'
  have hrL : b₀ % L < L := Int.emod_lt_of_pos b₀ hL
  split_ifs with hle <;> omega

/-- Uniqueness of `minBStar n c d` as the sole element of `diophantineCoset n c d` satisfying
`-L < 2 * b ∧ 2 * b ≤ L` (`L = d / Nat.gcd c d`, `d ≠ 0`). -/
theorem eq_minBStar_of_mem_of_bounds {n : ℤ} {c d : ℕ} (hd : d ≠ 0) {b : ℤ}
    (hb : b ∈ diophantineCoset n c d)
    (hgt : -((d / Nat.gcd c d : ℕ) : ℤ) < 2 * b)
    (hle : 2 * b ≤ ((d / Nat.gcd c d : ℕ) : ℤ)) :
    b = minBStar n c d := by
  have hgcd : (Nat.gcd c d : ℤ) ∣ n := (diophantineCoset_nonempty_iff n c d).mp ⟨b, hb⟩
  obtain ⟨hgt', hle'⟩ := two_mul_minBStar_bounds hd hgcd
  have hL : 0 < ((d / Nat.gcd c d : ℕ) : ℤ) := div_gcd_pos_of_ne_zero c hd
  obtain ⟨m, hm⟩ :=
    dvd_sub_of_mem_diophantineCoset hd hb (minBStar_mem_diophantineCoset hd hgcd)
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hm; omega

/-- Parameterization of `diophantineCoset n c d` around `minBStar n c d` for `d ≠ 0` and
`(Nat.gcd c d : ℤ) ∣ n`. -/
theorem mem_diophantineCoset_iff_exists_add_mul {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) {b : ℤ} :
    b ∈ diophantineCoset n c d ↔
      ∃ m : ℤ, b = minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ) := by
  refine ⟨fun hb ↦ ?_, fun ⟨m, hm⟩ ↦
    hm ▸ coset_add_mul_div_gcd (minBStar_mem_diophantineCoset hd hgcd) m⟩
  obtain ⟨m, hm⟩ := dvd_sub_of_mem_diophantineCoset hd hb (minBStar_mem_diophantineCoset hd hgcd)
  exact ⟨m, by linear_combination hm⟩

/-- Minimal absolute-value property `|minBStar n c d| ≤ |b|` for `d ≠ 0` and
`b ∈ diophantineCoset n c d`. -/
theorem abs_minBStar_le {n : ℤ} {c d : ℕ} (hd : d ≠ 0) {b : ℤ}
    (hb : b ∈ diophantineCoset n c d) :
    |minBStar n c d| ≤ |b| := by
  have hgcd : (Nat.gcd c d : ℤ) ∣ n := (diophantineCoset_nonempty_iff n c d).mp ⟨b, hb⟩
  obtain ⟨m, rfl⟩ := (mem_diophantineCoset_iff_exists_add_mul hd hgcd).mp hb
  obtain ⟨hgt, hle⟩ := two_mul_minBStar_bounds hd hgcd
  set L : ℤ := ((d / Nat.gcd c d : ℕ) : ℤ)
  have hL : 0 < L := div_gcd_pos_of_ne_zero c hd
  have habs_bStar : 2 * |minBStar n c d| ≤ L := by
    rcases le_or_gt 0 (minBStar n c d) with hb0 | hb0
    · rw [abs_of_nonneg hb0]; omega
    · rw [abs_of_neg hb0]; omega
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_abs : 1 ≤ |m| := Int.one_le_abs hm
    have hL_le : L ≤ |m * L| := by rw [abs_mul, abs_of_pos hL]; nlinarith
    have htri : |m * L| - |minBStar n c d| ≤ |minBStar n c d + m * L| := by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (m * L) (-minBStar n c d)
    omega

/-- Whenever `(d : ℤ) ∣ n`, `minBStar n c d` is `0`. -/
@[simp]
theorem minBStar_eq_zero_of_dvd {n : ℤ} {c d : ℕ} (hdn : (d : ℤ) ∣ n) :
    minBStar n c d = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [minBStar_def]
  · symm; obtain ⟨a, rfl⟩ := hdn
    have hL : 0 < ((d / Nat.gcd c d : ℕ) : ℤ) := div_gcd_pos_of_ne_zero c hd
    exact eq_minBStar_of_mem_of_bounds hd ⟨a, by ring⟩ (by omega) (by omega)

/-- When `d ≠ 0`, `(Nat.gcd c d : ℤ) ∣ n`, and `¬ (d : ℤ) ∣ n`, `minBStar n c d ≠ 0`. -/
theorem minBStar_ne_zero_of_not_dvd {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (hndvd : ¬ (d : ℤ) ∣ n) :
    minBStar n c d ≠ 0 := by
  intro h0
  have hmem := minBStar_mem_diophantineCoset hd hgcd
  rw [h0, mem_diophantineCoset_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact hndvd ⟨a, by linear_combination -ha⟩

/-- Shifting `c` by `j * d` preserves `minBStar`: `minBStar n (c + j * d) d = minBStar n c d`. -/
theorem minBStar_add_mul_self (n : ℤ) (c d j : ℕ) :
    minBStar n (c + j * d) d = minBStar n c d := by
  have hgcd_eq : Nat.gcd (c + j * d) d = Nat.gcd c d := Nat.gcd_add_mul_right_left _ _ _
  by_cases h : d ≠ 0 ∧ ((Nat.gcd c d : ℤ) ∣ n)
  · obtain ⟨hd, hgcd⟩ := h; symm
    have hmem : minBStar n c d ∈ diophantineCoset n (c + j * d) d := by
      rw [diophantineCoset_add_mul_self]; exact minBStar_mem_diophantineCoset hd hgcd
    obtain ⟨hgt, hle⟩ := two_mul_minBStar_bounds hd hgcd
    exact eq_minBStar_of_mem_of_bounds hd hmem (by rwa [hgcd_eq]) (by rwa [hgcd_eq])
  · rw [minBStar_def, minBStar_def, hgcd_eq, ite_eq_right h, ite_eq_right h]

/-- Canonical partner coordinate $a^* = (n + b^* c) / d$ associated to `minBStar n c d`. -/
def aStar (n : ℤ) (c d : ℕ) : ℤ := (n + minBStar n c d * (c : ℤ)) / (d : ℤ)

/-- Definitional unfolding of `aStar`. -/
theorem aStar_def (n : ℤ) (c d : ℕ) :
    aStar n c d = (n + minBStar n c d * (c : ℤ)) / (d : ℤ) := by rfl

/-- Diophantine equation `aStar n c d * d - minBStar n c d * c = n` for `d ≠ 0` and
`(Nat.gcd c d : ℤ) ∣ n`. -/
theorem aStar_mul_sub_minBStar_mul {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) :
    aStar n c d * (d : ℤ) - minBStar n c d * (c : ℤ) = n := by
  obtain ⟨a, ha⟩ := minBStar_mem_diophantineCoset hd hgcd
  rw [aStar_def, Int.ediv_mul_cancel ⟨a, by linear_combination -ha⟩]; ring

/-- Fractional shift parameter $u_{c, d} = \frac{b^* \gcd(c, d)}{d} \in \mathbb{R}$. -/
noncomputable def shiftU (n : ℤ) (c d : ℕ) : ℝ :=
  ((minBStar n c d : ℝ) * (Nat.gcd c d : ℝ)) / (d : ℝ)

/-- Definitional unfolding of `shiftU`. -/
theorem shiftU_def (n : ℤ) (c d : ℕ) :
    shiftU n c d = ((minBStar n c d : ℝ) * (Nat.gcd c d : ℝ)) / (d : ℝ) := by rfl

/-- Ratio form `shiftU n c d = minBStar n c d / (d / gcd(c, d))` when `d ≠ 0`. -/
theorem shiftU_eq_div_div_gcd (n : ℤ) (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    shiftU n c d = (minBStar n c d : ℝ) / ((d / Nat.gcd c d : ℕ) : ℝ) := by
  have hg_ne : (Nat.gcd c d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos_of_ne_zero c hd).ne'
  have hd_eq : (d : ℝ) = ((d / Nat.gcd c d : ℕ) : ℝ) * (Nat.gcd c d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right c d)).symm
  rw [shiftU_def, hd_eq, mul_div_mul_right _ _ hg_ne]

/-- Whenever `(d : ℤ) ∣ n`, `shiftU n c d = 0`. -/
@[simp]
theorem shiftU_eq_zero_of_dvd {n : ℤ} {c d : ℕ} (hdn : (d : ℤ) ∣ n) :
    shiftU n c d = 0 := by rw [shiftU_def, minBStar_eq_zero_of_dvd hdn]; simp

/-- For `d ≠ 0` and `(Nat.gcd c d : ℤ) ∣ n`, `shiftU n c d ∈ Set.Ioc (-1 / 2) (1 / 2)`. -/
theorem shiftU_mem_Ioc {n : ℤ} {c d : ℕ} (hd : d ≠ 0) (hgcd : (Nat.gcd c d : ℤ) ∣ n) :
    shiftU n c d ∈ Set.Ioc (-1 / 2) (1 / 2) := by
  rw [shiftU_eq_div_div_gcd n c hd, Set.mem_Ioc]
  have hL_pos := div_gcd_pos_real c hd
  obtain ⟨hgt, hle⟩ := two_mul_minBStar_bounds hd hgcd
  have hgtR : ((-((d / Nat.gcd c d : ℕ) : ℤ) : ℤ) : ℝ) < ((2 * minBStar n c d : ℤ) : ℝ) :=
    Int.cast_lt.mpr hgt
  have hleR : ((2 * minBStar n c d : ℤ) : ℝ) ≤ (((d / Nat.gcd c d : ℕ) : ℤ) : ℝ) :=
    Int.cast_le.mpr hle
  rw [Int.cast_neg, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] at hgtR
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hleR
  rw [lt_div_iff₀ hL_pos, div_le_iff₀ hL_pos]
  exact ⟨by linarith, by linarith⟩

/-- When `d ≠ 0`, `(Nat.gcd c d : ℤ) ∣ n`, and `¬ (d : ℤ) ∣ n`, `shiftU n c d` is not an integer. -/
theorem shiftU_ne_int_of_not_dvd {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (hndvd : ¬ (d : ℤ) ∣ n) (m : ℤ) :
    shiftU n c d ≠ (m : ℝ) := by
  intro hm
  obtain ⟨hgt, hle⟩ := shiftU_mem_Ioc hd hgcd
  rw [hm] at hgt hle
  have hm_gt : (-1 : ℤ) < 2 * m := Int.cast_lt.mp (by push_cast; linarith : ((-1 : ℤ) : ℝ) < _)
  have hm_le : 2 * m ≤ (1 : ℤ) := Int.cast_le.mp (by push_cast; linarith : _ ≤ ((1 : ℤ) : ℝ))
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, shiftU_eq_div_div_gcd n c hd] at hm
  have hb0R : (minBStar n c d : ℝ) = 0 :=
    (div_eq_zero_iff.mp hm).resolve_right (div_gcd_pos_real c hd).ne'
  exact minBStar_ne_zero_of_not_dvd hd hgcd hndvd (Int.cast_eq_zero.mp hb0R)

/-- Periodicity of `shiftU` in `c` modulo `d`: `shiftU n (c + j * d) d = shiftU n c d`. -/
theorem shiftU_add_mul_self (n : ℤ) (c d j : ℕ) :
    shiftU n (c + j * d) d = shiftU n c d := by
  rw [shiftU_def, shiftU_def, minBStar_add_mul_self, Nat.gcd_add_mul_right_left]

/-- Exact negation `shiftU n (d - c) d = -shiftU n c d` for `c ≤ d`, `d ≠ 0`,
`(Nat.gcd c d : ℤ) ∣ n`, and `shiftU n c d ≠ 1 / 2`. -/
theorem shiftU_sub_self_of_ne_half {n : ℤ} {c d : ℕ} (hc : c ≤ d) (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (hne : shiftU n c d ≠ 1 / 2) :
    shiftU n (d - c) d = -shiftU n c d := by
  have hgcd_sub : Nat.gcd (d - c) d = Nat.gcd c d := Nat.gcd_self_sub_left hc
  obtain ⟨hgt, hle⟩ := two_mul_minBStar_bounds hd hgcd
  have hlt : 2 * minBStar n c d < ((d / Nat.gcd c d : ℕ) : ℤ) := by
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    rw [shiftU_eq_div_div_gcd n c hd, div_eq_iff (div_gcd_pos_real c hd).ne']
    have heqR := congrArg (Int.cast (R := ℝ)) heq
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at heqR
    linarith
  have hmem : -minBStar n c d ∈ diophantineCoset n (d - c) d := by
    rw [mem_diophantineCoset_sub_self_iff hc, neg_neg]
    exact minBStar_mem_diophantineCoset hd hgcd
  have hb_sub : minBStar n (d - c) d = -minBStar n c d :=
    (eq_minBStar_of_mem_of_bounds hd hmem (by rw [hgcd_sub]; omega)
      (by rw [hgcd_sub]; omega)).symm
  rw [shiftU_def, shiftU_def, hb_sub, hgcd_sub, Int.cast_neg]; ring

/-- Reflection of `shiftU` modulo `1`: for `c ≤ d`, `d ≠ 0`, and `(Nat.gcd c d : ℤ) ∣ n`, there
exists `k : ℤ` such that `shiftU n (d - c) d = -shiftU n c d + (k : ℝ)`. -/
theorem shiftU_sub_self_add_int {n : ℤ} {c d : ℕ} (hc : c ≤ d) (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) :
    ∃ k : ℤ, shiftU n (d - c) d = -shiftU n c d + (k : ℝ) := by
  by_cases hne : shiftU n c d = 1 / 2
  · refine ⟨1, ?_⟩
    have hgcd_sub : Nat.gcd (d - c) d = Nat.gcd c d := Nat.gcd_self_sub_left hc
    have hL : 0 < ((d / Nat.gcd c d : ℕ) : ℤ) := div_gcd_pos_of_ne_zero c hd
    have hb_eq : 2 * minBStar n c d = ((d / Nat.gcd c d : ℕ) : ℤ) := by
      have h1 := hne
      rw [shiftU_eq_div_div_gcd n c hd, div_eq_iff (div_gcd_pos_real c hd).ne'] at h1
      refine Int.cast_injective (α := ℝ) ?_
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; linarith
    have hmem0 : -minBStar n c d ∈ diophantineCoset n (d - c) d := by
      rw [mem_diophantineCoset_sub_self_iff hc, neg_neg]
      exact minBStar_mem_diophantineCoset hd hgcd
    have hmem1 := coset_add_mul_div_gcd hmem0 1
    rw [hgcd_sub, one_mul, show -minBStar n c d + ((d / Nat.gcd c d : ℕ) : ℤ) =
      minBStar n c d by omega] at hmem1
    have hb_sub : minBStar n (d - c) d = minBStar n c d :=
      (eq_minBStar_of_mem_of_bounds hd hmem1 (by rw [hgcd_sub]; omega)
        (by rw [hgcd_sub]; omega)).symm
    have hsub_eq : shiftU n (d - c) d = shiftU n c d := by
      rw [shiftU_def, shiftU_def, hb_sub, hgcd_sub]
    rw [hsub_eq, hne, Int.cast_one]; norm_num
  · exact ⟨0, by rw [shiftU_sub_self_of_ne_half hc hd hgcd hne, Int.cast_zero, add_zero]⟩

/-- Concrete midpoint tie witness `(n, c, d) = (1, 1, 2)`: `shiftU 1 1 2 = 1 / 2`. -/
theorem shiftU_one_one_two : shiftU 1 1 2 = 1 / 2 := by
  have hb : minBStar 1 1 2 = 1 :=
    (eq_minBStar_of_mem_of_bounds (by decide) ⟨1, by norm_num⟩ (by norm_num) (by norm_num)).symm
  rw [shiftU_def, hb]; norm_num

/-- At `(n, c, d) = (1, 1, 2)`, `shiftU 1 (2 - 1) 2 ≠ -shiftU 1 1 2`. -/
theorem shiftU_sub_self_one_one_two_ne_neg : shiftU 1 (2 - 1) 2 ≠ -shiftU 1 1 2 := by
  rw [show (2 : ℕ) - 1 = 1 by decide, shiftU_one_one_two]; norm_num

/-- Lattice scale parameter $v_{c, d} = \frac{c d}{\gcd(c, d)} \in \mathbb{R}$. -/
noncomputable def scaleV (c d : ℕ) : ℝ := ((c : ℝ) * (d : ℝ)) / (Nat.gcd c d : ℝ)

/-- Definitional unfolding of `scaleV`. -/
theorem scaleV_def (c d : ℕ) : scaleV c d = ((c : ℝ) * (d : ℝ)) / (Nat.gcd c d : ℝ) := by rfl

/-- Positivity of `scaleV c d` when `c ≠ 0` and `d ≠ 0`. -/
theorem scaleV_pos {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) : 0 < scaleV c d := by
  rw [scaleV_def]
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hg_pos : (0 : ℝ) < (Nat.gcd c d : ℝ) := Nat.cast_pos.mpr (gcd_pos_of_ne_zero c hd)
  positivity

/-- Agreement of `scaleV c d` with `(Nat.lcm c d : ℝ)` for all `c d : ℕ`. -/
theorem scaleV_eq_natCast_lcm (c d : ℕ) : scaleV c d = (Nat.lcm c d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [scaleV_def]
  · have hg_ne : (Nat.gcd c d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos_of_ne_zero c hd).ne'
    have hlcm : (Nat.gcd c d : ℝ) * (Nat.lcm c d : ℝ) = (c : ℝ) * (d : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm c d
    rw [scaleV_def, ← hlcm, mul_div_cancel_left₀ _ hg_ne]

/-- Exact algebraic factorization `(m + u_{c, d}) v_{c, d} = (b^* + m (d / gcd(c, d))) c` valid
for all `n m : ℤ` and `c d : ℕ`. -/
theorem add_shiftU_mul_scaleV (n m : ℤ) (c d : ℕ) :
    ((m : ℝ) + shiftU n c d) * scaleV c d =
      (((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ) : ℤ) : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [scaleV_def, minBStar_def]
  · have hg_ne : (Nat.gcd c d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos_of_ne_zero c hd).ne'
    have hL_ne : ((d / Nat.gcd c d : ℕ) : ℝ) ≠ 0 := (div_gcd_pos_real c hd).ne'
    have hd_eq : (d : ℝ) = ((d / Nat.gcd c d : ℕ) : ℝ) * (Nat.gcd c d : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right c d)).symm
    have hv_eq : scaleV c d = (c : ℝ) * ((d / Nat.gcd c d : ℕ) : ℝ) := by
      rw [scaleV_def, hd_eq, ← mul_assoc, mul_div_cancel_right₀ _ hg_ne]
    rw [shiftU_eq_div_div_gcd n c hd, hv_eq, add_mul,
      show (minBStar n c d : ℝ) / ((d / Nat.gcd c d : ℕ) : ℝ) *
          ((c : ℝ) * ((d / Nat.gcd c d : ℕ) : ℝ)) =
        (minBStar n c d : ℝ) / ((d / Nat.gcd c d : ℕ) : ℝ) *
          ((d / Nat.gcd c d : ℕ) : ℝ) * (c : ℝ) by ring,
      div_mul_cancel₀ _ hL_ne, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast]
    ring

/-! ### 4. Nonzero Diophantine Solution Carrier and Parameterized Coordinates -/

/-- An ordered pair $(a, b)$ of nonzero integers satisfying $a d - b c = n$, indexing
$\mathcal{T}_n(c, d)$. -/
@[ext]
structure DiophantinePair (n : ℤ) (c d : ℕ) where
  /-- First nonzero integer coordinate $a$. -/
  a : ℤ
  /-- Second nonzero integer coordinate $b$. -/
  b : ℤ
  /-- Nonvanishing of $a$: $a \neq 0$. -/
  a_ne_zero : a ≠ 0
  /-- Nonvanishing of $b$: $b \neq 0$. -/
  b_ne_zero : b ≠ 0
  /-- Linear Diophantine relation $a d - b c = n$. -/
  eq_n : a * (d : ℤ) - b * (c : ℤ) = n
  deriving DecidableEq

/-- Every `p : DiophantinePair n c d` has `p.b ∈ diophantineCoset n c d`. -/
theorem DiophantinePair.b_mem_diophantineCoset {n : ℤ} {c d : ℕ} (p : DiophantinePair n c d) :
    p.b ∈ diophantineCoset n c d := ⟨p.a, p.eq_n⟩

/-- Existence of any `p : DiophantinePair n c d` implies `(Nat.gcd c d : ℤ) ∣ n`. -/
theorem DiophantinePair.gcd_dvd {n : ℤ} {c d : ℕ} (p : DiophantinePair n c d) :
    (Nat.gcd c d : ℤ) ∣ n :=
  (diophantineCoset_nonempty_iff n c d).mp ⟨p.b, p.b_mem_diophantineCoset⟩

/-- When `d ≠ 0`, `p : DiophantinePair n c d` is uniquely determined by `p.b`. -/
theorem DiophantinePair.ext_b {n : ℤ} {c d : ℕ} (hd : d ≠ 0) {p q : DiophantinePair n c d}
    (hb : p.b = q.b) : p = q := by
  ext
  · apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd)
    have h1 := p.eq_n; have h2 := q.eq_n; rw [hb] at h1
    linear_combination h1 - h2
  · exact hb

/-- When `¬ ((Nat.gcd c d : ℤ) ∣ n)`, `DiophantinePair n c d` is empty. -/
theorem isEmpty_diophantinePair_of_not_dvd {n : ℤ} {c d : ℕ}
    (hndvd : ¬ ((Nat.gcd c d : ℤ) ∣ n)) :
    IsEmpty (DiophantinePair n c d) := ⟨fun p ↦ hndvd p.gcd_dvd⟩

/-- The Diophantine sum $\mathcal{T}_n(c, d) = \sum_{a, b \in \mathbb{Z} \setminus \{0\},\,
a d - b c = n} f(b c)$. -/
noncomputable def diophantineSum (n : ℤ) (c d : ℕ) (f : ℤ → ℂ) : ℂ :=
  ∑' p : DiophantinePair n c d, f (p.b * (c : ℤ))

/-- Definitional unfolding of `diophantineSum`. -/
theorem diophantineSum_def (n : ℤ) (c d : ℕ) (f : ℤ → ℂ) :
    diophantineSum n c d f = ∑' p : DiophantinePair n c d, f (p.b * (c : ℤ)) := by rfl

/-- When `¬ ((Nat.gcd c d : ℤ) ∣ n)`, `diophantineSum n c d f = 0`. -/
theorem diophantineSum_of_not_dvd {n : ℤ} {c d : ℕ} (hndvd : ¬ ((Nat.gcd c d : ℤ) ∣ n))
    (f : ℤ → ℂ) :
    diophantineSum n c d f = 0 := by
  have := isEmpty_diophantinePair_of_not_dvd hndvd; simp [diophantineSum_def]

/-- Parameterized $b$-coordinate $b(m) = b^* + m \frac{d}{\gcd(c, d)}$ on the solution coset. -/
def diophantineB (n : ℤ) (c d : ℕ) (m : ℤ) : ℤ :=
  minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)

/-- Definitional unfolding of `diophantineB`. -/
theorem diophantineB_def (n : ℤ) (c d : ℕ) (m : ℤ) :
    diophantineB n c d m = minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ) := by rfl

/-- Parameterized $a$-coordinate $a(m) = (n + b(m) c) / d$ on the solution coset. -/
def diophantineA (n : ℤ) (c d : ℕ) (m : ℤ) : ℤ :=
  (n + diophantineB n c d m * (c : ℤ)) / (d : ℤ)

/-- Definitional unfolding of `diophantineA`. -/
theorem diophantineA_def (n : ℤ) (c d : ℕ) (m : ℤ) :
    diophantineA n c d m = (n + diophantineB n c d m * (c : ℤ)) / (d : ℤ) := by rfl

/-- Linear formula $a(m) = a^* + m \frac{c}{\gcd(c, d)}$ when `d ≠ 0` and
`(Nat.gcd c d : ℤ) ∣ n`. -/
theorem diophantineA_eq_aStar_add_mul {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (m : ℤ) :
    diophantineA n c d m = aStar n c d + m * ((c / Nat.gcd c d : ℕ) : ℤ) := by
  have heq : n + diophantineB n c d m * (c : ℤ) =
      (aStar n c d + m * ((c / Nat.gcd c d : ℕ) : ℤ)) * (d : ℤ) := by
    rw [diophantineB_def]
    linear_combination -(aStar_mul_sub_minBStar_mul hd hgcd) - m * div_gcd_mul_comm c d
  rw [diophantineA_def, heq, Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr hd)]

/-- Diophantine equation `diophantineA n c d m * d - diophantineB n c d m * c = n` for `d ≠ 0` and
`(Nat.gcd c d : ℤ) ∣ n`. -/
theorem diophantineA_mul_sub_diophantineB_mul {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (m : ℤ) :
    diophantineA n c d m * (d : ℤ) - diophantineB n c d m * (c : ℤ) = n := by
  rw [diophantineA_eq_aStar_add_mul hd hgcd m, diophantineB_def]
  linear_combination aStar_mul_sub_minBStar_mul hd hgcd + m * div_gcd_mul_comm c d

/-- For `d ≠ 0` and `(Nat.gcd c d : ℤ) ∣ n`, `diophantineB n c d m = 0 ↔ (d : ℤ) ∣ n ∧ m = 0`. -/
theorem diophantineB_eq_zero_iff {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (m : ℤ) :
    diophantineB n c d m = 0 ↔ (d : ℤ) ∣ n ∧ m = 0 := by
  constructor
  · intro hb0
    have heq := diophantineA_mul_sub_diophantineB_mul hd hgcd m
    rw [hb0, zero_mul, sub_zero] at heq
    have hdn : (d : ℤ) ∣ n := ⟨diophantineA n c d m, by linear_combination -heq⟩
    rw [diophantineB_def, minBStar_eq_zero_of_dvd hdn, zero_add] at hb0
    exact ⟨hdn, (mul_eq_zero.mp hb0).resolve_right (div_gcd_pos_of_ne_zero c hd).ne'⟩
  · rintro ⟨hdn, rfl⟩
    rw [diophantineB_def, minBStar_eq_zero_of_dvd hdn, zero_mul, add_zero]

/-- For `d ≠ 0` and `(Nat.gcd c d : ℤ) ∣ n`,
`diophantineA n c d m = 0 ↔ diophantineB n c d m * (c : ℤ) = -n`. -/
theorem diophantineA_eq_zero_iff {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (m : ℤ) :
    diophantineA n c d m = 0 ↔ diophantineB n c d m * (c : ℤ) = -n := by
  have heq := diophantineA_mul_sub_diophantineB_mul hd hgcd m
  refine ⟨fun ha0 ↦ ?_, fun hbc ↦ ?_⟩
  · rw [ha0, zero_mul, zero_sub] at heq; linear_combination -heq
  · exact (mul_eq_zero.mp (by linear_combination heq + hbc : diophantineA n c d m * (d : ℤ) = 0))
      |>.resolve_right (Nat.cast_ne_zero.mpr hd)

/-- When `c ≠ 0`, `d ≠ 0`, and `(c : ℤ) ∣ n`, there is a unique `m : ℤ` with
`diophantineA n c d m = 0`. -/
theorem existsUnique_diophantineA_eq_zero {n : ℤ} {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hcn : (c : ℤ) ∣ n) :
    ∃! m : ℤ, diophantineA n c d m = 0 := by
  have hgcd : (Nat.gcd c d : ℤ) ∣ n :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c d)) hcn
  have hmem : -(n / (c : ℤ)) ∈ diophantineCoset n c d :=
    ⟨0, by rw [zero_mul, zero_sub, neg_mul, neg_neg, Int.ediv_mul_cancel hcn]⟩
  obtain ⟨m₀, hm₀⟩ := (mem_diophantineCoset_iff_exists_add_mul hd hgcd).mp hmem
  refine ⟨m₀, ?_, fun m hm ↦ ?_⟩
  · dsimp only
    rw [diophantineA_eq_zero_iff hd hgcd, diophantineB_def, ← hm₀, neg_mul,
      Int.ediv_mul_cancel hcn]
  · dsimp only at hm
    rw [diophantineA_eq_zero_iff hd hgcd, diophantineB_def] at hm
    have heq : (minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ) =
        (minBStar n c d + m₀ * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ) := by
      rw [hm, ← hm₀, neg_mul, Int.ediv_mul_cancel hcn]
    exact mul_right_cancel₀ (div_gcd_pos_of_ne_zero c hd).ne'
      (by linear_combination mul_right_cancel₀ (Nat.cast_ne_zero.mpr hc) heq)

end Papers.arxiv_2307_03144
