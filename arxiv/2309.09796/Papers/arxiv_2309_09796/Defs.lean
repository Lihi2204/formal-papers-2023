module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding, Wenguang Zhai, and Lilu Zhao,
   "On a conjecture of Ramírez Alfonsín and Skałba II",
   arXiv:2309.09796 (v1), https://arxiv.org/abs/2309.09796v1.
   Copyright (c) 2023 Yuchen Ding, Wenguang Zhai, and Lilu Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import PaperLib.NumberTheory.Sieve.BombieriVinogradov
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Frobenius Prime Counting, Sylvester Symmetry, and Circle-Method Dissection (`arXiv:2309.09796v1`)

Core mathematical definitions, Sylvester reflection symmetry, arithmetic-progression bridges, and
the Farey major/minor circle-method orthogonality dissection from Sections 1 and 2 of Yuchen Ding,
Wenguang Zhai, and Lilu Zhao, *On a conjecture of Ramírez Alfonsín and Skałba II*
(`arXiv:2309.09796v1`, `main.tex`).

## Main declarations

- **Frobenius bound and semigroup representability**:
  - `Papers.arxiv_2309_09796.frobeniusBound`, `Papers.arxiv_2309_09796.isRep`,
    `Papers.arxiv_2309_09796.repFinset`:
    $g_{c,d} = cd - c - d$, representability $n = cx + dy$ ($x, y \in \mathbb{Z}_{\ge 0}$), and
    decidable represented integers $\le g_{c,d}$.
  - `Papers.arxiv_2309_09796.frobeniusNumber_frobeniusBound`,
    `Papers.arxiv_2309_09796.sylvester_symm_iff`,
    `Papers.arxiv_2309_09796.two_mul_card_repFinset`,
    `Papers.arxiv_2309_09796.unique_rep_of_lt_mul`:
    Sylvester's Frobenius number, reflection symmetry, half-count $(g_{c,d} + 1)/2$, and
    uniqueness of $(x, y)$ below $cd$.
- **Prime and von Mangoldt counting functions and Conjecture 1**:
  - `Papers.arxiv_2309_09796.primeRepCount` ($\pi_{c,d}$),
    `Papers.arxiv_2309_09796.vonMangoldtRepSum` ($\psi_{c,d}$),
    `Papers.arxiv_2309_09796.primeThetaRepSum` ($\vartheta_{c,d}(t)$),
    `Papers.arxiv_2309_09796.apVonMangoldtSum` ($\psi(N; q, m)$), and
    `Papers.arxiv_2309_09796.RamirezAlfonsinSkalbaConjecture`.
- **Exponential sums, major/minor arcs, and orthogonality (–)**:
  - `Papers.arxiv_2309_09796.frobeniusPrimeExpSum` ($f(\alpha)$),
    `Papers.arxiv_2309_09796.frobeniusPairExpSum` ($h(\alpha)$),
    `Papers.arxiv_2309_09796.majorArcs` ($\mathfrak{M}(Q)$),
    `Papers.arxiv_2309_09796.minorArcs` ($\mathfrak{m}(Q)$).
  - `Papers.arxiv_2309_09796.disjoint_majorArcInterval`,
    `Papers.arxiv_2309_09796.majorArcs_subset_shiftedUnitInterval`,
    `Papers.arxiv_2309_09796.vonMangoldtRepSum_eq_integral_zero_one`,
    `Papers.arxiv_2309_09796.vonMangoldtRepSum_eq_major_add_minor`,
    `Papers.arxiv_2309_09796.integral_majorArcs_eq_sum`.
- **Concrete intended-domain witness**:
  - `Papers.arxiv_2309_09796.two_mul_card_repFinset_five_seven`,
    `Papers.arxiv_2309_09796.primeRepCount_five_seven`.

## Source correspondence

- `main.tex`:
  - Section 1 (, lines 95–167): `frobeniusBound`, `isRep`, `primeRepCount`,
    `vonMangoldtRepSum`, `primeThetaRepSum`, `apVonMangoldtSum`,
    `RamirezAlfonsinSkalbaConjecture`, Sylvester symmetry (`sylvester_symm_iff`,
    `two_mul_card_repFinset`).
  - Section 2 (–, lines 169–198): `majorArcInterval`, `majorArcs`,
    `minorArcs`, `frobeniusPrimeExpSum`, `frobeniusPairExpSum`,
    `vonMangoldtRepSum_eq_major_add_minor`, `integral_majorArcs_eq_sum`.

## Formalization Notes

None in Sections 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2309_09796

open Finset MeasureTheory

/-! ### 1. Frobenius Bound, Representability, and Sylvester's Symmetry -/

/-- The Frobenius number $g_{c,d} = cd - c - d$ of two generators $c, d$. -/
def frobeniusBound (c d : ℕ) : ℕ :=
  c * d - c - d

/-- Definitional equality for `Papers.arxiv_2309_09796.frobeniusBound`. -/
theorem frobeniusBound_def (c d : ℕ) : frobeniusBound c d = c * d - c - d :=
  rfl

/-- Algebraic identity $g_{c,d} + 1 = (c - 1)(d - 1)$ for $c, d > 1$. -/
theorem frobeniusBound_add_one {c d : ℕ} (hc : 1 < c) (hd : 1 < d) :
    frobeniusBound c d + 1 = (c - 1) * (d - 1) := by
  have h1 : c ≤ c * d := Nat.le_mul_of_pos_right c (by omega)
  have hmul : c + d ≤ c * d := by nlinarith
  have h2 : d ≤ c * d - c := by omega
  rw [frobeniusBound_def]
  zify [h1, h2, show 1 ≤ c by omega, show 1 ≤ d by omega]
  ring

/-- Cast identity `(frobeniusBound c d : ℝ) = c * d - c - d` for $c, d > 1$. -/
theorem frobeniusBound_cast_real {c d : ℕ} (hc : 1 < c) (hd : 1 < d) :
    (frobeniusBound c d : ℝ) = (c : ℝ) * d - c - d := by
  have h1 := frobeniusBound_add_one hc hd
  have h1R : (frobeniusBound c d : ℝ) + 1 = ((c : ℝ) - 1) * ((d : ℝ) - 1) := by
    have hz : ((frobeniusBound c d + 1 : ℕ) : ℝ) = (((c - 1) * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [show 1 ≤ c by omega, show 1 ≤ d by omega] at hz
    exact hz
  linarith

/-- Positivity $1 \le g_{c,d}$ whenever $1 < c$ and $c < d$. -/
theorem one_le_frobeniusBound {c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    1 ≤ frobeniusBound c d := by
  have h1 := frobeniusBound_add_one hc (by omega : 1 < d)
  have h2 : 2 ≤ (c - 1) * (d - 1) :=
    Nat.mul_le_mul (show 1 ≤ c - 1 by omega) (show 2 ≤ d - 1 by omega)
  omega

/-- Strict positivity $0 < g_{c,d}$ whenever $1 < c$ and $c < d$. -/
theorem frobeniusBound_pos {c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    0 < frobeniusBound c d :=
  one_le_frobeniusBound hc hcd

/-- When $3 \le c < d$, $5 \le g_{c,d}$. -/
theorem five_le_frobeniusBound {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    5 ≤ frobeniusBound c d := by
  have h1 := frobeniusBound_add_one (by omega : 1 < c) (by omega : 1 < d)
  have h2 : 6 ≤ (c - 1) * (d - 1) :=
    Nat.mul_le_mul (show 2 ≤ c - 1 by omega) (show 3 ≤ d - 1 by omega)
  omega

/-- When $2 \le c < d$, $\gcd(c, d) = 1$, and $(c, d) \neq (2, 3)$, $3 \le g_{c,d}$. -/
theorem three_le_frobeniusBound {c d : ℕ} (hc : 2 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    3 ≤ frobeniusBound c d := by
  have h1 := frobeniusBound_add_one (by omega : 1 < c) (by omega : 1 < d)
  rcases eq_or_lt_of_le hc with rfl | hc3
  · have hne4 : d ≠ 4 := by
      rintro rfl
      have h2 : 2 ∣ Nat.gcd 2 4 := by decide
      rw [hcop.gcd_eq_one] at h2
      omega
    have hd5 : 5 ≤ d := by omega
    simp only [show 2 - 1 = 1 by decide, one_mul] at h1
    omega
  · have h2 : 6 ≤ (c - 1) * (d - 1) :=
      Nat.mul_le_mul (show 2 ≤ c - 1 by omega) (show 3 ≤ d - 1 by omega)
    omega

/-- When $3 \le c < d$, $c d \le 3 g_{c,d}$. -/
theorem mul_le_three_mul_frobeniusBound {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    c * d ≤ 3 * frobeniusBound c d := by
  have h1 := frobeniusBound_cast_real (by omega : 1 < c) (by omega : 1 < d)
  have hle : (c : ℝ) * d ≤ 3 * (frobeniusBound c d : ℝ) := by
    have hcR : (3 : ℝ) ≤ c := by exact_mod_cast hc
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    nlinarith
  exact_mod_cast hle

/-- When $4 \le c < d$, $c d \le 2 g_{c,d}$. -/
theorem mul_le_two_mul_frobeniusBound {c d : ℕ} (hc : 4 ≤ c) (hcd : c < d) :
    c * d ≤ 2 * frobeniusBound c d := by
  have h1 := frobeniusBound_cast_real (by omega : 1 < c) (by omega : 1 < d)
  have hle : (c : ℝ) * d ≤ 2 * (frobeniusBound c d : ℝ) := by
    have hcR : (4 : ℝ) ≤ c := by exact_mod_cast hc
    have hdR : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
    nlinarith
  exact_mod_cast hle

/-- When $1 < c < d$ are coprime and $(c, d) \neq (2, 3)$, $3 c d \le 10 g_{c,d}$. -/
theorem three_mul_le_ten_mul_frobeniusBound {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    3 * (c * d) ≤ 10 * frobeniusBound c d := by
  have h1 := frobeniusBound_cast_real hc (by omega : 1 < d)
  have hle : (3 : ℝ) * (c * d) ≤ 10 * (frobeniusBound c d : ℝ) := by
    rcases eq_or_lt_of_le (show 2 ≤ c by omega) with rfl | hc3
    · have hne4 : d ≠ 4 := by
        rintro rfl
        have h2 : 2 ∣ Nat.gcd 2 4 := by decide
        rw [hcop.gcd_eq_one] at h2
        omega
      have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
      norm_num at h1 ⊢
      nlinarith
    · have hcR : (3 : ℝ) ≤ c := by exact_mod_cast hc3
      have hdR : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
      nlinarith
  exact_mod_cast hle

/-- Quadratic lower bound $c^2 - c - 1 \le g_{c,d}$ for $1 < c < d$. -/
theorem sq_sub_sub_one_le_frobeniusBound {c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    c ^ 2 - c - 1 ≤ frobeniusBound c d := by
  have h1 := frobeniusBound_add_one hc (by omega : 1 < d)
  have h2 : (c - 1) * c ≤ (c - 1) * (d - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (c - 1) * c = c ^ 2 - c := by
    have h4 : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
    zify [show 1 ≤ c by omega, h4]
    ring
  omega

/-- Representability as $cx + dy = n$ with $x, y \in \mathbb{Z}_{\ge 0}$. -/
def isRep (c d n : ℕ) : Prop :=
  ∃ x y : ℕ, c * x + d * y = n

/-- Definitional equality for `Papers.arxiv_2309_09796.isRep`. -/
theorem isRep_def (c d n : ℕ) : isRep c d n ↔ ∃ x y : ℕ, c * x + d * y = n :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2309_09796.isRep c d n` and membership in the additive
submonoid generated by `{c, d}`. -/
@[simp, grind =]
theorem isRep_iff_mem_closure (c d n : ℕ) :
    isRep c d n ↔ n ∈ AddSubmonoid.closure ({c, d} : Set ℕ) := by
  rw [isRep_def, AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul, mul_comm]

/-- Zero is always representable. -/
theorem isRep_zero (c d : ℕ) : isRep c d 0 :=
  ⟨0, 0, by simp⟩

/-- Closure of `Papers.arxiv_2309_09796.isRep` under addition. -/
theorem isRep_add {c d m n : ℕ} (hm : isRep c d m) (hn : isRep c d n) : isRep c d (m + n) := by
  rw [isRep_iff_mem_closure] at hm hn ⊢
  exact add_mem hm hn

/-- `frobeniusBound c d` is the Frobenius number of `{c, d}` when `1 < c`, `1 < d`, and
`Nat.Coprime c d`. -/
theorem frobeniusNumber_frobeniusBound {c d : ℕ} (hc : 1 < c) (hd : 1 < d)
    (hcop : Nat.Coprime c d) :
    FrobeniusNumber (frobeniusBound c d) {c, d} :=
  frobeniusNumber_pair hcop hc hd

/-- `frobeniusBound c d` is not representable as $cx + dy$. -/
theorem not_isRep_frobeniusBound {c d : ℕ} (hc : 1 < c) (hd : 1 < d) (hcop : Nat.Coprime c d) :
    ¬ isRep c d (frobeniusBound c d) := by
  rw [isRep_iff_mem_closure]
  exact (frobeniusNumber_iff.mp (frobeniusNumber_frobeniusBound hc hd hcop)).1

/-- Every integer strictly exceeding `frobeniusBound c d` is representable as $cx + dy$. -/
theorem isRep_of_frobeniusBound_lt {c d n : ℕ} (hc : 1 < c) (hd : 1 < d)
    (hcop : Nat.Coprime c d) (hn : frobeniusBound c d < n) : isRep c d n := by
  rw [isRep_iff_mem_closure]
  exact (frobeniusNumber_iff.mp (frobeniusNumber_frobeniusBound hc hd hcop)).2 n hn

/-- Uniqueness of representation $n = cx + dy$ for $n < cd$ when $\gcd(c, d) = 1$. -/
theorem unique_rep_of_lt_mul {c d n x₁ y₁ x₂ y₂ : ℕ} (hcop : Nat.Coprime c d) (hn : n < c * d)
    (h₁ : c * x₁ + d * y₁ = n) (h₂ : c * x₂ + d * y₂ = n) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx1_lt : x₁ < d := by nlinarith
  have hx2_lt : x₂ < d := by nlinarith
  have hdvd_x : d ∣ (if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂) := by
    apply hcop.symm.dvd_of_dvd_mul_left
    split_ifs with hle
    · have heq : c * (x₂ - x₁) = d * (y₁ - y₂) := by
        zify [hle, show y₂ ≤ y₁ by nlinarith]
        linarith
      exact ⟨y₁ - y₂, heq⟩
    · have hlt : x₂ ≤ x₁ := Nat.le_of_not_ge hle
      have heq : c * (x₁ - x₂) = d * (y₂ - y₁) := by
        zify [hlt, show y₁ ≤ y₂ by nlinarith]
        linarith
      exact ⟨y₂ - y₁, heq⟩
  have hxeq : x₁ = x₂ := by
    by_contra hne
    have hpos : 0 < (if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂) := by split_ifs <;> omega
    have hle := Nat.le_of_dvd hpos hdvd_x
    split_ifs at hle <;> omega
  subst hxeq
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    rw [this, mul_zero] at hn
    omega
  have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
  exact ⟨rfl, hy⟩

/-- Any representation $cx + dy = n \le g_{c,d}$ satisfies $x < d$ and $y < c$. -/
theorem rep_bounds_of_le_frobeniusBound {c d n x y : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hn : n ≤ frobeniusBound c d) (h : c * x + d * y = n) :
    x < d ∧ y < c := by
  have hlt : n < c * d := by
    have hmul : 1 ≤ c * d := Nat.mul_pos hc hd
    rw [frobeniusBound_def] at hn
    omega
  constructor <;> nlinarith

/-- **Sylvester's reflection symmetry**: for coprime $c, d > 1$ and $0 \le s \le g_{c,d}$,
$s$ is representable if and only if $g_{c,d} - s$ is not representable. -/
theorem sylvester_symm_iff {c d s : ℕ} (hc : 1 < c) (hd : 1 < d) (hcop : Nat.Coprime c d)
    (hs : s ≤ frobeniusBound c d) :
    isRep c d s ↔ ¬ isRep c d (frobeniusBound c d - s) := by
  constructor
  · intro hs_rep hsub_rep
    have hsum : s + (frobeniusBound c d - s) = frobeniusBound c d := by omega
    exact not_isRep_frobeniusBound hc hd hcop (hsum ▸ isRep_add hs_rep hsub_rep)
  · intro hsub_not
    by_contra hs_not
    have hbez : (c : ℤ) * Nat.gcdA c d + (d : ℤ) * Nat.gcdB c d = 1 := by
      have hg := Nat.gcd_eq_gcd_ab c d
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg.symm
    let x : ℤ := (s : ℤ) * Nat.gcdA c d
    let y : ℤ := (s : ℤ) * Nat.gcdB c d
    have hxy : (c : ℤ) * x + (d : ℤ) * y = (s : ℤ) := by
      calc (c : ℤ) * x + (d : ℤ) * y
          = (s : ℤ) * ((c : ℤ) * Nat.gcdA c d + (d : ℤ) * Nat.gcdB c d) := by
            simp only [x, y]; ring
        _ = (s : ℤ) := by rw [hbez, mul_one]
    have hd_pos : (0 : ℤ) < d := by omega
    let r : ℤ := x % (d : ℤ)
    let k : ℤ := x / (d : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg x hd_pos.ne'
    have hrd : r < d := Int.emod_lt_of_pos x hd_pos
    have hdiv : (d : ℤ) * k + r = x := Int.mul_ediv_add_emod x d
    let y' : ℤ := y + k * (c : ℤ)
    have hs_rep : (c : ℤ) * r + (d : ℤ) * y' = (s : ℤ) := by
      calc (c : ℤ) * r + (d : ℤ) * y'
          = (c : ℤ) * ((d : ℤ) * k + r) + (d : ℤ) * y := by simp only [y']; ring
        _ = (s : ℤ) := by rw [hdiv, hxy]
    by_cases hy' : 0 ≤ y'
    · apply hs_not
      refine ⟨r.toNat, y'.toNat, ?_⟩
      refine Nat.cast_injective (R := ℤ) ?_
      push_cast
      rw [Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hy', hs_rep]
    · apply hsub_not
      have hg_cast : (frobeniusBound c d : ℤ) = (c : ℤ) * d - c - d := by
        have h1 := frobeniusBound_add_one hc hd
        have hz : ((frobeniusBound c d + 1 : ℕ) : ℤ) = (((c - 1) * (d - 1) : ℕ) : ℤ) := by
          exact_mod_cast h1
        push_cast [show 1 ≤ c by omega, show 1 ≤ d by omega] at hz
        linarith
      refine ⟨((d : ℤ) - 1 - r).toNat, (-1 - y').toNat, ?_⟩
      refine Nat.cast_injective (R := ℤ) ?_
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.ofNat_sub hs, hg_cast, ← hs_rep]
      ring

/-- For coprime $c, d > 1$, the Frobenius number $g_{c,d}$ is odd. -/
theorem odd_frobeniusBound {c d : ℕ} (hc : 1 < c) (hd : 1 < d) (hcop : Nat.Coprime c d) :
    Odd (frobeniusBound c d) := by
  have heven : Even (frobeniusBound c d + 1) := by
    rw [frobeniusBound_add_one hc hd]
    by_cases hc2 : Even c
    · have hd_odd : Odd d := by
        by_contra hd_even
        rw [Nat.not_odd_iff_even] at hd_even
        have h2 : 2 ∣ Nat.gcd c d := Nat.dvd_gcd (even_iff_two_dvd.mp hc2)
          (even_iff_two_dvd.mp hd_even)
        rw [hcop.gcd_eq_one] at h2
        omega
      obtain ⟨k, hk⟩ := hd_odd
      have hk1 : d - 1 = 2 * k := by omega
      exact ⟨(c - 1) * k, by rw [hk1]; ring⟩
    · rw [Nat.not_even_iff_odd] at hc2
      obtain ⟨k, hk⟩ := hc2
      have hk1 : c - 1 = 2 * k := by omega
      exact ⟨k * (d - 1), by rw [hk1]; ring⟩
  obtain ⟨m, hm⟩ := heven
  exact ⟨m - 1, by omega⟩

/-- Decidable finset of representable integers in $[0, g_{c,d}]$. -/
def repFinset (c d : ℕ) : Finset ℕ :=
  (Finset.Iic (frobeniusBound c d)).filter (fun n ↦ ∃ x ≤ n, ∃ y ≤ n, c * x + d * y = n)

/-- Membership in `Papers.arxiv_2309_09796.repFinset` agrees with
`Papers.arxiv_2309_09796.isRep` when $c, d > 0$. -/
theorem mem_repFinset_iff {c d n : ℕ} (hc : 0 < c) (hd : 0 < d) :
    n ∈ repFinset c d ↔ n ≤ frobeniusBound c d ∧ isRep c d n := by
  simp only [repFinset, Finset.mem_filter, Finset.mem_Iic, isRep_def]
  constructor
  · rintro ⟨hn, x, _, y, _, hxy⟩
    exact ⟨hn, x, y, hxy⟩
  · rintro ⟨hn, x, y, hxy⟩
    refine ⟨hn, x, ?_, y, ?_, hxy⟩ <;> nlinarith

/-- Exactly half of the integers in $[0, g_{c,d}]$ are representable:
`2 * (repFinset c d).card = frobeniusBound c d + 1`. -/
theorem two_mul_card_repFinset {c d : ℕ} (hc : 1 < c) (hd : 1 < d) (hcop : Nat.Coprime c d) :
    2 * (repFinset c d).card = frobeniusBound c d + 1 := by
  let S := Finset.Iic (frobeniusBound c d)
  let A := repFinset c d
  let B := S \ A
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hcard_sum : A.card + B.card = frobeniusBound c d + 1 := by
    rw [← Finset.card_union_of_disjoint hAB, hunion, Nat.card_Iic]
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun s _ ↦ frobeniusBound c d - s) ?_ ?_ ?_
    · intro s hs
      have hs' := (mem_repFinset_iff (by omega) (by omega)).mp hs
      rw [Finset.mem_sdiff, Finset.mem_Iic]
      refine ⟨by omega, fun hmem ↦ ?_⟩
      have hmem' := (mem_repFinset_iff (by omega) (by omega)).mp hmem
      exact (sylvester_symm_iff hc hd hcop hs'.1).mp hs'.2 hmem'.2
    · intro s₁ hs₁ s₂ hs₂ heq
      have h₁ := ((mem_repFinset_iff (by omega) (by omega)).mp hs₁).1
      have h₂ := ((mem_repFinset_iff (by omega) (by omega)).mp hs₂).1
      have heq' : frobeniusBound c d - s₁ = frobeniusBound c d - s₂ := heq
      omega
    · intro t ht
      rw [Finset.mem_sdiff, Finset.mem_Iic] at ht
      have ht_not : ¬ isRep c d t := fun hr ↦
        ht.2 ((mem_repFinset_iff (by omega) (by omega)).mpr ⟨ht.1, hr⟩)
      have hsub_rep : isRep c d (frobeniusBound c d - t) := by
        rw [sylvester_symm_iff hc hd hcop (by omega), Nat.sub_sub_self ht.1]
        exact ht_not
      refine ⟨frobeniusBound c d - t,
        (mem_repFinset_iff (by omega) (by omega)).mpr ⟨by omega, hsub_rep⟩,
        Nat.sub_sub_self ht.1⟩
  have hcard_sum' : (repFinset c d).card + B.card = frobeniusBound c d + 1 := hcard_sum
  have hbij' : (repFinset c d).card = B.card := hbij
  omega

/-- Real-valued exact count of representable integers in $[0, g_{c,d}]$. -/
theorem card_repFinset_eq_half_real {c d : ℕ} (hc : 1 < c) (hd : 1 < d)
    (hcop : Nat.Coprime c d) :
    ((repFinset c d).card : ℝ) = ((frobeniusBound c d : ℝ) + 1) / 2 := by
  have h : (2 * (repFinset c d).card : ℝ) = (frobeniusBound c d + 1 : ℝ) := by
    exact_mod_cast two_mul_card_repFinset hc hd hcop
  linarith

/-! ### 2. Prime Counting, von Mangoldt Sums, and Conjecture 1 -/

/-- Decidable finset of primes $p \le g_{c,d}$ representable as $cx + dy$. -/
def primeRepFinset (c d : ℕ) : Finset ℕ :=
  (repFinset c d).filter Nat.Prime

/-- Membership characterization for `Papers.arxiv_2309_09796.primeRepFinset`. -/
theorem mem_primeRepFinset_iff {c d p : ℕ} (hc : 0 < c) (hd : 0 < d) :
    p ∈ primeRepFinset c d ↔ p ≤ frobeniusBound c d ∧ Nat.Prime p ∧ isRep c d p := by
  rw [primeRepFinset, Finset.mem_filter, mem_repFinset_iff hc hd]
  tauto

/-- Number $\pi_{c,d}$ of primes $p \le g_{c,d}$ representable as $cx + dy$ ($x, y \ge 0$). -/
def primeRepCount (c d : ℕ) : ℕ :=
  (primeRepFinset c d).card

/-- Definitional equality for `Papers.arxiv_2309_09796.primeRepCount`. -/
theorem primeRepCount_def (c d : ℕ) : primeRepCount c d = (primeRepFinset c d).card :=
  rfl

/-- Trivial upper bound $\pi_{c,d} \le \pi(g_{c,d})$. -/
theorem primeRepCount_le_primeCounting (c d : ℕ) :
    primeRepCount c d ≤ Nat.primeCounting (frobeniusBound c d) := by
  rw [primeRepCount_def, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [primeRepFinset, Finset.mem_filter, repFinset, Finset.mem_filter, Finset.mem_Iic] at hp
  exact Nat.mem_primesLE.mpr ⟨hp.1.1, hp.2⟩

/-- Weighted prime-power sum $\psi_{c,d} = \sum_{n \le g_{c,d},\, n = cx + dy} \Lambda(n)$. -/
noncomputable def vonMangoldtRepSum (c d : ℕ) : ℝ :=
  ∑ n ∈ repFinset c d, ArithmeticFunction.vonMangoldt n

/-- Definitional equality for `Papers.arxiv_2309_09796.vonMangoldtRepSum`. -/
theorem vonMangoldtRepSum_def (c d : ℕ) :
    vonMangoldtRepSum c d = ∑ n ∈ repFinset c d, ArithmeticFunction.vonMangoldt n :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2309_09796.vonMangoldtRepSum`. -/
theorem vonMangoldtRepSum_nonneg (c d : ℕ) : 0 ≤ vonMangoldtRepSum c d :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Upper bound $\psi_{c,d} \le \psi(g_{c,d})$. -/
theorem vonMangoldtRepSum_le_psi (c d : ℕ) :
    vonMangoldtRepSum c d ≤ Chebyshev.psi (frobeniusBound c d) := by
  rw [vonMangoldtRepSum_def, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset _ _).trans fun n hn ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le n, Finset.mem_Iic.mp hn⟩)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Chebyshev $\vartheta$-sum restricted to representable primes:
$\vartheta_{c,d}(t) = \sum_{p \le t,\, p \le g_{c,d},\, p = cx + dy} \log p$. -/
noncomputable def primeThetaRepSum (c d : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ (primeRepFinset c d).filter (· ≤ ⌊t⌋₊), Real.log p

/-- Definitional equality for `Papers.arxiv_2309_09796.primeThetaRepSum`. -/
theorem primeThetaRepSum_def (c d : ℕ) (t : ℝ) :
    primeThetaRepSum c d t = ∑ p ∈ (primeRepFinset c d).filter (· ≤ ⌊t⌋₊), Real.log p :=
  rfl

/-- Vanishing of `Papers.arxiv_2309_09796.primeThetaRepSum` for $t < 2$. -/
@[simp, grind =]
theorem primeThetaRepSum_eq_zero_of_lt_two (c d : ℕ) {t : ℝ} (ht : t < 2) :
    primeThetaRepSum c d t = 0 := by
  rw [primeThetaRepSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter, primeRepFinset, Finset.mem_filter] at hp
  have hp2 : 2 ≤ p := hp.1.2.two_le
  have hlt : ⌊t⌋₊ < 2 := by
    rcases lt_or_ge t 0 with ht0 | ht0
    · rw [Nat.floor_of_nonpos ht0.le]; decide
    · exact (Nat.floor_lt ht0).mpr ht
  omega

/-- Nonnegativity of `Papers.arxiv_2309_09796.primeThetaRepSum`. -/
theorem primeThetaRepSum_nonneg (c d : ℕ) (t : ℝ) : 0 ≤ primeThetaRepSum c d t :=
  Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _

/-- Monotonicity of `Papers.arxiv_2309_09796.primeThetaRepSum` in $t$. -/
theorem primeThetaRepSum_mono (c d : ℕ) : Monotone (primeThetaRepSum c d) := by
  intro s t hst
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
    (fun _ _ _ ↦ Real.log_natCast_nonneg _)
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.trans (Nat.floor_mono hst)⟩

/-- Upper bound $\vartheta_{c,d}(t) \le \vartheta(t)$ for all $t \in \mathbb{R}$. -/
theorem primeThetaRepSum_le_theta (c d : ℕ) (t : ℝ) :
    primeThetaRepSum c d t ≤ Chebyshev.theta t := by
  rw [primeThetaRepSum_def, Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Real.log_natCast_nonneg _)
  intro p hp
  rw [Finset.mem_filter, primeRepFinset, Finset.mem_filter] at hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hp.2⟩, hp.1.2⟩

/-- Evaluation $\vartheta_{c,d}(g_{c,d}) = \sum_{p \in \mathrm{primeRepFinset}\ c\ d} \log p$. -/
theorem primeThetaRepSum_frobeniusBound (c d : ℕ) :
    primeThetaRepSum c d (frobeniusBound c d) =
      ∑ p ∈ primeRepFinset c d, Real.log p := by
  rw [primeThetaRepSum_def, Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hp
  rw [primeRepFinset, Finset.mem_filter, repFinset, Finset.mem_filter, Finset.mem_Iic] at hp
  exact hp.1.1

/-- Arithmetic progression Chebyshev sum
$\psi(N; q, m) = \sum_{n \le N,\, n \equiv m \pmod q} \Lambda(n)$. -/
noncomputable def apVonMangoldtSum (N : ℝ) (q : ℕ) (m : ℤ) : ℝ :=
  ∑ n ∈ (Finset.Icc 0 ⌊N⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ m [ZMOD q]),
    ArithmeticFunction.vonMangoldt n

/-- Definitional equality for `Papers.arxiv_2309_09796.apVonMangoldtSum`. -/
theorem apVonMangoldtSum_def (N : ℝ) (q : ℕ) (m : ℤ) :
    apVonMangoldtSum N q m =
      ∑ n ∈ (Finset.Icc 0 ⌊N⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ m [ZMOD q]),
        ArithmeticFunction.vonMangoldt n :=
  rfl

/-- Bridge identifying `Papers.arxiv_2309_09796.apVonMangoldtSum` with `Chebyshev.psiIntMod`. -/
@[simp, grind =]
theorem apVonMangoldtSum_eq_psiIntMod (N : ℝ) (q : ℕ) (m : ℤ) :
    apVonMangoldtSum N q m = Chebyshev.psiIntMod N q m := by
  rw [apVonMangoldtSum_def, Chebyshev.psiIntMod_def, Finset.sum_filter, Finset.sum_filter]
  have hIcc : Finset.Icc 0 ⌊N⌋₊ = insert 0 (Finset.Ioc 0 ⌊N⌋₊) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp

/-- Bridge identifying `Papers.arxiv_2309_09796.apVonMangoldtSum` with `Chebyshev.psiMod`. -/
theorem apVonMangoldtSum_eq_psiMod (N : ℝ) (q : ℕ) (m : ℤ) :
    apVonMangoldtSum N q m = Chebyshev.psiMod q (m : ZMod q) N := by
  rw [apVonMangoldtSum_eq_psiIntMod, Chebyshev.psiIntMod_eq_psiMod]

/-- **Conjecture of Ramírez Alfonsín and Skałba (2020)**:
for relatively prime integers $1 < c < d$, $\pi_{c,d} \sim \frac{1}{2} \pi(g_{c,d})$ as
$c \to \infty$ (proved unconditionally by Ding, Zhai, and Zhao in `arXiv:2309.09796`). -/
def RamirezAlfonsinSkalbaConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℕ, 1 < C₀ ∧
    ∀ c d : ℕ, C₀ ≤ c → c < d → Nat.Coprime c d →
      |((primeRepCount c d : ℝ) / ((Nat.primeCounting (frobeniusBound c d) : ℝ) / 2)) - 1| ≤ ε

/-- Definitional unfolding for `Papers.arxiv_2309_09796.RamirezAlfonsinSkalbaConjecture`. -/
theorem ramirezAlfonsinSkalbaConjecture_def :
    RamirezAlfonsinSkalbaConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℕ, 1 < C₀ ∧
        ∀ c d : ℕ, C₀ ≤ c → c < d → Nat.Coprime c d →
          |((primeRepCount c d : ℝ) /
              ((Nat.primeCounting (frobeniusBound c d) : ℝ) / 2)) - 1| ≤ ε :=
  Iff.rfl

/-! ### 3. Exponential Sums, Major/Minor Arcs, and Orthogonality
(–) -/

/-- Prime exponential sum $f(\alpha) = \sum_{0 \le n \le g_{c,d}} \Lambda(n)\, e(\alpha n)$. -/
noncomputable def frobeniusPrimeExpSum (c d : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 (frobeniusBound c d),
    (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)

/-- Definitional equality for `Papers.arxiv_2309_09796.frobeniusPrimeExpSum`. -/
theorem frobeniusPrimeExpSum_def (c d : ℕ) (α : ℝ) :
    frobeniusPrimeExpSum c d α =
      ∑ n ∈ Finset.Icc 0 (frobeniusBound c d),
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) :=
  rfl

/-- Identification of `Papers.arxiv_2309_09796.frobeniusPrimeExpSum` with
`CircleMethod.primeExpSum`. -/
@[simp, grind =]
theorem frobeniusPrimeExpSum_eq_primeExpSum (c d : ℕ) (α : ℝ) :
    frobeniusPrimeExpSum c d α = CircleMethod.primeExpSum (frobeniusBound c d) α := by
  rw [frobeniusPrimeExpSum_def, CircleMethod.primeExpSum_def, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 (frobeniusBound c d) =
      insert 0 (Finset.Icc 1 (frobeniusBound c d)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp

/-- $1$-periodicity of `Papers.arxiv_2309_09796.frobeniusPrimeExpSum`. -/
theorem frobeniusPrimeExpSum_periodic (c d : ℕ) :
    Function.Periodic (frobeniusPrimeExpSum c d) 1 := by
  intro α
  simp_rw [frobeniusPrimeExpSum_eq_primeExpSum]
  exact CircleMethod.primeExpSum_periodic (frobeniusBound c d) α

/-- Continuity of `Papers.arxiv_2309_09796.frobeniusPrimeExpSum`. -/
@[fun_prop]
theorem continuous_frobeniusPrimeExpSum (c d : ℕ) :
    Continuous (frobeniusPrimeExpSum c d) := by
  rw [show frobeniusPrimeExpSum c d = CircleMethod.primeExpSum (frobeniusBound c d) from
    funext (frobeniusPrimeExpSum_eq_primeExpSum c d)]
  exact CircleMethod.continuous_primeExpSum (frobeniusBound c d)

/-- Trivial bound $\|f(\alpha)\| \le \psi(g_{c,d})$. -/
theorem norm_frobeniusPrimeExpSum_le_psi (c d : ℕ) (α : ℝ) :
    ‖frobeniusPrimeExpSum c d α‖ ≤ Chebyshev.psi (frobeniusBound c d) := by
  rw [frobeniusPrimeExpSum_eq_primeExpSum, CircleMethod.primeExpSum_def, Nat.floor_natCast]
  calc ‖∑ n ∈ Finset.Icc 1 (frobeniusBound c d),
          (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 (frobeniusBound c d),
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 (frobeniusBound c d), ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ = Chebyshev.psi (frobeniusBound c d) := by
        rw [Chebyshev.psi, Nat.floor_natCast]
        congr 1

/-- Linear-combination exponential sum
$h(\alpha) = \sum_{0 \le x \le d} \sum_{0 \le y \le c} e(\alpha(cx + dy))$. -/
noncomputable def frobeniusPairExpSum (c d : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
    CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α)

/-- Definitional equality for `Papers.arxiv_2309_09796.frobeniusPairExpSum`. -/
theorem frobeniusPairExpSum_def (c d : ℕ) (α : ℝ) :
    frobeniusPairExpSum c d α =
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α) :=
  rfl

/-- Factorization of $h(\alpha)$ into two geometric sums. -/
theorem frobeniusPairExpSum_eq_mul (c d : ℕ) (α : ℝ) :
    frobeniusPairExpSum c d α =
      (∑ x ∈ Finset.Icc 0 d, CircleMethod.stdExp ((x : ℝ) * ((c : ℝ) * α))) *
        (∑ y ∈ Finset.Icc 0 c, CircleMethod.stdExp ((y : ℝ) * ((d : ℝ) * α))) := by
  rw [frobeniusPairExpSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← CircleMethod.stdExp_add]
  congr 1
  push_cast
  ring

/-- $1$-periodicity of `Papers.arxiv_2309_09796.frobeniusPairExpSum`. -/
theorem frobeniusPairExpSum_periodic (c d : ℕ) :
    Function.Periodic (frobeniusPairExpSum c d) 1 := by
  intro α
  rw [frobeniusPairExpSum_def, frobeniusPairExpSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : ((c * x + d * y : ℕ) : ℝ) * (α + 1) =
      ((c * x + d * y : ℕ) : ℝ) * α + ((c * x + d * y : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, CircleMethod.stdExp_add_intCast]

/-- Continuity of `Papers.arxiv_2309_09796.frobeniusPairExpSum`. -/
@[fun_prop]
theorem continuous_frobeniusPairExpSum (c d : ℕ) :
    Continuous (frobeniusPairExpSum c d) := by
  rw [show frobeniusPairExpSum c d = fun α ↦
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α) from
    funext (frobeniusPairExpSum_def c d)]
  fun_prop

/-- Trivial bound $\|h(\alpha)\| \le (d + 1)(c + 1)$. -/
theorem norm_frobeniusPairExpSum_le (c d : ℕ) (α : ℝ) :
    ‖frobeniusPairExpSum c d α‖ ≤ ((d : ℝ) + 1) * ((c : ℝ) + 1) := by
  rw [frobeniusPairExpSum_def]
  calc ‖∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α)‖
      ≤ ∑ x ∈ Finset.Icc 0 d, ‖∑ y ∈ Finset.Icc 0 c,
          CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Finset.Icc 0 d, ∑ _y ∈ Finset.Icc 0 c, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        calc ‖∑ y ∈ Finset.Icc 0 c,
                CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α)‖
            ≤ ∑ y ∈ Finset.Icc 0 c,
                ‖CircleMethod.stdExp (((c * x + d * y : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
          _ = ∑ _y ∈ Finset.Icc 0 c, (1 : ℝ) := by simp
    _ = ((d : ℝ) + 1) * ((c : ℝ) + 1) := by
        simp [Nat.card_Icc]
        ring

private lemma norm_sum_Icc_zero_stdExp_le {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    ‖∑ x ∈ Finset.Icc 0 N, CircleMethod.stdExp ((x : ℝ) * β)‖ ≤ 2 * Real.expSumCap N β := by
  have hbij : ∑ x ∈ Finset.Icc 0 N, CircleMethod.stdExp ((x : ℝ) * β) =
      ∑ k ∈ Finset.Ioc (-1 : ℤ) (N : ℤ), CircleMethod.stdExp ((k : ℝ) * β) := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Ioc]
      omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro _ _; simp
  rw [hbij]
  have h1 := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := -1) (B := N) (by omega) β
  have hcast : (((N : ℤ) - (-1 : ℤ) : ℤ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h1
  refine h1.trans ?_
  have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  by_cases h0 : Real.distInt β = 0
  · simp [Real.expSumCap_of_distInt_eq_zero h0, hle]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    rw [Real.expSumCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos]
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine min_le_min hle ?_
    have hinv_nn : 0 ≤ (Real.distInt β)⁻¹ := (inv_pos.mpr hpos).le
    linarith

/-- Geometric-progression cap bound
$\|h(-\alpha)\| \le 4\,\kappa(d, c\alpha)\,\kappa(c, d\alpha)$ for $c, d \ge 1$. -/
theorem norm_frobeniusPairExpSum_neg_le_cap {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (α : ℝ) :
    ‖frobeniusPairExpSum c d (-α)‖ ≤
      4 * Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α) := by
  rw [frobeniusPairExpSum_eq_mul, norm_mul]
  have h1 := norm_sum_Icc_zero_stdExp_le hd (-((c : ℝ) * α))
  have h2 := norm_sum_Icc_zero_stdExp_le hc (-((d : ℝ) * α))
  rw [Real.expSumCap_neg_right] at h1 h2
  have h1' : ‖∑ x ∈ Finset.Icc 0 d, CircleMethod.stdExp ((x : ℝ) * ((c : ℝ) * -α))‖ ≤
      2 * Real.expSumCap d ((c : ℝ) * α) := by
    simpa [mul_neg] using h1
  have h2' : ‖∑ y ∈ Finset.Icc 0 c, CircleMethod.stdExp ((y : ℝ) * ((d : ℝ) * -α))‖ ≤
      2 * Real.expSumCap c ((d : ℝ) * α) := by
    simpa [mul_neg] using h2
  have hcap1 : 0 ≤ Real.expSumCap d ((c : ℝ) * α) := Real.expSumCap_nonneg (by positivity) _
  have hcap2 : 0 ≤ Real.expSumCap c ((d : ℝ) * α) := Real.expSumCap_nonneg (by positivity) _
  calc ‖∑ x ∈ Finset.Icc 0 d, CircleMethod.stdExp ((x : ℝ) * ((c : ℝ) * -α))‖ *
        ‖∑ y ∈ Finset.Icc 0 c, CircleMethod.stdExp ((y : ℝ) * ((d : ℝ) * -α))‖
      ≤ (2 * Real.expSumCap d ((c : ℝ) * α)) * (2 * Real.expSumCap c ((d : ℝ) * α)) :=
        mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
    _ = 4 * Real.expSumCap d ((c : ℝ) * α) * Real.expSumCap c ((d : ℝ) * α) := by ring

/-- Individual major arc $\mathfrak{M}(q, a; Q) = [a/q - Q/(qg),\, a/q + Q/(qg)]$. -/
noncomputable def majorArcInterval (c d Q q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - (Q : ℝ) / ((q : ℝ) * frobeniusBound c d))
    ((a : ℝ) / q + (Q : ℝ) / ((q : ℝ) * frobeniusBound c d))

/-- Definitional equality for `Papers.arxiv_2309_09796.majorArcInterval`. -/
theorem majorArcInterval_def (c d Q q a : ℕ) :
    majorArcInterval c d Q q a =
      Set.Icc ((a : ℝ) / q - (Q : ℝ) / ((q : ℝ) * frobeniusBound c d))
        ((a : ℝ) / q + (Q : ℝ) / ((q : ℝ) * frobeniusBound c d)) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2309_09796.majorArcInterval`. -/
@[simp, grind =]
theorem mem_majorArcInterval_iff {c d Q q a : ℕ} {α : ℝ} :
    α ∈ majorArcInterval c d Q q a ↔
      |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * frobeniusBound c d) := by
  rw [majorArcInterval_def, Set.mem_Icc, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Measurability of `Papers.arxiv_2309_09796.majorArcInterval`. -/
theorem measurableSet_majorArcInterval (c d Q q a : ℕ) :
    MeasurableSet (majorArcInterval c d Q q a) :=
  measurableSet_Icc

/-- Finite set of reduced Farey pairs $(q, a)$ with $1 \le q \le Q$, $1 \le a \le q$, and
$\gcd(a, q) = 1$. -/
def majorArcPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q).biUnion fun q ↦
    ((Finset.Icc 1 q).filter (Nat.Coprime · q)).image (q, ·)

/-- Membership characterization for `Papers.arxiv_2309_09796.majorArcPairs`. -/
@[simp, grind =]
theorem mem_majorArcPairs_iff {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ majorArcPairs Q ↔
      1 ≤ p.1 ∧ p.1 ≤ Q ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1 := by
  simp only [majorArcPairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨⟨ha1, haq⟩, hcop⟩, rfl⟩
    exact ⟨hq1, hqQ, ha1, haq, hcop⟩
  · rintro ⟨hp1, hpQ, hp2, hp21, hcop⟩
    exact ⟨p.1, ⟨hp1, hpQ⟩, p.2, ⟨⟨hp2, hp21⟩, hcop⟩, rfl⟩

/-- Major arcs $\mathfrak{M}(Q) = \bigcup_{1 \le q \le Q} \bigcup_{1 \le a \le q,\, (a,q)=1}
\{\alpha : |\alpha - a/q| \le Q / (qg)\}$. -/
noncomputable def majorArcs (c d Q : ℕ) : Set ℝ :=
  ⋃ p ∈ majorArcPairs Q, majorArcInterval c d Q p.1 p.2

/-- Definitional equality for `Papers.arxiv_2309_09796.majorArcs`. -/
theorem majorArcs_def (c d Q : ℕ) :
    majorArcs c d Q = ⋃ p ∈ majorArcPairs Q, majorArcInterval c d Q p.1 p.2 :=
  rfl

/-- Membership characterization for `Papers.arxiv_2309_09796.majorArcs`. -/
@[simp, grind =]
theorem mem_majorArcs_iff {c d Q : ℕ} {α : ℝ} :
    α ∈ majorArcs c d Q ↔
      ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.Icc 1 q,
        Nat.Coprime a q ∧ α ∈ majorArcInterval c d Q q a := by
  simp only [majorArcs_def, Set.mem_iUnion, mem_majorArcPairs_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨q, a⟩, ⟨hq1, hqQ, ha1, haq, hcop⟩, hα⟩
    exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨ha1, haq⟩, hcop, hα⟩
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨ha1, haq⟩, hcop, hα⟩
    exact ⟨(q, a), ⟨hq1, hqQ, ha1, haq, hcop⟩, hα⟩

/-- Measurability of `Papers.arxiv_2309_09796.majorArcs`. -/
theorem measurableSet_majorArcs (c d Q : ℕ) : MeasurableSet (majorArcs c d Q) :=
  Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_majorArcInterval c d Q p.1 p.2

/-- Shifted unit interval $[(Q + 1)/g,\, 1 + (Q + 1)/g]$. -/
noncomputable def shiftedUnitInterval (c d Q : ℕ) : Set ℝ :=
  Set.Icc (((Q : ℝ) + 1) / frobeniusBound c d) (1 + ((Q : ℝ) + 1) / frobeniusBound c d)

/-- Minor arcs $\mathfrak{m}(Q) = [(Q + 1)/g,\, 1 + (Q + 1)/g] \setminus \mathfrak{M}(Q)$. -/
noncomputable def minorArcs (c d Q : ℕ) : Set ℝ :=
  shiftedUnitInterval c d Q \ majorArcs c d Q

/-- Definitional equality for `Papers.arxiv_2309_09796.minorArcs`. -/
theorem minorArcs_def (c d Q : ℕ) :
    minorArcs c d Q = shiftedUnitInterval c d Q \ majorArcs c d Q :=
  rfl

/-- Membership characterization for `Papers.arxiv_2309_09796.minorArcs`. -/
@[simp, grind =]
theorem mem_minorArcs_iff {c d Q : ℕ} {α : ℝ} :
    α ∈ minorArcs c d Q ↔ α ∈ shiftedUnitInterval c d Q ∧ α ∉ majorArcs c d Q :=
  Iff.rfl

/-- Measurability of `Papers.arxiv_2309_09796.minorArcs`. -/
theorem measurableSet_minorArcs (c d Q : ℕ) : MeasurableSet (minorArcs c d Q) :=
  measurableSet_Icc.diff (measurableSet_majorArcs c d Q)

/-- Minor arcs lie inside the shifted unit interval. -/
theorem minorArcs_subset_shiftedUnitInterval (c d Q : ℕ) :
    minorArcs c d Q ⊆ shiftedUnitInterval c d Q :=
  Set.sdiff_subset

/-- Major and minor arcs are disjoint. -/
theorem disjoint_majorArcs_minorArcs (c d Q : ℕ) :
    Disjoint (majorArcs c d Q) (minorArcs c d Q) :=
  disjoint_sdiff_self_right

/-- Under $1 \le Q < (g/2)^{1/3}$, we necessarily have $3 \le g$. -/
theorem three_le_frobeniusBound_of_Q_lt {c d Q : ℕ} (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    3 ≤ frobeniusBound c d := by
  have h1 : (1 : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ) :=
    lt_of_le_of_lt (by exact_mod_cast hQ) hQlt
  have hgt2 : (2 : ℝ) < frobeniusBound c d := by
    by_contra hle
    have hle' : (frobeniusBound c d : ℝ) / 2 ≤ 1 := by linarith
    have hrpow : ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) hle' (by positivity)
    linarith
  have hnat : 2 < frobeniusBound c d := by exact_mod_cast hgt2
  omega

/-- Algebraic consequence $2 Q^3 < g$ of $Q < (g/2)^{1/3}$. -/
theorem two_mul_cube_lt_frobeniusBound {c d Q : ℕ}
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    2 * Q ^ 3 < frobeniusBound c d := by
  have hg_nn : 0 ≤ (frobeniusBound c d : ℝ) / 2 := by positivity
  have hpow : (Q : ℝ) ^ 3 < ((frobeniusBound c d : ℝ) / 2) := by
    have hcube := pow_lt_pow_left₀ hQlt (Nat.cast_nonneg Q) (by norm_num : 3 ≠ 0)
    have hrw : (((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
        (frobeniusBound c d : ℝ) / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg_nn]
      norm_num
    linarith
  have hR : (2 * Q ^ 3 : ℝ) < frobeniusBound c d := by linarith
  exact_mod_cast hR

/-- Pairwise disjointness of individual major arcs for $Q < (g/2)^{1/3}$ and $g > 0$. -/
theorem disjoint_majorArcInterval {c d Q : ℕ} (hg : 0 < frobeniusBound c d) (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    (majorArcPairs Q : Set (ℕ × ℕ)).Pairwise
      (Function.onFun Disjoint fun p ↦ majorArcInterval c d Q p.1 p.2) := by
  intro p hp p' hp' hne
  rw [Finset.mem_coe, mem_majorArcPairs_iff] at hp hp'
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro α hα hα'
  rw [mem_majorArcInterval_iff] at hα hα'
  have hg_pos : (0 : ℝ) < frobeniusBound c d := Nat.cast_pos.mpr hg
  have hq_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.1
  have hq'_pos : (0 : ℝ) < p'.1 := Nat.cast_pos.mpr hp'.1
  have hdiff_ne : (p.2 : ℝ) / p.1 ≠ (p'.2 : ℝ) / p'.1 := by
    intro heq
    have hmul : p.2 * p'.1 = p'.2 * p.1 := by
      have h1 : (p.2 : ℝ) * p'.1 = (p'.2 : ℝ) * p.1 := by
        rw [div_eq_div_iff hq_pos.ne' hq'_pos.ne'] at heq
        exact heq
      exact_mod_cast h1
    have hq_dvd : p.1 ∣ p'.1 := hp.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨p'.2, by linarith⟩
    have hq'_dvd : p'.1 ∣ p.1 := hp'.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨p.2, by linarith⟩
    have hqq' : p.1 = p'.1 := Nat.dvd_antisymm hq_dvd hq'_dvd
    have haa' : p.2 = p'.2 := by
      rw [hqq'] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp'.1 hmul
    exact hne (Prod.ext hqq' haa')
  have hnum_ge : (1 : ℝ) ≤ |((p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1 : ℝ)| := by
    have hneZ : (p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1 ≠ 0 := by
      intro h0
      apply hdiff_ne
      rw [div_eq_div_iff hq_pos.ne' hq'_pos.ne']
      have h0R : (p.2 : ℝ) * p'.1 - (p'.2 : ℝ) * p.1 = 0 := by exact_mod_cast h0
      linarith
    have hZ : (1 : ℝ) ≤ (|((p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1)| : ℝ) := by
      exact_mod_cast Int.one_le_abs hneZ
    push_cast at hZ
    exact hZ
  have hsep : 1 / ((Q : ℝ) ^ 2) ≤ |(p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1| := by
    have hqq'_le : (p.1 : ℝ) * p'.1 ≤ (Q : ℝ) ^ 2 := by
      have h1 : (p.1 : ℝ) ≤ Q := by exact_mod_cast hp.2.1
      have h2 : (p'.1 : ℝ) ≤ Q := by exact_mod_cast hp'.2.1
      nlinarith
    have hfrac : (p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1 =
        (((p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1 : ℤ) : ℝ) / ((p.1 : ℝ) * p'.1) := by
      field_simp
      push_cast
      ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hq_pos hq'_pos)]
    push_cast
    exact (one_div_le_one_div_of_le (mul_pos hq_pos hq'_pos) hqq'_le).trans
      (div_le_div_of_nonneg_right hnum_ge (mul_pos hq_pos hq'_pos).le)
  have htri : |(p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1| ≤
      2 * (Q : ℝ) / frobeniusBound c d := by
    have h1 : (Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d) ≤ (Q : ℝ) / frobeniusBound c d :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hg_pos
        (le_mul_of_one_le_left hg_pos.le (by exact_mod_cast hp.1))
    have h2 : (Q : ℝ) / ((p'.1 : ℝ) * frobeniusBound c d) ≤ (Q : ℝ) / frobeniusBound c d :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hg_pos
        (le_mul_of_one_le_left hg_pos.le (by exact_mod_cast hp'.1))
    have hsub : |(p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1| ≤
        |α - (p.2 : ℝ) / p.1| + |α - (p'.2 : ℝ) / p'.1| := by
      rw [show (p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1 =
          -(α - (p.2 : ℝ) / p.1) + (α - (p'.2 : ℝ) / p'.1) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hadd : (Q : ℝ) / frobeniusBound c d + (Q : ℝ) / frobeniusBound c d =
        2 * (Q : ℝ) / frobeniusBound c d := by ring
    linarith
  have hcube : 2 * Q ^ 3 < frobeniusBound c d := two_mul_cube_lt_frobeniusBound hQlt
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hcontra : (frobeniusBound c d : ℝ) ≤ 2 * (Q : ℝ) ^ 3 := by
    have hle := hsep.trans htri
    rw [div_le_div_iff₀ (pow_pos hQ_pos 2) hg_pos] at hle
    nlinarith
  have hR : (2 * Q ^ 3 : ℝ) < frobeniusBound c d := by exact_mod_cast hcube
  linarith

/-- Inclusion of `Papers.arxiv_2309_09796.majorArcs c d Q` into
`Papers.arxiv_2309_09796.shiftedUnitInterval c d Q` when $1 \le Q < (g/2)^{1/3}$. -/
theorem majorArcs_subset_shiftedUnitInterval {c d Q : ℕ} (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    majorArcs c d Q ⊆ shiftedUnitInterval c d Q := by
  have hg3 : 3 ≤ frobeniusBound c d := three_le_frobeniusBound_of_Q_lt hQ hQlt
  have hcube : 2 * Q ^ 3 < frobeniusBound c d := two_mul_cube_lt_frobeniusBound hQlt
  have hg_pos : (0 : ℝ) < frobeniusBound c d := by positivity
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQQ2 : Q * (Q + 2) ≤ frobeniusBound c d := by
    rcases eq_or_lt_of_le hQ with rfl | hQ2
    · omega
    · have h2Q : 2 ≤ Q := hQ2
      have h1 : Q * (Q + 2) ≤ 2 * Q ^ 3 := by
        have hQsq : Q + 2 ≤ 2 * Q * Q := by nlinarith
        nlinarith
      omega
  intro α hα
  rw [mem_majorArcs_iff] at hα
  rcases hα with ⟨q, hq, a, ha, _, hmem⟩
  rw [Finset.mem_Icc] at hq ha
  rw [mem_majorArcInterval_iff, abs_sub_le_iff] at hmem
  rw [shiftedUnitInterval, Set.mem_Icc]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
  have hq_le_Q : (q : ℝ) ≤ Q := by exact_mod_cast hq.2
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have haq : (a : ℝ) ≤ q := by exact_mod_cast ha.2
  constructor
  · have hleft1 : ((Q : ℝ) + 1) / frobeniusBound c d + (Q : ℝ) / (q * frobeniusBound c d) ≤
        (1 : ℝ) / q := by
      have hQ_sq : (Q : ℝ) * (Q + 2) ≤ frobeniusBound c d := by exact_mod_cast hQQ2
      have hq_sub : ((Q : ℝ) + 1) * q + Q ≤ Q * (Q + 2) := by nlinarith
      have hcomb : ((Q : ℝ) + 1) / frobeniusBound c d + (Q : ℝ) / (q * frobeniusBound c d) =
          (((Q : ℝ) + 1) * q + Q) / (q * frobeniusBound c d) := by
        field_simp
      rw [hcomb, div_le_div_iff₀ (mul_pos hq_pos hg_pos) hq_pos]
      nlinarith [mul_le_mul_of_nonneg_left (hq_sub.trans hQ_sq) hq_pos.le]
    have hleft2 : (1 : ℝ) / q ≤ (a : ℝ) / q := div_le_div_of_nonneg_right ha1 hq_pos.le
    linarith [hmem.2]
  · have hright1 : (a : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr haq
    have hright2 : (Q : ℝ) / ((q : ℝ) * frobeniusBound c d) ≤
        ((Q : ℝ) + 1) / frobeniusBound c d := by
      have h1 : (Q : ℝ) / (q * frobeniusBound c d) ≤ (Q : ℝ) / frobeniusBound c d :=
        div_le_div_of_nonneg_left hQ_pos.le hg_pos
          (le_mul_of_one_le_left hg_pos.le (by exact_mod_cast hq.1))
      have h2 : (Q : ℝ) / frobeniusBound c d ≤ ((Q : ℝ) + 1) / frobeniusBound c d :=
        div_le_div_of_nonneg_right (by linarith) hg_pos.le
      exact h1.trans h2
    linarith [hmem.1]

/-- Orthogonality of $e(m\alpha)$ over $[0, 1]$ for $m \in \mathbb{Z}$. -/
theorem integral_zero_one_stdExp_intCast (m : ℤ) :
    ∫ α in (0 : ℝ)..1, CircleMethod.stdExp ((m : ℝ) * α) = if m = 0 then (1 : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hcoeff : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    let F : ℝ → ℂ := fun α ↦
      (2 * Real.pi * Complex.I * (m : ℂ))⁻¹ * CircleMethod.stdExp ((m : ℝ) * α)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (CircleMethod.stdExp ((m : ℝ) * α)) α := by
      intro α _
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (m : ℝ)
      have hcomp := (CircleMethod.hasDerivAt_stdExp ((m : ℝ) * α)).scomp α hlin
      have hF := hcomp.const_mul (2 * Real.pi * Complex.I * (m : ℂ))⁻¹
      refine hF.congr_deriv ?_
      change (2 * Real.pi * Complex.I * (m : ℂ))⁻¹ *
          ((m : ℝ) • (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp ((m : ℝ) * α))) =
        CircleMethod.stdExp ((m : ℝ) * α)
      rw [Complex.real_smul]
      have heq : ((m : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
          CircleMethod.stdExp ((m : ℝ) * α)) =
          (2 * Real.pi * Complex.I * (m : ℂ)) * CircleMethod.stdExp ((m : ℝ) * α) := by
        push_cast; ring
      rw [heq, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
    have hint : IntervalIntegrable (fun α ↦ CircleMethod.stdExp ((m : ℝ) * α)) volume 0 1 := by
      have hcont : Continuous (fun α : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * α)) := by
        have : (fun α : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * α)) =
            CircleMethod.stdExp ∘ fun α : ℝ ↦ (m : ℝ) * α := rfl
        rw [this]
        exact CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hF1 : F 1 = F 0 := by
      simp only [F, mul_one, mul_zero, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero]
    rw [hF1, sub_self]

/-- **Orthogonality representation** (, first equality):
$\psi_{c,d} = \int_0^1 f(\alpha)\,h(-\alpha)\,d\alpha$ for coprime $c, d > 0$. -/
theorem vonMangoldtRepSum_eq_integral_zero_one {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    (vonMangoldtRepSum c d : ℂ) =
      ∫ α in (0 : ℝ)..1, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α) := by
  have hint_prod : ∀ n ∈ Finset.Icc 0 (frobeniusBound c d),
      ∀ x ∈ Finset.Icc 0 d, ∀ y ∈ Finset.Icc 0 c,
      IntervalIntegrable
        (fun α : ℝ ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α)) volume 0 1 := by
    intro n _ x _ y _
    have hcont : Continuous (fun α : ℝ ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α)) := by
      refine continuous_const.mul
        (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable 0 1
  have hexpand : (fun α : ℝ ↦ frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) =
      fun α : ℝ ↦ ∑ n ∈ Finset.Icc 0 (frobeniusBound c d), ∑ x ∈ Finset.Icc 0 d,
        ∑ y ∈ Finset.Icc 0 c, (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α) := by
    ext α
    rw [frobeniusPrimeExpSum_def, frobeniusPairExpSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_assoc, ← CircleMethod.stdExp_add]
    congr 2
    push_cast
    ring
  rw [hexpand, intervalIntegral.integral_finsetSum]
  · have hsum_split : ∀ n ∈ Finset.Icc 0 (frobeniusBound c d),
        (∫ α in (0 : ℝ)..1, ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α)) =
          ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
            ∫ α in (0 : ℝ)..1, (ArithmeticFunction.vonMangoldt n : ℂ) *
              CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α) := by
      intro n hn
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        intro y hy
        exact hint_prod n hn x hx y hy
      · intro x _
        exact (by fun_prop : Continuous fun α : ℝ ↦ ∑ y ∈ Finset.Icc 0 c,
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α)
          ).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hsum_split]
    have hinner : ∀ n ∈ Finset.Icc 0 (frobeniusBound c d),
        ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          ∫ α in (0 : ℝ)..1, (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α) =
        if n ∈ repFinset c d then (ArithmeticFunction.vonMangoldt n : ℂ) else 0 := by
      intro n hn
      have hterm : ∀ x ∈ Finset.Icc 0 d, ∀ y ∈ Finset.Icc 0 c,
          ∫ α in (0 : ℝ)..1, (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α) =
          if c * x + d * y = n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0 := by
        intro x _ y _
        rw [intervalIntegral.integral_const_mul,
          integral_zero_one_stdExp_intCast ((n : ℤ) - (c * x + d * y : ℕ))]
        by_cases hxy : c * x + d * y = n
        · simp only [hxy, sub_self, ↓reduceIte, mul_one]
        · have hz : (n : ℤ) - (c * x + d * y : ℕ) ≠ 0 := by omega
          simp only [hz, ↓reduceIte, hxy, mul_zero]
      have hsum_eq : ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
          ∫ α in (0 : ℝ)..1, (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α) =
          ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
            if c * x + d * y = n then (ArithmeticFunction.vonMangoldt n : ℂ) else 0 :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
      rw [hsum_eq]
      by_cases hmem : n ∈ repFinset c d
      · simp only [hmem, ↓reduceIte]
        have hn_le : n ≤ frobeniusBound c d := ((mem_repFinset_iff hc hd).mp hmem).1
        obtain ⟨x₀, y₀, hxy₀⟩ := ((mem_repFinset_iff hc hd).mp hmem).2
        have hbd := rep_bounds_of_le_frobeniusBound hc hd hn_le hxy₀
        have hx₀_mem : x₀ ∈ Finset.Icc 0 d := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbd.1.le⟩
        have hy₀_mem : y₀ ∈ Finset.Icc 0 c := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbd.2.le⟩
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single y₀]
          · simp [hxy₀]
          · intro y _ hyne
            have hne : c * x₀ + d * y ≠ n := by
              intro heq
              have hlt : n < c * d := by
                have hmul : 1 ≤ c * d := Nat.mul_pos hc hd
                rw [frobeniusBound_def] at hn_le
                omega
              exact hyne (unique_rep_of_lt_mul hcop hlt heq hxy₀).2
            simp [hne]
          · intro hy0; exact absurd hy₀_mem hy0
        · intro x _ hxne
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hne : c * x + d * y ≠ n := by
            intro heq
            have hlt : n < c * d := by
              have hmul : 1 ≤ c * d := Nat.mul_pos hc hd
              rw [frobeniusBound_def] at hn_le
              omega
            exact hxne (unique_rep_of_lt_mul hcop hlt heq hxy₀).1
          simp [hne]
        · intro hx0; exact absurd hx₀_mem hx0
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : c * x + d * y ≠ n := by
          intro heq
          apply hmem
          exact (mem_repFinset_iff hc hd).mpr ⟨(Finset.mem_Icc.mp hn).2, x, y, heq⟩
        simp [hne]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, vonMangoldtRepSum_def,
      Complex.ofReal_sum]
    have hs_eq : (Finset.Icc 0 (frobeniusBound c d)).filter (· ∈ repFinset c d) =
        repFinset c d := by
      ext n
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.zero_le n, ((mem_repFinset_iff hc hd).mp h).1⟩, h⟩⟩
    rw [hs_eq]
  · intro n _
    exact (by fun_prop : Continuous fun α : ℝ ↦ ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * α)).intervalIntegrable
      0 1

/-- **Major/minor arc splitting** (, second equality):
$\psi_{c,d} = \int_{\mathfrak{M}(Q)} f(\alpha)\,h(-\alpha)\,d\alpha +
\int_{\mathfrak{m}(Q)} f(\alpha)\,h(-\alpha)\,d\alpha$
for $1 < c < d$, $\gcd(c, d) = 1$, and $1 \le Q < (g/2)^{1/3}$. -/
theorem vonMangoldtRepSum_eq_major_add_minor {c d Q : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    (vonMangoldtRepSum c d : ℂ) =
      (∫ α in majorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) +
      (∫ α in minorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) := by
  let F : ℝ → ℂ := fun α ↦ frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)
  have hF_per : Function.Periodic F 1 := by
    intro α
    simp only [F, show -(α + 1) = -α - 1 by ring]
    rw [frobeniusPrimeExpSum_periodic c d α]
    have hper : frobeniusPairExpSum c d (-α - 1) = frobeniusPairExpSum c d (-α) := by
      have h1 := (frobeniusPairExpSum_periodic c d (-α - 1)).symm
      simpa [sub_add_cancel] using h1
    rw [hper]
  have hF_cont : Continuous F :=
    (continuous_frobeniusPrimeExpSum c d).mul
      ((continuous_frobeniusPairExpSum c d).comp continuous_neg)
  let a₀ : ℝ := ((Q : ℝ) + 1) / frobeniusBound c d
  have hshift : ∫ α in (0 : ℝ)..1, F α = ∫ α in a₀..(a₀ + 1), F α := by
    have h := hF_per.intervalIntegral_add_eq 0 a₀
    rwa [zero_add] at h
  have hle : a₀ ≤ a₀ + 1 := by linarith
  have hIcc : ∫ α in a₀..(a₀ + 1), F α = ∫ α in shiftedUnitInterval c d Q, F α := by
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [shiftedUnitInterval, add_comm 1 a₀]
  have hint_unit : IntegrableOn F (shiftedUnitInterval c d Q) :=
    hF_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hsplit := MeasureTheory.integral_inter_add_sdiff
    (t := majorArcs c d Q) (measurableSet_majorArcs c d Q) hint_unit
  have hinter : shiftedUnitInterval c d Q ∩ majorArcs c d Q = majorArcs c d Q :=
    Set.inter_eq_right.mpr (majorArcs_subset_shiftedUnitInterval hQ hQlt)
  rw [hinter] at hsplit
  rw [vonMangoldtRepSum_eq_integral_zero_one (by omega) (by omega) hcop, hshift, hIcc, ← hsplit]
  rfl

/-- **Major-arc integral decomposition**:
$\int_{\mathfrak{M}(Q)} f(\alpha)\,h(-\alpha)\,d\alpha =
\sum_{1 \le q \le Q} \sum_{\substack{1 \le a \le q \\ (a, q) = 1}}
\int_{|\theta| \le \frac{Q}{qg}} f\!\left(\frac{a}{q} + \theta\right)
h\!\left(-\frac{a}{q} - \theta\right)\,d\theta$. -/
theorem integral_majorArcs_eq_sum {c d Q : ℕ} (hc : 1 < c) (hcd : c < d) (hQ : 1 ≤ Q)
    (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ)) :
    (∫ α in majorArcs c d Q, frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ θ in (-(Q : ℝ) / ((q : ℝ) * frobeniusBound c d))..
            ((Q : ℝ) / ((q : ℝ) * frobeniusBound c d)),
          frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
            frobeniusPairExpSum c d (-((a : ℝ) / q) - θ) := by
  let F : ℝ → ℂ := fun α ↦ frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)
  have hF_cont : Continuous F :=
    (continuous_frobeniusPrimeExpSum c d).mul
      ((continuous_frobeniusPairExpSum c d).comp continuous_neg)
  have hg_pos : 0 < frobeniusBound c d := frobeniusBound_pos hc hcd
  have hdisj := disjoint_majorArcInterval hg_pos hQ hQlt
  have hbi : ∫ α in majorArcs c d Q, F α =
      ∑ p ∈ majorArcPairs Q, ∫ α in majorArcInterval c d Q p.1 p.2, F α :=
    MeasureTheory.integral_biUnion_finset (majorArcPairs Q)
      (fun p _ ↦ measurableSet_majorArcInterval c d Q p.1 p.2)
      hdisj
      (fun p _ ↦ hF_cont.continuousOn.integrableOn_compact isCompact_Icc)
  have hpair_int : ∀ p ∈ majorArcPairs Q,
      (∫ α in majorArcInterval c d Q p.1 p.2, F α) =
        ∫ θ in (-(Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d))..
            ((Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d)),
          F ((p.2 : ℝ) / p.1 + θ) := by
    intro p _
    have hle : (p.2 : ℝ) / p.1 - (Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d) ≤
        (p.2 : ℝ) / p.1 + (Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d) := by
      have hrad_nn : 0 ≤ (Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d) := by positivity
      linarith
    rw [majorArcInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle,
      sub_eq_add_neg ((p.2 : ℝ) / p.1), ← neg_div]
    have hcomp := intervalIntegral.integral_comp_add_left F ((p.2 : ℝ) / p.1)
      (a := -(Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d))
      (b := (Q : ℝ) / ((p.1 : ℝ) * frobeniusBound c d))
    exact hcomp.symm
  rw [hbi, Finset.sum_congr rfl hpair_int, majorArcPairs, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [F, neg_add_rev, sub_eq_add_neg, add_comm (-θ)]
    · intro a₁ _ a₂ _ heq
      exact (Prod.mk.inj heq).2
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨a₁, _, rfl⟩
    rcases hp₂ with ⟨a₂, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

/-! ### 4. Concrete Intended-Domain Sanity Check (`(c, d) = (5, 7)`) -/

/-- Concrete intended-domain check: for $(c, d) = (5, 7)$, $g_{5,7} = 23$ and exactly $12$
integers in $[0, 23]$ are representable as $5x + 7y$. -/
theorem two_mul_card_repFinset_five_seven :
    frobeniusBound 5 7 = 23 ∧ 2 * (repFinset 5 7).card = 24 := by
  have h1 := two_mul_card_repFinset (c := 5) (d := 7) (by decide) (by decide) (by decide)
  refine ⟨rfl, ?_⟩
  simpa [frobeniusBound] using h1

/-- Concrete intended-domain check: for $(c, d) = (5, 7)$, the representable primes $\le 23$ are
$\{5, 7, 17, 19\}$, so $\pi_{5,7} = 4$. -/
theorem primeRepCount_five_seven : primeRepCount 5 7 = 4 := by
  decide

end Papers.arxiv_2309_09796
