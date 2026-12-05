module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiraku Kawanoue, "On a conjecture of
   Feigin, Wang and Yoshinaga", arXiv:2311.09045, https://arxiv.org/abs/2311.09045. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Core Polynomials, Falling Factorials, and Derivations for Conjecture 5.5 of [FWY]

This module establishes the core definitions and structural identities from Kawanoue's note
`arXiv:2311.09045`: the falling factorial `descPoch`, the rational coefficients `coeffC`,
the bivariate polynomials `fPoly` and `fTilde`, the candidate logarithmic derivations `etaTilde`,
the explicit summands `termF` and tail sums `partialS`, the expansion `2 * fTilde = partialS 0`,
parity properties of `fTilde`, and basic divisibility along `(x + m)_{2m+1}`.

## Main declarations

* `Papers.arxiv_2311_09045.descPoch`: descending Pochhammer / falling factorial `(a)_n` via
  `_root_.descPochhammer`.
* `Papers.arxiv_2311_09045.swapXY`: variable-swapping `ℚ`-algebra automorphism `x ↔ y` on
  `MvPolynomial (Fin 2) ℚ`.
* `Papers.arxiv_2311_09045.coeffC`: the expansion coefficients $c_{m,i,k} \in \mathbb{Q}$.
* `Papers.arxiv_2311_09045.fPoly`: the polynomial $f_i^m(x, y) \in \mathbb{Q}[x, y]$.
* `Papers.arxiv_2311_09045.fTilde`: the deformed polynomial $\widetilde{f_i^m}(x, y)$.
* `Papers.arxiv_2311_09045.etaTilde`: the derivation
  $\widetilde{\eta_i^m} = \widetilde{f_i^m}(x, y) \partial_x + \widetilde{f_i^m}(y, x) \partial_y$.
* `Papers.arxiv_2311_09045.termF`, `Papers.arxiv_2311_09045.partialS`: explicit expansion
  terms $F_{i,m,u}$ and tail sums $S_{i,m,l}$, with `two_mul_fTilde_eq_partialS_zero`.
* `Papers.arxiv_2311_09045.fTilde_neg_X`, `Papers.arxiv_2311_09045.fTilde_neg_Y`: oddness in
  `x` and evenness in `y`.

## Source correspondence

* `main.tex` (`arXiv:2311.09045`):
  - Lines 45–66: `fPoly`, `coeffC`, `fTilde`, `descPoch`, `etaTilde`.
  - Lines 98–115: `descPoch_X_add_m_dvd_fTilde`, `fTilde_neg_X`, `fTilde_neg_Y`.
  - Lines 164–190: `termF`, `partialS`, `two_mul_fTilde_eq_partialS_zero`.

## Formalization Notes

Line 108 of `main.tex` describes $\widetilde{f_i^m}(y, x)$ in prose as odd in $x$ and even in $y$
(swapping $x$ and $y$ relative to lines 111–113 and 815–816, where $\widetilde{f_i^m}(x, y)$ itself
is odd in its first argument and even in its second argument).
-/

public section

namespace Papers.arxiv_2311_09045

noncomputable section

open MvPolynomial

/-! ### Descending Pochhammer (falling factorial) API -/

section DescPoch

/-- The descending Pochhammer / falling factorial `(a)_n = a (a - 1) ⋯ (a - n + 1)` over a
ring `R`, wrapping Mathlib's `descPochhammer`. -/
def descPoch {R : Type*} [Ring R] (a : R) (n : ℕ) : R :=
  (_root_.descPochhammer R n).eval a

lemma descPoch_def {R : Type*} [Ring R] (a : R) (n : ℕ) :
    descPoch a n = (_root_.descPochhammer R n).eval a := by
  rfl

@[simp]
theorem descPoch_zero {R : Type*} [Ring R] (a : R) : descPoch a 0 = 1 := by
  simp [descPoch_def]

@[simp]
theorem descPoch_one {R : Type*} [Ring R] (a : R) : descPoch a 1 = a := by
  simp [descPoch_def]

theorem descPoch_succ_right {R : Type*} [Ring R] (a : R) (n : ℕ) :
    descPoch a (n + 1) = descPoch a n * (a - n) := by
  rw [descPoch_def, descPoch_def, _root_.descPochhammer_succ_eval]

theorem descPoch_succ_left {R : Type*} [Ring R] (a : R) (n : ℕ) :
    descPoch a (n + 1) = a * descPoch (a - 1) n := by
  rw [descPoch_def, descPoch_def]
  have h := TauCeti.descPochhammer_succ_eval_add_one (R := R) n (a - 1)
  simpa [sub_add_cancel] using h

theorem descPoch_add {R : Type*} [Ring R] (a : R) (m n : ℕ) :
    descPoch a (m + n) = descPoch a m * descPoch (a - m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, descPoch_succ_right, ih, descPoch_succ_right, Nat.cast_add, sub_add_eq_sub_sub,
      mul_assoc]

theorem descPoch_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a : R) (n : ℕ) :
    f (descPoch a n) = descPoch (f a) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [descPoch_succ_right, ih]

theorem descPoch_eq_prod_range {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    descPoch a n = ∏ j ∈ Finset.range n, (a - j) := by
  rw [descPoch_def, _root_.descPochhammer_eval_eq_prod_range]

theorem descPoch_neg {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    descPoch (-a) n = (-1) ^ n * descPoch (a + n - 1) n := by
  rw [descPoch_def, descPoch_def, _root_.descPochhammer_eval_eq_ascPochhammer,
    _root_.descPochhammer_eval_eq_ascPochhammer,
    show (-a - (n : R) + 1) = -(a + n - 1) by ring,
    _root_.ascPochhammer_eval_neg_eq_descPochhammer,
    _root_.descPochhammer_eval_eq_ascPochhammer,
    show (a + (n : R) - 1 - n + 1) = a by ring]

theorem descPoch_eq_zero_of_nat_lt {R : Type*} [Ring R] {k n : ℕ} (h : k < n) :
    descPoch (k : R) n = 0 := by
  rw [descPoch_def, _root_.descPochhammer_eval_natCast_of_lt h]

theorem descPoch_dvd_of_le {R : Type*} [CommRing R] (a : R) {m n : ℕ} (h : m ≤ n) :
    descPoch a m ∣ descPoch a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨descPoch (a - m) k, descPoch_add a m k⟩

theorem descPoch_shift_dvd {R : Type*} [CommRing R] (a : R) {k m n : ℕ} (h : k + m ≤ n) :
    descPoch (a - k) m ∣ descPoch a n := by
  have h1 : descPoch a (k + m) ∣ descPoch a n := descPoch_dvd_of_le a h
  rw [descPoch_add] at h1
  exact (dvd_mul_left (descPoch (a - k) m) (descPoch a k)).trans h1

/-- A product of consecutive shifted half-integers is nonzero in any field of characteristic `0`. -/
theorem descPoch_halfInt_ne_zero {K : Type*} [Field K] [CharZero K] (z : ℤ) (n : ℕ) :
    descPoch ((z : K) + 1 / 2) n ≠ 0 := by
  rw [descPoch_eq_prod_range, Finset.prod_ne_zero_iff]
  intro j _ hzero
  have h2 : ((2 * z + 1 - 2 * (j : ℤ) : ℤ) : K) = 0 := by
    push_cast
    linear_combination 2 * hzero
  have hZ : 2 * z + 1 - 2 * (j : ℤ) = 0 := Int.cast_eq_zero.mp h2
  omega

end DescPoch

/-! ### Variable swap and bivariate polynomial helpers -/

section SwapXY

/-- The `ℚ`-algebra automorphism of `MvPolynomial (Fin 2) ℚ` swapping `X 0` (`x`) and
`X 1` (`y`). -/
def swapXY : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma swapXY_def :
    swapXY = MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) := by
  rfl

@[simp]
theorem swapXY_X_zero : swapXY (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [swapXY_def]

@[simp]
theorem swapXY_X_one : swapXY (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [swapXY_def]

@[simp]
theorem swapXY_C (c : ℚ) : swapXY (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [swapXY_def]

@[simp]
theorem swapXY_swapXY (p : MvPolynomial (Fin 2) ℚ) : swapXY (swapXY p) = p := by
  rw [swapXY_def]
  simp only [renameEquiv_apply, rename_rename]
  have hcomp : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
    ext i
    simp
  simp [hcomp]

theorem swapXY_symm_eq : swapXY.symm = swapXY := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j
  · simp [swapXY_def]
  · simp [swapXY_def]

end SwapXY

/-! ### Paper definitions: `coeffC`, `fPoly`, `fTilde`, `etaTilde`, `termF`, `partialS` -/

section PaperDefs

/-- The rational expansion coefficients $c_{m,i,k}$ of $f_i^m(x, y)$:
$c_{m,i,k} = \frac{1}{2} \binom{m}{k} (-1)^{m-k} \frac{m!}{(2m + i - k + 1/2)_{m+1}}$. -/
def coeffC (m i k : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (m.choose k : ℚ) * (-1 : ℚ) ^ (m - k) * (m.factorial : ℚ) /
    descPoch (((2 * (m : ℤ) + i - k : ℤ) : ℚ) + 1 / 2) (m + 1)

lemma coeffC_def (m i k : ℕ) :
    coeffC m i k =
      (1 / 2 : ℚ) * (m.choose k : ℚ) * (-1 : ℚ) ^ (m - k) * (m.factorial : ℚ) /
        descPoch (((2 * (m : ℤ) + i - k : ℤ) : ℚ) + 1 / 2) (m + 1) := by
  rfl

theorem coeffC_ne_zero {m i k : ℕ} (hk : k ≤ m) : coeffC m i k ≠ 0 := by
  rw [coeffC_def]
  refine div_ne_zero ?_ (descPoch_halfInt_ne_zero _ _)
  have hch : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  positivity

theorem coeffC_m_sub {m i u : ℕ} (hu : u ≤ m) :
    coeffC m i (m - u) =
      (1 / 2 : ℚ) * (m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
        descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1) := by
  rw [coeffC_def, Nat.choose_symm hu, Nat.sub_sub_self hu]
  congr 2
  have hcast : ((2 * (m : ℤ) + i - ((m - u : ℕ) : ℤ) : ℤ) : ℚ) =
      (((m : ℤ) + i + u : ℤ) : ℚ) := by
    have h1 : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := Int.ofNat_sub hu
    rw [h1]
    push_cast
    ring
  rw [hcast]

/-- The polynomial $f_i^m(x, y) = \sum_{k=0}^m c_{m,i,k} x^{2p - 2k + 1} y^{2k}$ where
$p = 2m + i$. -/
def fPoly (i m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (coeffC m i k) *
      MvPolynomial.X (0 : Fin 2) ^ (2 * (2 * m + i) - 2 * k + 1) *
      MvPolynomial.X (1 : Fin 2) ^ (2 * k)

lemma fPoly_def (i m : ℕ) :
    fPoly i m =
      ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C (coeffC m i k) *
          MvPolynomial.X (0 : Fin 2) ^ (2 * (2 * m + i) - 2 * k + 1) *
          MvPolynomial.X (1 : Fin 2) ^ (2 * k) := by
  rfl

/-- The deformed polynomial $\widetilde{f_i^m}(x, y)$ in `MvPolynomial (Fin 2) ℚ`, obtained from
$f_i^m(x, y)$ by replacing powers with falling factorials:
$\sum_{k=0}^m c_{m,i,k} (x + p - k)_{2p - 2k + 1} (y + p - m)_k (y + m - p + k - 1)_k$
with $p = 2m + i$. -/
def fTilde (i m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  let p : ℕ := 2 * m + i
  ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (coeffC m i k) *
      descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((p - k : ℤ) : ℚ))
        (2 * p - 2 * k + 1) *
      descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((p - m : ℤ) : ℚ)) k *
      descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) - p + k - 1 : ℤ) : ℚ)) k

lemma fTilde_def (i m : ℕ) :
    fTilde i m =
      ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C (coeffC m i k) *
          descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((2 * m + i : ℕ) - k : ℤ) : ℚ))
            (2 * (2 * m + i) - 2 * k + 1) *
          descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((2 * m + i : ℕ) - m : ℤ) : ℚ))
            k *
          descPoch
            (MvPolynomial.X (1 : Fin 2) +
              MvPolynomial.C (((m : ℤ) - (2 * m + i : ℕ) + k - 1 : ℤ) : ℚ))
            k := by
  rfl

/-- The candidate logarithmic vector field
$\widetilde{\eta_i^m} = \widetilde{f_i^m}(x, y) \partial_x + \widetilde{f_i^m}(y, x) \partial_y$
as a `ℚ`-derivation of `MvPolynomial (Fin 2) ℚ`. -/
def etaTilde (i m : ℕ) : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.mkDerivation ℚ ![fTilde i m, swapXY (fTilde i m)]

lemma etaTilde_def (i m : ℕ) :
    etaTilde i m = MvPolynomial.mkDerivation ℚ ![fTilde i m, swapXY (fTilde i m)] := by
  rfl

@[simp]
theorem etaTilde_X_zero (i m : ℕ) : etaTilde i m (MvPolynomial.X 0) = fTilde i m := by
  simp [etaTilde_def]

@[simp]
theorem etaTilde_X_one (i m : ℕ) : etaTilde i m (MvPolynomial.X 1) = swapXY (fTilde i m) := by
  simp [etaTilde_def]

theorem etaTilde_apply (i m : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    etaTilde i m p =
      fTilde i m * MvPolynomial.pderiv 0 p + swapXY (fTilde i m) * MvPolynomial.pderiv 1 p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p j hp =>
    simp only [Derivation.leibniz, smul_eq_mul, hp]
    fin_cases j <;> simp <;> ring

/-- Explicit summand $F_{i,m,u} \in \mathbb{Q}[x, y]$ of $2\widetilde{f_i^m}(x, y)$:
$\binom{m}{u} \frac{(-1)^u m!}{(m + i + u + 1/2)_{m+1}} (x + m + i + u)_{2m+2i+2u+1}
(y + m + i)_{m-u} (y - i - u - 1)_{m-u}$. Defined for `i : ℤ` so recurrence formulas with
`i - 1` apply cleanly when `m + i ≥ 0`. -/
def termF (i : ℤ) (m u : ℕ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C
      ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
        descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)) *
    descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
      (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat *
    descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) (m - u) *
    descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-i - u - 1 : ℤ) : ℚ)) (m - u)

lemma termF_def (i : ℤ) (m u : ℕ) :
    termF i m u =
      MvPolynomial.C
          ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
            descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)) *
        descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
          (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat *
        descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) (m - u) *
        descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-i - u - 1 : ℤ) : ℚ)) (m - u) := by
  rfl

theorem termF_eq_zero_of_lt {i : ℤ} {m u : ℕ} (h : m < u) : termF i m u = 0 := by
  rw [termF_def, Nat.choose_eq_zero_of_lt h]
  simp

/-- Tail partial sum $S_{i,m,l} = \sum_{u=l}^m F_{i,m,u}$ (equal to $0$ when $l > m$). -/
def partialS (i : ℤ) (m l : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ u ∈ Finset.Icc l m, termF i m u

lemma partialS_def (i : ℤ) (m l : ℕ) :
    partialS i m l = ∑ u ∈ Finset.Icc l m, termF i m u := by
  rfl

@[simp]
theorem partialS_eq_zero_of_lt {i : ℤ} {m l : ℕ} (h : m < l) : partialS i m l = 0 := by
  rw [partialS_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

theorem partialS_eq_termF_add {i : ℤ} {m l : ℕ} (h : l ≤ m) :
    partialS i m l = termF i m l + partialS i m (l + 1) := by
  rw [partialS_def, partialS_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le h) (termF i m)

/-- Explicit expansion $2 \widetilde{f_i^m}(x, y) = \sum_{u=0}^m F_{i,m,u} = S_{i,m,0}$. -/
theorem two_mul_fTilde_eq_partialS_zero (i m : ℕ) :
    2 * fTilde i m = partialS (i : ℤ) m 0 := by
  rw [partialS_def, ← Finset.Ico_add_one_right_eq_Icc, Nat.Ico_zero_eq_range, fTilde_def,
    Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [Nat.add_sub_cancel]
  have heq2 : 2 * (2 * m + i) - 2 * (m - u) + 1 = 2 * m + 2 * i + 2 * u + 1 := by omega
  have hc1 : ((((2 * m + i : ℕ) : ℤ) - ((m - u : ℕ) : ℤ) : ℤ) : ℚ) =
      (((m : ℤ) + i + u : ℤ) : ℚ) := by
    have h1 : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := Int.ofNat_sub hum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h1]
    push_cast
    ring
  have hc2 : ((((2 * m + i : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℚ) = (((m : ℤ) + i : ℤ) : ℚ) := by
    push_cast
    ring
  have hc3 : (((m : ℤ) - ((2 * m + i : ℕ) : ℤ) + ((m - u : ℕ) : ℤ) - 1 : ℤ) : ℚ) =
      ((-(i : ℤ) - u - 1 : ℤ) : ℚ) := by
    have h1 : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := Int.ofNat_sub hum
    rw [h1]
    push_cast
    ring
  have hc4 : (2 * (m : ℤ) + 2 * (i : ℤ) + 2 * (u : ℤ) + 1).toNat =
      2 * (2 * m + i) - 2 * (m - u) + 1 := by
    omega
  rw [termF_def, coeffC_m_sub hum, heq2, hc1, hc2, hc3, hc4]
  set cQ : ℚ := (m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
    descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)
  have hcQ :
      (2 : MvPolynomial (Fin 2) ℚ) *
          MvPolynomial.C
            ((1 / 2 : ℚ) * (m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
              descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)) =
        MvPolynomial.C cQ := by
    rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul]
    congr 1
    simp only [cQ]
    ring
  set pX := descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
    (2 * m + 2 * i + 2 * u + 1)
  set pY1 := descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
    (m - u)
  set pY2 := descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ))
    (m - u)
  have hpX_eq :
      descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
          (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat = pX := by
    have hn : (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat =
        2 * m + 2 * i + 2 * u + 1 := by omega
    rw [hn]
  change 2 * (MvPolynomial.C _ * pX * pY1 * pY2) =
    MvPolynomial.C cQ *
      descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
        (2 * (2 * m + i) - 2 * (m - u) + 1) *
      pY1 * pY2
  rw [heq2]
  change 2 * (MvPolynomial.C _ * pX * pY1 * pY2) = MvPolynomial.C cQ * pX * pY1 * pY2
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hcQ]

/-! ### Parity and divisibility of `fTilde` along `(x + m)_{2m+1}` -/

private theorem neg_termF_fst (i m u : ℕ) :
    MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (termF i m u) = -termF i m u := by
  let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.aeval ![-MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1]).toRingHom
  set P1 := descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
    (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat
  set P2 := descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
    (m - u)
  set P3 := descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ))
    (m - u)
  have h1 : φ P1 = -P1 := by
    rw [show P1 = descPoch (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
        (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat from rfl, descPoch_map]
    have hphi : φ (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ)) =
        -(MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ)) := by
      simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, MvPolynomial.aeval_C, algebraMap_eq]
      ring
    rw [hphi, descPoch_neg]
    have hn : (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat = 2 * m + 2 * i + 2 * u + 1 := by omega
    rw [hn]
    have hpow : (-1 : MvPolynomial (Fin 2) ℚ) ^ (2 * m + 2 * i + 2 * u + 1) = -1 := by
      rw [pow_add, pow_one]
      have hev : Even (2 * m + 2 * i + 2 * u) := ⟨m + i + u, by ring⟩
      rw [hev.neg_one_pow, one_mul]
    have harg :
        MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ) +
            ((2 * m + 2 * i + 2 * u + 1 : ℕ) : MvPolynomial (Fin 2) ℚ) - 1 =
          MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ) := by
      simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
        ← map_one (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), sub_eq_add_neg, add_assoc,
        ← map_neg, ← map_add]
      congr 2
      push_cast
      ring
    rw [hpow, harg, neg_one_mul]
  have h2 : φ P2 = P2 := by
    rw [show P2 = descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
        (m - u) from rfl, descPoch_map]
    have hphi : φ (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) =
        MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ) := by
      simp [φ]
    rw [hphi]
  have h3 : φ P3 = P3 := by
    rw [show P3 = descPoch
        (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ))
        (m - u) from rfl, descPoch_map]
    have hphi : φ (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ)) =
        MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ) := by
      simp [φ]
    rw [hphi]
  change φ (termF i m u) = -termF i m u
  rw [termF_def]
  change φ (MvPolynomial.C _ * P1 * P2 * P3) = -(MvPolynomial.C _ * P1 * P2 * P3)
  rw [map_mul, map_mul, map_mul]
  have hC : φ (MvPolynomial.C ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
      descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1))) =
      MvPolynomial.C ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
      descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)) := by
    simp [φ]
  rw [hC, h1, h2, h3]
  ring

private theorem neg_termF_snd (i m u : ℕ) (hu : u ≤ m) :
    MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (termF i m u) = termF i m u := by
  let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), -MvPolynomial.X 1]).toRingHom
  set P1 := descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
    (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat
  set P2 := descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
    (m - u)
  set P3 := descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ))
    (m - u)
  have h1 : φ P1 = P1 := by
    rw [show P1 = descPoch (MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
        (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat from rfl, descPoch_map]
    have hphi : φ (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ)) =
        MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ) := by
      simp [φ]
    rw [hphi]
  have h2 : φ P2 = (-1 : MvPolynomial (Fin 2) ℚ) ^ (m - u) * P3 := by
    rw [show P2 = descPoch (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ))
        (m - u) from rfl, descPoch_map]
    have hphi : φ (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) =
        -(MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (((m : ℤ) + i : ℤ) : ℚ)) := by
      simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, MvPolynomial.aeval_C, algebraMap_eq]
      ring
    rw [hphi, descPoch_neg]
    congr 2
    have hmu : ((m - u : ℕ) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C (((m : ℤ) - u : ℤ) : ℚ) := by
      have : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := Int.ofNat_sub hu
      rw [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), ← Int.cast_natCast, this]
    rw [hmu]
    simp only [← map_one (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), sub_eq_add_neg,
      add_assoc, ← map_neg, ← map_add]
    congr 2
    push_cast
    ring
  have h3 : φ P3 = (-1 : MvPolynomial (Fin 2) ℚ) ^ (m - u) * P2 := by
    rw [show P3 = descPoch
        (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ))
        (m - u) from rfl, descPoch_map]
    have hphi : φ (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ((-(i : ℤ) - u - 1 : ℤ) : ℚ)) =
        -(MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (((i : ℤ) + u + 1 : ℤ) : ℚ)) := by
      simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, MvPolynomial.aeval_C, algebraMap_eq]
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, Int.cast_add, map_sub,
        map_neg, map_add, map_one]
      ring
    rw [hphi, descPoch_neg]
    congr 2
    have hmu : ((m - u : ℕ) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C (((m : ℤ) - u : ℤ) : ℚ) := by
      have : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := Int.ofNat_sub hu
      rw [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), ← Int.cast_natCast, this]
    rw [hmu]
    simp only [← map_one (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), sub_eq_add_neg,
      add_assoc, ← map_neg, ← map_add]
    congr 2
    push_cast
    ring
  change φ (termF i m u) = termF i m u
  rw [termF_def]
  change φ (MvPolynomial.C _ * P1 * P2 * P3) = MvPolynomial.C _ * P1 * P2 * P3
  rw [map_mul, map_mul, map_mul]
  have hC : φ (MvPolynomial.C ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
      descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1))) =
      MvPolynomial.C ((m.choose u : ℚ) * (-1 : ℚ) ^ u * (m.factorial : ℚ) /
      descPoch ((((m : ℤ) + i + u : ℤ) : ℚ) + 1 / 2) (m + 1)) := by
    simp [φ]
  rw [hC, h1, h2, h3]
  have hsq :
      (-1 : MvPolynomial (Fin 2) ℚ) ^ (m - u) * (-1 : MvPolynomial (Fin 2) ℚ) ^ (m - u) = 1 := by
    rw [← mul_pow]
    simp
  calc
    MvPolynomial.C _ * P1 * ((-1) ^ (m - u) * P3) * ((-1) ^ (m - u) * P2)
      = MvPolynomial.C _ * P1 * P2 * P3 * ((-1) ^ (m - u) * (-1) ^ (m - u)) := by ring
    _ = MvPolynomial.C _ * P1 * P2 * P3 := by rw [hsq, mul_one]

/-- $\widetilde{f_i^m}(x, y)$ is odd in $x$:
$\widetilde{f_i^m}(-x, y) = -\widetilde{f_i^m}(x, y)$. -/
theorem fTilde_neg_X (i m : ℕ) :
    MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (fTilde i m) = -fTilde i m := by
  have h2 :
      MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (2 * fTilde i m) =
        -(2 * fTilde i m) := by
    rw [two_mul_fTilde_eq_partialS_zero, partialS_def, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact neg_termF_fst i m u
  rw [map_mul, map_ofNat] at h2
  have hinv : (2 : MvPolynomial (Fin 2) ℚ) * (fTilde i m +
      MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (fTilde i m)) = 0 := by
    linear_combination h2
  have hsum : fTilde i m +
      MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] (fTilde i m) = 0 := by
    have := congrArg (MvPolynomial.C (1 / 2 : ℚ) * ·) hinv
    have hc : MvPolynomial.C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 2) ℚ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul]
      norm_num
    rw [← mul_assoc, hc, one_mul, mul_zero] at this
    exact this
  exact eq_neg_of_add_eq_zero_right hsum

/-- $\widetilde{f_i^m}(x, y)$ is even in $y$:
$\widetilde{f_i^m}(x, -y) = \widetilde{f_i^m}(x, y)$. -/
theorem fTilde_neg_Y (i m : ℕ) :
    MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (fTilde i m) = fTilde i m := by
  have h2 :
      MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (2 * fTilde i m) =
        2 * fTilde i m := by
    rw [two_mul_fTilde_eq_partialS_zero, partialS_def, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    exact neg_termF_snd i m u (Finset.mem_Icc.mp hu).2
  rw [map_mul, map_ofNat] at h2
  have hdiff : (2 : MvPolynomial (Fin 2) ℚ) *
      (MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (fTilde i m) -
        fTilde i m) = 0 := by
    linear_combination h2
  have hsub :
      MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] (fTilde i m) -
        fTilde i m = 0 := by
    have := congrArg (MvPolynomial.C (1 / 2 : ℚ) * ·) hdiff
    have hc : MvPolynomial.C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 2) ℚ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul]
      norm_num
    rw [← mul_assoc, hc, one_mul, mul_zero] at this
    exact this
  exact sub_eq_zero.mp hsub

/-- $(x + m + i)_{2m+2i+1}$ divides $\widetilde{f_i^m}(x, y)$. -/
theorem descPoch_X_add_dvd_fTilde (i m : ℕ) :
    descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((m + i : ℕ) : ℚ))
        (2 * m + 2 * i + 1) ∣ fTilde i m := by
  have hd :
      descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((m + i : ℕ) : ℚ))
          (2 * m + 2 * i + 1) ∣ 2 * fTilde i m := by
    rw [two_mul_fTilde_eq_partialS_zero, partialS_def]
    refine Finset.dvd_sum fun u _ => ?_
    have hd1 :
        descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((m + i : ℕ) : ℚ))
            (2 * m + 2 * i + 1) ∣
          descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ))
            (2 * (m : ℤ) + 2 * i + 2 * u + 1).toNat := by
      have hsub :
          MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((m + i : ℕ) : ℚ) =
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (((m : ℤ) + i + u : ℤ) : ℚ)) -
              ((u : ℕ) : MvPolynomial (Fin 2) ℚ) := by
        simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
          sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
        congr 2
        push_cast
        ring
      rw [hsub]
      apply descPoch_shift_dvd
      omega
    rw [termF_def]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 _) _) _
  obtain ⟨q, hq⟩ := hd
  refine ⟨MvPolynomial.C (1 / 2 : ℚ) * q, ?_⟩
  have hc : MvPolynomial.C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← map_mul]
    norm_num
  calc
    fTilde i m = (MvPolynomial.C (1 / 2 : ℚ) * 2) * fTilde i m := by rw [hc, one_mul]
    _ = MvPolynomial.C (1 / 2 : ℚ) * (2 * fTilde i m) := by ring
    _ = MvPolynomial.C (1 / 2 : ℚ) * (descPoch _ _ * q) := by rw [hq]
    _ = descPoch _ _ * (MvPolynomial.C (1 / 2 : ℚ) * q) := by ring

/-- $(x + m)_{2m+1}$ divides $\widetilde{f_i^m}(x, y)$. -/
theorem descPoch_X_add_m_dvd_fTilde (i m : ℕ) :
    descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (m : ℚ)) (2 * m + 1) ∣ fTilde i m := by
  have hd :
      descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (m : ℚ)) (2 * m + 1) ∣
        descPoch (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((m + i : ℕ) : ℚ))
          (2 * m + 2 * i + 1) := by
    have hsub :
        MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (m : ℚ) =
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C ((m + i : ℕ) : ℚ)) -
            ((i : ℕ) : MvPolynomial (Fin 2) ℚ) := by
      simp only [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ),
        sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]
      congr 2
      push_cast
      ring
    rw [hsub]
    apply descPoch_shift_dvd
    omega
  exact hd.trans (descPoch_X_add_dvd_fTilde i m)

end PaperDefs

end

end Papers.arxiv_2311_09045
