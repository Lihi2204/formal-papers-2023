module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Desingularized
public import PaperLib.Combinatorics.Enumerative.GeneralizedStirling
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2308_10332.Algebra

import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Closed-Form Generalized Stirling Formulas, Combinatorial Families, and Hermite Identities

Closed-form evaluations and combinatorial specializations of Hsu–Shiue generalized Stirling
numbers $S_{n,k}(\alpha, \beta; r)$ from Robert S. Maier, *Boson Operator Ordering Identities
from Generalized Stirling and Eulerian Numbers* (`arXiv:2308.10332`), proved under standard Lean
axioms:

* Classical and $r$-shifted Stirling, Lah, and Bessel number families together with their
  index-shift identities $S_{n,k}(\alpha, \beta; \beta - \alpha) = S_{n+1,k+1}(\alpha, \beta; 0)$
  and the nonvanishing support criterion for $r$-Bessel numbers of the second kind.
* Closed-form evaluations for $(\alpha, \beta) \in \{(\beta, \beta), (-\beta, \beta), (1, 2),
  (-2, -1), (-1, 2), (-2, 1)\}$ at $r = 0$ and for general $r \in \mathbb{C}$ in terms of
  desingularized terminating Gauss hypergeometric polynomials ${}_2\hat F_1$.
* Proof of the heuristic integer-$r$ binomial-sum formula for $\hat S_{n,k}(-1, 2; r)$ for all
  $r \in \mathbb{Z}$ and $0 \le k \le n$.
* Connection identities between $z^n \mathrm{He}_n(z)$ and $\mathrm{He}_{2k}(z)$ for the
  probabilists' Hermite polynomials, their matrix inverse, and positive-term summation formulas.
-/

public section

namespace Papers.arxiv_2308_10332

open Combinatorics Finset Hypergeometric Polynomial
open scoped Nat PowerSeries

/-! ### 1. Named Stirling, Lah, and Bessel families and shift identities -/

section CombinatorialFamilies

variable {R : Type*} [CommRing R]

/-- The $r$-Stirling numbers of the second kind ${\genfrac{\{}{\}}{0pt}{}{n}{k}}_r =
S_{n,k}(0, 1; r)$. -/
def rStirlingSecond (r : R) (n k : ℕ) : R := generalizedStirling 0 1 r n k
theorem rStirlingSecond_def (r : R) : rStirlingSecond r = generalizedStirling 0 1 r := by rfl
@[simp, grind =] theorem rStirlingSecond_apply (r : R) (n k : ℕ) :
    rStirlingSecond r n k = generalizedStirling 0 1 r n k := by rfl

/-- The unsigned $r$-Stirling numbers of the first kind ${\genfrac{[}{]}{0pt}{}{n}{k}}_r =
S_{n,k}(-1, 0; r)$. -/
def rStirlingFirst (r : R) (n k : ℕ) : R := generalizedStirling (-1) 0 r n k
theorem rStirlingFirst_def (r : R) : rStirlingFirst r = generalizedStirling (-1) 0 r := by rfl
@[simp, grind =] theorem rStirlingFirst_apply (r : R) (n k : ℕ) :
    rStirlingFirst r n k = generalizedStirling (-1) 0 r n k := by rfl

/-- The unsigned Lah numbers $\hat L_{n,k} = S_{n,k}(-1, 1; 0)$. -/
def unsignedLah (n k : ℕ) : R := generalizedStirling (-1) 1 0 n k
theorem unsignedLah_def : (unsignedLah : ℕ → ℕ → R) = generalizedStirling (-1) 1 0 := by rfl
@[simp, grind =] theorem unsignedLah_apply (n k : ℕ) :
    (unsignedLah n k : R) = generalizedStirling (-1) 1 0 n k := by rfl

/-- The unsigned $r$-Lah numbers $\hat L_{n,k}^{(r)} = S_{n,k}(-1, 1; r)$. -/
def unsignedRLah (r : R) (n k : ℕ) : R := generalizedStirling (-1) 1 r n k
theorem unsignedRLah_def (r : R) : unsignedRLah r = generalizedStirling (-1) 1 r := by rfl
@[simp, grind =] theorem unsignedRLah_apply (r : R) (n k : ℕ) :
    unsignedRLah r n k = generalizedStirling (-1) 1 r n k := by rfl

/-- The signed $r$-Lah numbers $L_{n,k}^{(r)} = S_{n,k}(1, -1; -r)$. -/
def signedRLah (r : R) (n k : ℕ) : R := generalizedStirling 1 (-1) (-r) n k
theorem signedRLah_def (r : R) : signedRLah r = generalizedStirling 1 (-1) (-r) := by rfl
@[simp, grind =] theorem signedRLah_apply (r : R) (n k : ℕ) :
    signedRLah r n k = generalizedStirling 1 (-1) (-r) n k := by rfl

/-- The Bessel numbers of the second kind $B_{n,k} = S_{n,k}(1, 2; 0)$. -/
def besselSecond (n k : ℕ) : R := generalizedStirling 1 2 0 n k
theorem besselSecond_def : (besselSecond : ℕ → ℕ → R) = generalizedStirling 1 2 0 := by rfl
@[simp, grind =] theorem besselSecond_apply (n k : ℕ) :
    (besselSecond n k : R) = generalizedStirling 1 2 0 n k := by rfl

/-- The $r$-Bessel numbers of the second kind $B_{n,k}^{(r)} = S_{n,k}(1, 2; r)$. -/
def rBesselSecond (r : R) (n k : ℕ) : R := generalizedStirling 1 2 r n k
theorem rBesselSecond_def (r : R) : rBesselSecond r = generalizedStirling 1 2 r := by rfl
@[simp, grind =] theorem rBesselSecond_apply (r : R) (n k : ℕ) :
    rBesselSecond r n k = generalizedStirling 1 2 r n k := by rfl

/-- The unsigned Bessel numbers of the first kind $\hat b_{n,k} = S_{n,k}(-2, -1; 0)$. -/
def unsignedBesselFirst (n k : ℕ) : R := generalizedStirling (-2) (-1) 0 n k
theorem unsignedBesselFirst_def :
    (unsignedBesselFirst : ℕ → ℕ → R) = generalizedStirling (-2) (-1) 0 := by rfl
@[simp, grind =] theorem unsignedBesselFirst_apply (n k : ℕ) :
    (unsignedBesselFirst n k : R) = generalizedStirling (-2) (-1) 0 n k := by rfl

/-- The unsigned $r$-Bessel numbers of the first kind $\hat b_{n,k}^{(r)} = S_{n,k}(-2, -1; r)$. -/
def unsignedRBesselFirst (r : R) (n k : ℕ) : R := generalizedStirling (-2) (-1) r n k
theorem unsignedRBesselFirst_def (r : R) :
    unsignedRBesselFirst r = generalizedStirling (-2) (-1) r := by rfl
@[simp, grind =] theorem unsignedRBesselFirst_apply (r : R) (n k : ℕ) :
    unsignedRBesselFirst r n k = generalizedStirling (-2) (-1) r n k := by rfl

/-- Classical specialization $S_{n,k}(0, 1; 0) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem rStirlingSecond_zero (n k : ℕ) :
    rStirlingSecond (0 : R) n k = (Nat.stirlingSecond n k : R) := by
  simp [generalizedStirling_stirlingSecond]

/-- Classical specialization $S_{n,k}(-1, 0; 0) = \genfrac{[}{]}{0pt}{}{n}{k}$. -/
theorem rStirlingFirst_zero (n k : ℕ) :
    rStirlingFirst (0 : R) n k = (Nat.stirlingFirst n k : R) := by
  simp [generalizedStirling_stirlingFirst]

/-- Bridge identifying $\hat L_{n,k} = S_{n,k}(-1, 1; 0)$ with `Nat.lahNumber`. -/
theorem unsignedLah_eq_lahNumber (n k : ℕ) :
    (unsignedLah n k : R) = (Nat.lahNumber n k : R) := by simp [generalizedStirling_lahNumber]

/-- At $r = 0$, the unsigned $r$-Lah numbers reduce to the unsigned Lah numbers. -/
theorem unsignedRLah_zero (n k : ℕ) : unsignedRLah (0 : R) n k = unsignedLah n k := by rfl

/-- Homogeneity relation $L_{n,k}^{(r)} = (-1)^{n-k} \hat L_{n,k}^{(r)}$ between signed and
unsigned $r$-Lah numbers. -/
theorem signedRLah_eq_neg_one_pow_mul_unsignedRLah (r : R) (n k : ℕ) :
    signedRLah r n k = (-1 : R) ^ (n - k) * unsignedRLah r n k := by
  simpa using generalizedStirling_homogeneity (-1 : R) (-1) 1 r n k

/-- At $r = 0$, the $r$-Bessel numbers of the second kind reduce to $B_{n,k}$. -/
theorem rBesselSecond_zero (n k : ℕ) : rBesselSecond (0 : R) n k = besselSecond n k := by rfl

/-- At $r = 0$, the unsigned $r$-Bessel numbers of the first kind reduce to $\hat b_{n,k}$. -/
theorem unsignedRBesselFirst_zero (n k : ℕ) :
    unsignedRBesselFirst (0 : R) n k = unsignedBesselFirst n k := by rfl

private lemma generalizedStirling_zero_succ_zero (α β : R) (n : ℕ) :
    generalizedStirling α β (0 : R) (n + 1) 0 = 0 := by
  rw [generalizedStirling_zero_right, degenerateDescFactorial_def, prod_range_succ']; simp

/-- General index-shift identity $S_{n,k}(\alpha, \beta; \beta - \alpha) =
S_{n+1,k+1}(\alpha, \beta; 0)$. -/
theorem generalizedStirling_sub_eq_zero_succ (α β : R) (n k : ℕ) :
    generalizedStirling α β (β - α) n k = generalizedStirling α β 0 (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [generalizedStirling_self]
    | succ k =>
      rw [generalizedStirling_zero_succ,
        generalizedStirling_eq_zero_of_lt _ _ _ (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedStirling_succ_zero, generalizedStirling_succ_succ,
        generalizedStirling_zero_succ_zero, ih 0]; push_cast; ring
    | succ k =>
      rw [generalizedStirling_succ_succ, generalizedStirling_succ_succ, ih (k + 1), ih k]
      push_cast; ring

/-- Shift identity $S_{n,k}(0, 1; 1) = \genfrac{\{}{\}}{0pt}{}{n+1}{k+1}$. -/
theorem generalizedStirling_zero_one_one (n k : ℕ) :
    generalizedStirling (0 : R) 1 1 n k = (Nat.stirlingSecond (n + 1) (k + 1) : R) := by
  simpa using (generalizedStirling_sub_eq_zero_succ (0 : R) 1 n k).trans
    (generalizedStirling_stirlingSecond (n + 1) (k + 1))

/-- Shift identity ${\genfrac{\{}{\}}{0pt}{}{n}{k}}_1 = \genfrac{\{}{\}}{0pt}{}{n+1}{k+1}$. -/
theorem rStirlingSecond_one (n k : ℕ) :
    rStirlingSecond (1 : R) n k = (Nat.stirlingSecond (n + 1) (k + 1) : R) :=
  generalizedStirling_zero_one_one n k

/-- Shift identity $S_{n,k}(-1, 0; 1) = \genfrac{[}{]}{0pt}{}{n+1}{k+1}$. -/
theorem generalizedStirling_neg_one_zero_one (n k : ℕ) :
    generalizedStirling (-1 : R) 0 1 n k = (Nat.stirlingFirst (n + 1) (k + 1) : R) := by
  simpa using (generalizedStirling_sub_eq_zero_succ (-1 : R) 0 n k).trans
    (generalizedStirling_stirlingFirst (n + 1) (k + 1))

/-- Shift identity ${\genfrac{[}{]}{0pt}{}{n}{k}}_1 = \genfrac{[}{]}{0pt}{}{n+1}{k+1}$. -/
theorem rStirlingFirst_one (n k : ℕ) :
    rStirlingFirst (1 : R) n k = (Nat.stirlingFirst (n + 1) (k + 1) : R) :=
  generalizedStirling_neg_one_zero_one n k

/-- Shift identity $\hat L_{n,k}^{(2)} = \hat L_{n+1,k+1}$ for unsigned $r$-Lah numbers. -/
theorem unsignedRLah_two (n k : ℕ) : unsignedRLah (2 : R) n k = unsignedLah (n + 1) (k + 1) := by
  simpa [show (1 : R) - (-1) = 2 by ring] using generalizedStirling_sub_eq_zero_succ (-1 : R) 1 n k

/-- Shift identity $B_{n,k}^{(1)} = B_{n+1,k+1}$ for $r$-Bessel numbers of the second kind. -/
theorem rBesselSecond_one (n k : ℕ) : rBesselSecond (1 : R) n k = besselSecond (n + 1) (k + 1) := by
  simpa [show (2 : R) - 1 = 1 by ring] using generalizedStirling_sub_eq_zero_succ (1 : R) 2 n k

/-- Shift identity $\hat b_{n,k}^{(1)} = \hat b_{n+1,k+1}$ for unsigned $r$-Bessel numbers of
the first kind. -/
theorem unsignedRBesselFirst_one (n k : ℕ) :
    unsignedRBesselFirst (1 : R) n k = unsignedBesselFirst (n + 1) (k + 1) := by
  simpa [show (-1 : R) - (-2) = 1 by ring] using
    generalizedStirling_sub_eq_zero_succ (-2 : R) (-1) n k

/-- Shift identity $S_{n,k}(-1, 2; 3) = S_{n+1,k+1}(-1, 2; 0)$. -/
theorem generalizedStirling_neg_one_two_three (n k : ℕ) :
    generalizedStirling (-1 : R) 2 3 n k = generalizedStirling (-1 : R) 2 0 (n + 1) (k + 1) := by
  simpa [show (2 : R) - (-1) = 3 by ring] using generalizedStirling_sub_eq_zero_succ (-1 : R) 2 n k

/-- Shift identity $S_{n,k}(-2, 1; 3) = S_{n+1,k+1}(-2, 1; 0)$. -/
theorem generalizedStirling_neg_two_one_three (n k : ℕ) :
    generalizedStirling (-2 : R) 1 3 n k = generalizedStirling (-2 : R) 1 0 (n + 1) (k + 1) := by
  simpa [show (1 : R) - (-2) = 3 by ring] using generalizedStirling_sub_eq_zero_succ (-2 : R) 1 n k

private lemma rBesselSecond_int_nonneg_and_pos_iff (r : ℕ) :
    ∀ n k : ℕ, 0 ≤ generalizedStirling (1 : ℤ) 2 (r : ℤ) n k ∧
      (0 < generalizedStirling (1 : ℤ) 2 (r : ℤ) n k ↔ k ≤ n ∧ n - k ≤ (n + r) / 2) := by
  intro n; induction n with
  | zero => intro k; cases k <;> simp [generalizedStirling_zero_succ]
  | succ n ih =>
    intro k; cases k with
    | zero =>
      rw [generalizedStirling_succ_zero]; have ⟨h0_nn, h0_pos⟩ := ih 0
      simp only [mul_one, Nat.sub_zero] at *
      by_cases hnr : n < r
      · have hpos : 0 < ((r : ℤ) - (n : ℤ)) * generalizedStirling (1 : ℤ) 2 (r : ℤ) n 0 :=
          mul_pos (by omega) (h0_pos.mpr ⟨Nat.zero_le _, by omega⟩)
        exact ⟨le_of_lt hpos, ⟨fun _ ↦ ⟨Nat.zero_le _, by omega⟩, fun _ ↦ hpos⟩⟩
      · by_cases heq : n = r
        · subst heq; simp; omega
        · have hzero : generalizedStirling (1 : ℤ) 2 (r : ℤ) n 0 = 0 := by
            by_contra hne; have := h0_pos.mp (lt_of_le_of_ne h0_nn (Ne.symm hne)); omega
          rw [hzero, mul_zero]; exact ⟨le_rfl, by simp; omega⟩
    | succ k =>
      rw [generalizedStirling_succ_succ]; have ⟨h1_nn, h1_pos⟩ := ih (k + 1)
      have ⟨h0_nn, h0_pos⟩ := ih k
      by_cases hkn : k + 1 ≤ n + 1 ∧ (n + 1) - (k + 1) ≤ (n + 1 + r) / 2
      · have hpos : 0 < (-(n : ℤ) * 1 + ((k + 1 : ℕ) : ℤ) * 2 + (r : ℤ)) *
            generalizedStirling (1 : ℤ) 2 (r : ℤ) n (k + 1) +
            generalizedStirling (1 : ℤ) 2 (r : ℤ) n k := by
          rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hkn.1) with rfl | hlt
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by push_cast; omega) h1_nn)
              (by simp [generalizedStirling_self])
          · exact add_pos_of_pos_of_nonneg
              (mul_pos (by push_cast; omega) (h1_pos.mpr ⟨hlt, by omega⟩)) h0_nn
        exact ⟨le_of_lt hpos, ⟨fun _ ↦ hkn, fun _ ↦ hpos⟩⟩
      · have hzero0 : generalizedStirling (1 : ℤ) 2 (r : ℤ) n k = 0 := by
          by_contra hne; have := h0_pos.mp (lt_of_le_of_ne h0_nn (Ne.symm hne))
          exact hkn ⟨by omega, by omega⟩
        have hterm1 : (-(n : ℤ) * 1 + ((k + 1 : ℕ) : ℤ) * 2 + (r : ℤ)) *
            generalizedStirling (1 : ℤ) 2 (r : ℤ) n (k + 1) = 0 := by
          by_cases hc : -(n : ℤ) * 1 + ((k + 1 : ℕ) : ℤ) * 2 + (r : ℤ) = 0
          · rw [hc, zero_mul]
          · have hzero1 : generalizedStirling (1 : ℤ) 2 (r : ℤ) n (k + 1) = 0 := by
              by_contra hne; have := h1_pos.mp (lt_of_le_of_ne h1_nn (Ne.symm hne))
              push_cast at hc; exact hkn ⟨by omega, by omega⟩
            rw [hzero1, mul_zero]
        rw [hterm1, hzero0, add_zero]; exact ⟨le_rfl, ⟨by simp, fun h ↦ absurd h hkn⟩⟩

/-- Support criterion for $r$-Bessel numbers of the second kind when $r \in \mathbb{N}$: in
characteristic zero, $S_{n,k}(1, 2; r) \neq 0$ if and only if $0 \le n - k \le
\lfloor (n + r) / 2 \rfloor$ and $k \le n$. -/
theorem rBesselSecond_natCast_ne_zero_iff [CharZero R] (r n k : ℕ) :
    rBesselSecond (r : R) n k ≠ 0 ↔ k ≤ n ∧ n - k ≤ (n + r) / 2 := by
  have hmap := RingHom.map_generalizedStirling (Int.castRingHom R) 1 2 (r : ℤ) n k
  simp only [eq_intCast, Int.cast_one, Int.cast_ofNat, Int.cast_natCast] at hmap
  rw [rBesselSecond_apply, ← hmap, Ne, Int.cast_eq_zero]
  have ⟨_, hpos⟩ := rBesselSecond_int_nonneg_and_pos_iff r n k
  rw [← hpos]; omega

end CombinatorialFamilies

/-! ### 2. Elementary closed-form evaluations (`(i)`–`(iv)`, `(i')`–`(ii')`, and sample rewrite) -/

section ElementaryClosedForms

private lemma risingStridedFactorial_succ_left {R : Type*} [CommRing R] (α r : R) (m : ℕ) :
    risingStridedFactorial α r (m + 1) = r * risingStridedFactorial α (r + α) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [risingStridedFactorial_succ, ih, risingStridedFactorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_succ_left {R : Type*} [CommRing R] (r : R) (m : ℕ) :
    (ascPochhammer R (m + 1)).eval r = r * (ascPochhammer R m).eval (r + 1) := by
  rw [← risingStridedFactorial_one_left, risingStridedFactorial_succ_left,
    risingStridedFactorial_one_left]

/-- Closed-form evaluation $S_{n,k}(1, 1; 0) = \delta_{n,k}$. -/
theorem generalizedStirling_one_one_zero {R : Type*} [CommRing R] (n k : ℕ) :
    generalizedStirling (1 : R) 1 0 n k = if n = k then 1 else 0 :=
  generalizedStirling_same_same_zero 1 n k

/-- Equal-stride closed form $S_{n,k}(\beta, \beta; r) = \binom{n}{k} (r)^{\underline{n-k},\beta}$
for all $\beta, r$ and all $n, k \in \mathbb{N}$. -/
theorem generalizedStirling_same_stride {R : Type*} [CommRing R] (β r : R) (n k : ℕ) :
    generalizedStirling β β r n k = (n.choose k : R) * degenerateDescFactorial β r (n - k) :=
  generalizedStirling_same β r n k

/-- Opposite-stride closed form
$S_{n,k}(-\beta, \beta; r) = \binom{n}{k} (\beta k + r)^{\overline{n-k}, \beta}$ for all
$\beta, r$ and all $n, k \in \mathbb{N}$. -/
theorem generalizedStirling_neg_same_stride {R : Type*} [CommRing R] (β r : R) (n k : ℕ) :
    generalizedStirling (-β) β r n k =
      (n.choose k : R) * risingStridedFactorial β (β * (k : R) + r) (n - k) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp [generalizedStirling_zero_right, risingStridedFactorial_eq_degenerateDescFactorial]
    | succ k =>
      rcases lt_or_ge n k with hlt | hle
      · rw [generalizedStirling_eq_zero_of_lt _ _ _ (Nat.succ_lt_succ hlt),
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]; simp
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · simp [generalizedStirling_self]
        · rw [generalizedStirling_succ_succ, ih (k + 1), ih k]
          have hm : n - k = (n - (k + 1)) + 1 := by omega
          have hchoose : ((k : R) + 1) * (n.choose (k + 1) : R) =
              ((n : R) - (k : R)) * (n.choose k : R) := by
            have hc : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
              linarith [Nat.choose_succ_right_eq n k]
            have hcR := congrArg (Nat.cast (R := R)) hc
            rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
              Nat.cast_sub (by omega : k ≤ n)] at hcR
          rw [Nat.succ_sub_succ_eq_sub, hm, risingStridedFactorial_succ_left,
            risingStridedFactorial_succ, Nat.choose_succ_succ, Nat.cast_sub (by omega : k + 1 ≤ n)]
          push_cast; rw [show β * (k : R) + r + β = β * ((k : R) + 1) + r by ring]
          linear_combination risingStridedFactorial β (β * ((k : R) + 1) + r) (n - (k + 1)) *
            β * hchoose

/-- Unsigned Lah closed form $S_{n,k}(-1, 1; 0) = \binom{n}{k} (k)^{\overline{n-k}}$. -/
theorem generalizedStirling_neg_one_one_zero {R : Type*} [CommRing R] (n k : ℕ) :
    generalizedStirling (-1 : R) 1 0 n k =
      (n.choose k : R) * (ascPochhammer R (n - k)).eval (k : R) := by
  simpa using generalizedStirling_neg_same_stride (1 : R) 0 n k

private lemma two_pow_mul_factorial_mul_besselSecond {R : Type*} [CommRing R] {n k : ℕ}
    (hk : k ≤ n) :
    (2 : R) ^ (n - k) * (k.factorial : R) * generalizedStirling (1 : R) 2 0 n k =
      (n.factorial : R) * (k.choose (n - k) : R) := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedStirling_zero_succ_zero, mul_zero, Nat.sub_zero,
        Nat.choose_eq_zero_of_lt (Nat.succ_pos n), Nat.cast_zero, mul_zero]
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [generalizedStirling_self]
      · rw [generalizedStirling_succ_succ, Nat.succ_sub_succ_eq_sub]
        set m := n - (k + 1)
        have hm : n - k = m + 1 := by omega
        have hstep : (2 : R) ^ (n - k) * ((k + 1).factorial : R) *
            ((-(n : R) * 1 + ((k + 1 : ℕ) : R) * 2 + 0) *
              generalizedStirling (1 : R) 2 0 n (k + 1) + generalizedStirling (1 : R) 2 0 n k) =
            2 * (-(n : R) + 2 * ((k + 1 : ℕ) : R)) *
              ((2 : R) ^ m * ((k + 1).factorial : R) * generalizedStirling (1 : R) 2 0 n (k + 1)) +
            ((k + 1 : ℕ) : R) *
              ((2 : R) ^ (n - k) * (k.factorial : R) * generalizedStirling (1 : R) 2 0 n k) := by
          rw [hm, pow_succ, Nat.factorial_succ k]; push_cast; ring
        rw [hstep, ih (Nat.succ_le_of_lt hlt), ih hkn, hm]
        by_cases hmk : m ≤ k
        · have hnat : 2 * (k + 1 - m) * (k + 1).choose m + (k + 1) * k.choose (m + 1) =
              (n + 1) * (k + 1).choose (m + 1) := by
            have h1 := Nat.choose_succ_right_eq (k + 1) m
            have h2 := Nat.choose_mul_succ_eq k m
            have h3 : (k.choose m + k.choose (m + 1)) * (k + 1) =
                (k + 1).choose (m + 1) * (k + 1) := by rw [Nat.choose_succ_succ]
            have h4 : (k + 1).choose (m + 1) * (k - m) + (k + 1).choose (m + 1) * (m + 1) =
                (k + 1).choose (m + 1) * (k + 1) := by
              rw [← mul_add, show k - m + (m + 1) = k + 1 by omega]
            nlinarith [show 2 * (m + 1) + (k - m) = n + 1 by omega]
          have hcoef : -(n : R) + 2 * ((k + 1 : ℕ) : R) = ((k + 1 - m : ℕ) : R) := by
            have hR := congrArg (Nat.cast (R := R)) (show n + (k + 1 - m) = 2 * (k + 1) by omega)
            push_cast at hR ⊢; linear_combination -hR
          have hnatR := congrArg (Nat.cast (R := R)) hnat
          rw [hcoef, Nat.factorial_succ n]; push_cast at hnatR ⊢
          linear_combination (n.factorial : R) * hnatR
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.not_le.mp hmk)) with hmeq | hmlt
          · rw [← hmeq]
            have hcoef : -(n : R) + 2 * ((k + 1 : ℕ) : R) = 0 := by
              have hR := congrArg (Nat.cast (R := R)) (show n = 2 * (k + 1) by omega)
              push_cast at hR ⊢; linear_combination -hR
            rw [hcoef, Nat.choose_eq_zero_of_lt (by omega : k < k + 2),
              Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 2)]; simp
          · rw [Nat.choose_eq_zero_of_lt hmlt, Nat.choose_eq_zero_of_lt (by omega : k < m + 1),
              Nat.choose_eq_zero_of_lt (by omega : k + 1 < m + 1)]; simp

/-- Closed-form evaluation $S_{n,k}(1, 2; 0) = 2^{-(n-k)} \frac{n!}{k!} \binom{k}{n-k}$ for
Bessel numbers of the second kind ($0 \le k \le n$). -/
theorem generalizedStirling_one_two_zero {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk : k ≤ n) :
    generalizedStirling (1 : K) 2 0 n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * ((n.factorial : K) / (k.factorial : K)) *
        (k.choose (n - k) : K) := by
  have h := two_pow_mul_factorial_mul_besselSecond (R := K) hk
  rw [zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (n - k) (two_ne_zero (α := K)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  linear_combination h

private lemma two_pow_mul_factorial_mul_unsignedBesselFirst {R : Type*} [CommRing R] {n k : ℕ}
    (hk : k ≤ n) :
    (2 : R) ^ (n - k) * ((n - k).factorial : R) * generalizedStirling (-2 : R) (-1) 0 n k =
      (ascPochhammer R (n - k)).eval (n : R) * (ascPochhammer R (n - k)).eval (k : R) := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedStirling_zero_succ_zero, mul_zero, Nat.sub_zero, Nat.cast_zero,
        ascPochhammer_eval_succ_left (0 : R) n, zero_mul, mul_zero]
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp [generalizedStirling_self]
      · rw [generalizedStirling_succ_succ, Nat.succ_sub_succ_eq_sub]
        set m := n - (k + 1)
        have hm : n - k = m + 1 := by omega
        have hstep : (2 : R) ^ (n - k) * ((n - k).factorial : R) *
            ((-(n : R) * -2 + ((k + 1 : ℕ) : R) * -1 + 0) *
              generalizedStirling (-2 : R) (-1) 0 n (k + 1) +
              generalizedStirling (-2 : R) (-1) 0 n k) =
            2 * ((m + 1 : ℕ) : R) * (2 * (n : R) - ((k + 1 : ℕ) : R)) *
              ((2 : R) ^ m * (m.factorial : R) * generalizedStirling (-2 : R) (-1) 0 n (k + 1)) +
            (2 : R) ^ (n - k) * ((n - k).factorial : R) *
              generalizedStirling (-2 : R) (-1) 0 n k := by
          rw [hm, pow_succ, Nat.factorial_succ m]; push_cast; ring
        rw [hstep, ih (Nat.succ_le_of_lt hlt), ih hkn, hm]
        have hshift : ∀ a : ℕ, (ascPochhammer R (m + 1)).eval (a : R) =
            (a : R) * (ascPochhammer R m).eval ((a + 1 : ℕ) : R) := fun a ↦ by
          rw [ascPochhammer_eval_succ_left, Nat.cast_succ]
        have hm_eq : (m : R) + ((k + 1 : ℕ) : R) = (n : R) := by
          have h := congrArg (Nat.cast (R := R)) (show m + (k + 1) = n by omega)
          rwa [Nat.cast_add] at h
        have hn_top : (ascPochhammer R m).eval (n : R) * (2 * (n : R) - ((k + 1 : ℕ) : R)) =
            (n : R) * (ascPochhammer R m).eval ((n + 1 : ℕ) : R) := by
          rw [← hshift n, ascPochhammer_succ_eval]; congr 1
          push_cast at hm_eq ⊢; linear_combination -hm_eq
        rw [hshift n, hshift k, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        push_cast at hm_eq hn_top ⊢
        linear_combination 2 * ((m : R) + 1) * (ascPochhammer R m).eval ((k : R) + 1) * hn_top -
          ((m : R) + 1) * (ascPochhammer R m).eval ((n : R) + 1) *
            (ascPochhammer R m).eval ((k : R) + 1) * hm_eq

/-- Closed-form evaluation
$S_{n,k}(-2, -1; 0) = 2^{-(n-k)} \frac{(n)^{\overline{n-k}} (k)^{\overline{n-k}}}{(n-k)!}$
for unsigned Bessel numbers of the first kind ($0 \le k \le n$). -/
theorem generalizedStirling_neg_two_neg_one_zero {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk : k ≤ n) :
    generalizedStirling (-2 : K) (-1) 0 n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (ascPochhammer K (n - k)).eval (n : K) *
        (ascPochhammer K (n - k)).eval (k : K) / ((n - k).factorial : K) := by
  have h := two_pow_mul_factorial_mul_unsignedBesselFirst (R := K) hk
  rw [zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (n - k) (two_ne_zero (α := K)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  linear_combination h

private lemma ascPochhammer_eval_natCast_mul_factorial (a m : ℕ) (ha : 1 ≤ a) :
    (ascPochhammer ℕ m).eval a * (a - 1).factorial = (a + m - 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_id, mul_right_comm, ih,
      show a + (m + 1) - 1 = (a + m - 1) + 1 by omega, Nat.factorial_succ,
      show (a + m - 1) + 1 = a + m by omega, mul_comm]

/-- Factorial closed-form rewrite
$S_{n,k}(-2, -1; 0) = 2^{-(n-k)} k \binom{n}{k} \frac{(2n - k - 1)!}{n!}$ for $n \ge 1$ and
$0 \le k \le n$. -/
theorem generalizedStirling_neg_two_neg_one_zero_factorial {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    generalizedStirling (-2 : K) (-1) 0 n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (k : K) * (n.choose k : K) *
        ((2 * n - k - 1).factorial : K) / (n.factorial : K) := by
  rw [generalizedStirling_neg_two_neg_one_zero hk]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [ascPochhammer_eval_succ_left (0 : K) m]
  · have hn_poch : (ascPochhammer K (n - k)).eval (n : K) * ((n - 1).factorial : K) =
        ((2 * n - k - 1).factorial : K) := by
      have h := congrArg (Nat.cast (R := K)) (ascPochhammer_eval_natCast_mul_factorial n (n - k) hn)
      rw [show n + (n - k) - 1 = 2 * n - k - 1 by omega] at h
      simpa [← Polynomial.eval_map_apply, ascPochhammer_map] using h
    have hk_poch : (ascPochhammer K (n - k)).eval (k : K) * ((k - 1).factorial : K) =
        ((n - 1).factorial : K) := by
      have h := congrArg (Nat.cast (R := K))
        (ascPochhammer_eval_natCast_mul_factorial k (n - k) hkpos)
      rw [show k + (n - k) - 1 = n - 1 by omega] at h
      simpa [← Polynomial.eval_map_apply, ascPochhammer_map] using h
    have hkf : (k : K) * ((k - 1).factorial : K) = (k.factorial : K) := by
      exact_mod_cast Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hkpos)
    have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)) :
      ((k - 1).factorial : K) ≠ 0)
    linear_combination (2 : K) ^ (-((n - k : ℕ) : ℤ)) *
      ((ascPochhammer K (n - k)).eval (n : K) * (n.factorial : K) * hk_poch +
        (n.factorial : K) * hn_poch - ((2 * n - k - 1).factorial : K) * hchoose -
        (n.choose k : K) * ((2 * n - k - 1).factorial : K) * ((n - k).factorial : K) * hkf)

end ElementaryClosedForms

/-! ### 3. Hypergeometric closed forms (`(iii')`, `(iv')`, `(v)`, `(vi)`) -/

section HypergeometricClosedForms

private lemma factorial_mul_choose_eq_descPochhammer_eval {R : Type*} [CommRing R] [BinomialRing R]
    (x : R) (n : ℕ) :
    (n.factorial : R) * Ring.choose x n = (descPochhammer R n).eval x := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]; simp

private lemma degenerateDescFactorial_eq_pow_mul_factorial_mul_choose {K : Type*} [Field K]
    [CharZero K] {α : K} (hα : α ≠ 0) (r : K) (n : ℕ) :
    degenerateDescFactorial α r n = α ^ n * (n.factorial : K) * Ring.choose (r / α) n := by
  rw [mul_assoc, factorial_mul_choose_eq_descPochhammer_eval]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, descPochhammer_succ_eval, pow_succ]
    have hmul : α * (r / α - (n : K)) = r - (n : K) * α := by
      rw [mul_sub, mul_div_cancel₀ r hα, mul_comm α]
    rw [← hmul]; ring

private lemma binomialSeries_nat_rescale {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (m : K)) =
      (1 - PowerSeries.X) ^ m := by
  rw [PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.rescale_X, map_neg,
    map_one]; ring

private lemma coeff_succ_one_sub_mul_one_add_shift_two {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (a b : K) :
    PowerSeries.coeff (m + 1)
      (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (a - 2)) *
        PowerSeries.binomialSeries K (b + 2)) -
    PowerSeries.coeff (m + 1)
      (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K a) *
        PowerSeries.binomialSeries K b) =
    4 * PowerSeries.coeff m
      (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (a - 2)) *
        PowerSeries.binomialSeries K b) := by
  rw [← map_sub]
  have hdiff :
      PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (a - 2)) *
        PowerSeries.binomialSeries K (b + 2) -
      PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K a) *
        PowerSeries.binomialSeries K b =
      PowerSeries.C (4 : K) * (PowerSeries.X *
        (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (a - 2)) *
          PowerSeries.binomialSeries K b)) := by
    have h2 : PowerSeries.binomialSeries K (2 : K) = (1 + PowerSeries.X) ^ 2 := by
      simpa using PowerSeries.binomialSeries_nat (A := K) 2
    have h2r : PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (2 : K)) =
        (1 - PowerSeries.X) ^ 2 := by simpa using binomialSeries_nat_rescale (K := K) 2
    conv_lhs => rhs; rw [show a = (a - 2) + 2 by ring, PowerSeries.binomialSeries_add, map_mul, h2r]
    rw [PowerSeries.binomialSeries_add, h2, map_ofNat]; ring
  rw [hdiff, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma coeff_succ_one_add_mul_one_sub_shift_neg_one {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (a b : K) :
    PowerSeries.coeff (m + 1)
      (PowerSeries.binomialSeries K (a - 1) *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (b + 1))) -
    PowerSeries.coeff (m + 1)
      (PowerSeries.binomialSeries K a *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K b)) =
    -2 * PowerSeries.coeff m
      (PowerSeries.binomialSeries K (a - 1) *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K b)) := by
  rw [← map_sub]
  have hdiff :
      PowerSeries.binomialSeries K (a - 1) *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (b + 1)) -
      PowerSeries.binomialSeries K a *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K b) =
      PowerSeries.C (-2 : K) * (PowerSeries.X *
        (PowerSeries.binomialSeries K (a - 1) *
          PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K b))) := by
    have h1 : PowerSeries.binomialSeries K (1 : K) = 1 + PowerSeries.X := by
      simpa using PowerSeries.binomialSeries_nat (A := K) 1
    have h1r : PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (1 : K)) =
        1 - PowerSeries.X := by simpa using binomialSeries_nat_rescale (K := K) 1
    conv_lhs => rhs; rw [show a = (a - 1) + 1 by ring, PowerSeries.binomialSeries_add, h1]
    rw [PowerSeries.binomialSeries_add, map_mul, h1r, map_neg, map_ofNat]; ring
  rw [hdiff, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma generalizedStirling_two_eq_desingularizedHypergeom_of_zero {K : Type*} [Field K]
    [CharZero K] (α c₀ d₀ : K) (n : ℕ)
    (h0 : ∀ r : K, scaledGeneralizedStirling α 2 r n 0 =
      (2 : K) ^ (-(n : ℤ)) * (n.factorial : K) *
        PowerSeries.coeff n (PowerSeries.rescale (-1 : K)
          (PowerSeries.binomialSeries K (c₀ - r)) * PowerSeries.binomialSeries K (d₀ + r)))
    (r : K) (k : ℕ) :
    generalizedStirling α 2 r n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) *
        desingularizedHypergeom (n - k) (-d₀ - r) (-c₀ - d₀ + 2 * (k : K)) 2 := by
  rcases lt_or_ge n k with hlt | hk
  · rw [generalizedStirling_eq_zero_of_lt _ _ _ hlt, Nat.choose_eq_zero_of_lt hlt]; simp
  · have hsc : ∀ k ≤ n, ∀ r : K, scaledGeneralizedStirling α 2 r n k =
        (2 : K) ^ (2 * (k : ℤ) - (n : ℤ)) * (n.factorial : K) *
          PowerSeries.coeff (n - k) (PowerSeries.rescale (-1 : K)
            (PowerSeries.binomialSeries K (c₀ - 2 * (k : K) - r)) *
            PowerSeries.binomialSeries K (d₀ + r)) := by
      intro j; induction j with
      | zero => intro _ r; simpa using h0 r
      | succ j ih =>
        intro hj r
        rw [← scaledGeneralizedStirling_add_beta α 2 r n j, ih (le_of_lt hj) (r + 2),
          ih (le_of_lt hj) r, show n - j = (n - (j + 1)) + 1 by omega,
          show c₀ - 2 * (j : K) - (r + 2) = (c₀ - 2 * (j : K) - r) - 2 by ring,
          show d₀ + (r + 2) = (d₀ + r) + 2 by ring]
        have hc := coeff_succ_one_sub_mul_one_add_shift_two (n - (j + 1))
          (c₀ - 2 * (j : K) - r) (d₀ + r)
        have hexp : (2 : K) ^ (2 * ((j + 1 : ℕ) : ℤ) - (n : ℤ)) =
            (2 : K) ^ (2 * (j : ℤ) - (n : ℤ)) * 4 := by
          rw [show 2 * ((j + 1 : ℕ) : ℤ) - (n : ℤ) = (2 * (j : ℤ) - (n : ℤ)) + 2 by omega,
            zpow_add₀ two_ne_zero]; norm_num
        rw [hexp]
        rw [show (c₀ - 2 * (j : K) - r) - 2 = c₀ - 2 * ((j + 1 : ℕ) : K) - r by
          push_cast; ring] at hc ⊢
        linear_combination (2 : K) ^ (2 * (j : ℤ) - (n : ℤ)) * (n.factorial : K) * hc
    have h := hsc k hk r; rw [scaledGeneralizedStirling_def] at h
    rw [desingularizedHypergeom_two_eq_factorial_mul_coeff,
      show (-d₀ - r) - (-c₀ - d₀ + 2 * (k : K)) = c₀ - 2 * (k : K) - r by ring,
      show -(-d₀ - r) = d₀ + r by ring]
    have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hpow : (2 : K) ^ k * (2 : K) ^ (-((n - k : ℕ) : ℤ)) =
        (2 : K) ^ (2 * (k : ℤ) - (n : ℤ)) := by
      rw [← zpow_natCast (2 : K) k, ← zpow_add₀ two_ne_zero]; congr 1; omega
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (two_ne_zero (α := K)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    set c := PowerSeries.coeff (n - k) (PowerSeries.rescale (-1 : K)
      (PowerSeries.binomialSeries K (c₀ - 2 * (k : K) - r)) *
      PowerSeries.binomialSeries K (d₀ + r))
    linear_combination h - (2 : K) ^ (2 * (k : ℤ) - (n : ℤ)) * c * hchoose -
      (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) * c * hpow

/-- Hypergeometric closed form
$S_{n,k}(1, 2; r) = 2^{-(n-k)} \binom{n}{k} {}_2\hat F_1(-(n-k), -r; -n + 2k + 1 \mid 2)$
for $r$-Bessel numbers of the second kind. -/
theorem generalizedStirling_one_two_eq_desingularizedHypergeom {K : Type*} [Field K] [CharZero K]
    (r : K) (n k : ℕ) :
    generalizedStirling (1 : K) 2 r n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) *
        desingularizedHypergeom (n - k) (-r) (-(n : K) + 2 * (k : K) + 1) 2 := by
  have h := generalizedStirling_two_eq_desingularizedHypergeom_of_zero (1 : K) ((n : K) - 1) 0 n
    (fun s ↦ by
      rw [scaledGeneralizedStirling_zero_right, zero_add, coeff_one_sub_binomialSeries_mul_one_add,
        degenerateDescFactorial_eq_pow_mul_factorial_mul_choose one_ne_zero s n, div_one, one_pow,
        one_mul, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero n (two_ne_zero (α := K))]) r k
  rw [show -(0 : K) - r = -r by ring,
    show -((n : K) - 1) - 0 + 2 * (k : K) = -(n : K) + 2 * (k : K) + 1 by ring] at h
  exact h

/-- Hypergeometric closed form
$S_{n,k}(-1, 2; r) = 2^{-(n-k)} \binom{n}{k} {}_2\hat F_1(-(n-k), -n - r + 1; -n + 2k + 1 \mid 2)$
for all $r$ and all $n, k \in \mathbb{N}$. -/
theorem generalizedStirling_neg_one_two_eq_desingularizedHypergeom {K : Type*} [Field K]
    [CharZero K] (r : K) (n k : ℕ) :
    generalizedStirling (-1 : K) 2 r n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) *
        desingularizedHypergeom (n - k) (-(n : K) - r + 1) (-(n : K) + 2 * (k : K) + 1) 2 := by
  have h := generalizedStirling_two_eq_desingularizedHypergeom_of_zero (-1 : K) 0 ((n : K) - 1) n
    (fun s ↦ by
      rw [scaledGeneralizedStirling_zero_right, zero_sub]
      have hrefl : PowerSeries.coeff n (PowerSeries.rescale (-1 : K)
          (PowerSeries.binomialSeries K (-s)) * PowerSeries.binomialSeries K ((n : K) - 1 + s)) =
          (-1 : K) ^ n * (2 : K) ^ n * Ring.choose (-s) n := by
        have hc := congrArg (PowerSeries.coeff n) (show PowerSeries.rescale (-1 : K)
            (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K ((n : K) - 1 - (-s))) *
              PowerSeries.binomialSeries K (-s)) =
            PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-s)) *
              PowerSeries.binomialSeries K ((n : K) - 1 + s) by
          rw [map_mul, PowerSeries.rescale_rescale, neg_one_mul, neg_neg, PowerSeries.rescale_one,
            RingHom.id_apply, sub_neg_eq_add, mul_comm])
        rw [PowerSeries.coeff_rescale, coeff_one_sub_binomialSeries_mul_one_add] at hc
        rw [← hc]; ring
      rw [hrefl, degenerateDescFactorial_eq_pow_mul_factorial_mul_choose
        (by norm_num : (-1 : K) ≠ 0) s n, show s / (-1 : K) = -s by ring, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero n (two_ne_zero (α := K))]) r k
  rw [show -((n : K) - 1) - r = -(n : K) - r + 1 by ring,
    show -(0 : K) - ((n : K) - 1) + 2 * (k : K) = -(n : K) + 2 * (k : K) + 1 by ring] at h
  exact h

private lemma scaledGeneralizedStirling_neg_two_zero_right {K : Type*} [Field K] [CharZero K]
    (β r : K) (n : ℕ) :
    scaledGeneralizedStirling (-2 : K) β r n 0 =
      (2 : K) ^ (-(n : ℤ)) * (n.factorial : K) *
        PowerSeries.coeff n (PowerSeries.binomialSeries K (2 * (n : K) - 1 + r) *
          PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (1 - r))) := by
  rw [scaledGeneralizedStirling_zero_right, coeff_one_add_binomialSeries_mul_one_sub_field n r,
    degenerateDescFactorial_eq_pow_mul_factorial_mul_choose (by norm_num : (-2 : K) ≠ 0) r n,
    show r / (-2 : K) = -r / 2 by ring, zpow_neg, zpow_natCast,
    show (-4 : K) ^ n = (2 : K) ^ n * (-2 : K) ^ n by rw [← mul_pow]; norm_num]
  field_simp [pow_ne_zero n (two_ne_zero (α := K))]

private lemma scaledGeneralizedStirling_neg_two_neg_one_eq_coeff {K : Type*} [Field K]
    [CharZero K] (n k : ℕ) (hk : k ≤ n) :
    ∀ r : K, scaledGeneralizedStirling (-2 : K) (-1) r n k =
      (-1 : K) ^ k * (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.factorial : K) *
        PowerSeries.coeff (n - k)
          (PowerSeries.binomialSeries K (2 * (n : K) - (k : K) - 1 + r) *
            PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (1 - r))) := by
  induction k with
  | zero => intro r; simpa using scaledGeneralizedStirling_neg_two_zero_right (-1) r n
  | succ k ih =>
    intro r
    rw [← scaledGeneralizedStirling_add_beta (-2 : K) (-1) r n k, ih (le_of_lt hk) (r + -1),
      ih (le_of_lt hk) r, show n - k = (n - (k + 1)) + 1 by omega,
      show 2 * (n : K) - (k : K) - 1 + (r + -1) = (2 * (n : K) - (k : K) - 1 + r) - 1 by ring,
      show 1 - (r + -1) = (1 - r) + 1 by ring]
    have hc := coeff_succ_one_add_mul_one_sub_shift_neg_one (n - (k + 1))
      (2 * (n : K) - (k : K) - 1 + r) (1 - r)
    rw [show (-1 : K) ^ (k + 1) * (2 : K) ^ (-((n - (k + 1) : ℕ) : ℤ)) =
        (-1 : K) ^ k * (2 : K) ^ (-(((n - (k + 1)) + 1 : ℕ) : ℤ)) * (-2 : K) by
      rw [pow_succ, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]
      field_simp]
    rw [show (2 * (n : K) - (k : K) - 1 + r) - 1 =
      2 * (n : K) - ((k + 1 : ℕ) : K) - 1 + r by push_cast; ring] at hc ⊢
    linear_combination (-1 : K) ^ k * (2 : K) ^ (-(((n - (k + 1)) + 1 : ℕ) : ℤ)) *
      (n.factorial : K) * hc

/-- Hypergeometric closed form
$S_{n,k}(-2, -1; r) = (-2)^{-(n-k)} \binom{n}{k} {}_2\hat F_1(-(n-k), r - 1; -2n + k \mid 2)$
for unsigned $r$-Bessel numbers of the first kind. -/
theorem generalizedStirling_neg_two_neg_one_eq_desingularizedHypergeom {K : Type*} [Field K]
    [CharZero K] (r : K) (n k : ℕ) :
    generalizedStirling (-2 : K) (-1) r n k =
      (-2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) *
        desingularizedHypergeom (n - k) (r - 1) (-2 * (n : K) + (k : K)) 2 := by
  rcases lt_or_ge n k with hlt | hk
  · rw [generalizedStirling_eq_zero_of_lt _ _ _ hlt, Nat.choose_eq_zero_of_lt hlt]; simp
  · have hsc := scaledGeneralizedStirling_neg_two_neg_one_eq_coeff n k hk r
    rw [scaledGeneralizedStirling_def] at hsc
    have hpow_neg2 : (-2 : K) ^ (-((n - k : ℕ) : ℤ)) =
        (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (-1 : K) ^ (n - k) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show (-2 : K) = 2 * (-1 : K) by ring,
        mul_pow, mul_inv,
        show ((-1 : K) ^ (n - k))⁻¹ = (-1 : K) ^ (n - k) by rw [← inv_pow, inv_neg, inv_one]]
    have hd := neg_one_pow_mul_desingularizedHypergeom_two (n - k) (r - 1) (-2 * (n : K) + (k : K))
    rw [show (r - 1) - (-2 * (n : K) + (k : K)) = 2 * (n : K) - (k : K) - 1 + r by ring,
      show -(r - 1) = 1 - r by ring] at hd
    have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (by norm_num : (-1 : K) ≠ 0))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    rw [hpow_neg2]
    set c := PowerSeries.coeff (n - k)
      (PowerSeries.binomialSeries K (2 * (n : K) - (k : K) - 1 + r) *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (1 - r)))
    linear_combination hsc - (-1 : K) ^ k * (2 : K) ^ (-((n - k : ℕ) : ℤ)) * c * hchoose -
      (-1 : K) ^ k * (k.factorial : K) * (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) * hd

private lemma scaledGeneralizedStirling_neg_two_one_eq_coeff {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) (hk : k ≤ n) :
    ∀ r : K, scaledGeneralizedStirling (-2 : K) 1 r n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.factorial : K) *
        PowerSeries.coeff (n - k)
          (PowerSeries.binomialSeries K (2 * (n : K) - 1 + r) *
            PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (1 - (k : K) - r))) := by
  induction k with
  | zero => intro r; simpa using scaledGeneralizedStirling_neg_two_zero_right 1 r n
  | succ k ih =>
    intro r
    rw [← scaledGeneralizedStirling_add_beta (-2 : K) 1 r n k, ih (le_of_lt hk) (r + 1),
      ih (le_of_lt hk) r, show n - k = (n - (k + 1)) + 1 by omega]
    have hc := coeff_succ_one_add_mul_one_sub_shift_neg_one (n - (k + 1))
      (2 * (n : K) - 1 + (r + 1)) (1 - ((k + 1 : ℕ) : K) - r)
    rw [show (2 * (n : K) - 1 + (r + 1)) - 1 = 2 * (n : K) - 1 + r by ring,
      show (1 - ((k + 1 : ℕ) : K) - r) + 1 = 1 - (k : K) - r by push_cast; ring] at hc
    rw [show 1 - (k : K) - (r + 1) = 1 - ((k + 1 : ℕ) : K) - r by push_cast; ring,
      show (2 : K) ^ (-((n - (k + 1) : ℕ) : ℤ)) =
        (2 : K) ^ (-(((n - (k + 1)) + 1 : ℕ) : ℤ)) * 2 by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]; field_simp]
    linear_combination -(2 : K) ^ (-(((n - (k + 1)) + 1 : ℕ) : ℤ)) * (n.factorial : K) * hc

/-- Hypergeometric closed form
$S_{n,k}(-2, 1; r) = 2^{-(n-k)} \binom{n}{k} {}_2\hat F_1(-(n-k), -2n - r + 1; -2n + k \mid 2)$
for all $r$ and all $n, k \in \mathbb{N}$. -/
theorem generalizedStirling_neg_two_one_eq_desingularizedHypergeom {K : Type*} [Field K]
    [CharZero K] (r : K) (n k : ℕ) :
    generalizedStirling (-2 : K) 1 r n k =
      (2 : K) ^ (-((n - k : ℕ) : ℤ)) * (n.choose k : K) *
        desingularizedHypergeom (n - k) (-2 * (n : K) - r + 1) (-2 * (n : K) + (k : K)) 2 := by
  rcases lt_or_ge n k with hlt | hk
  · rw [generalizedStirling_eq_zero_of_lt _ _ _ hlt, Nat.choose_eq_zero_of_lt hlt]; simp
  · have hsc := scaledGeneralizedStirling_neg_two_one_eq_coeff n k hk r
    rw [scaledGeneralizedStirling_def, one_pow, one_mul] at hsc
    rw [desingularizedHypergeom_two_eq_factorial_mul_coeff,
      show (-2 * (n : K) - r + 1) - (-2 * (n : K) + (k : K)) = 1 - (k : K) - r by ring,
      show -(-2 * (n : K) - r + 1) = 2 * (n : K) - 1 + r by ring,
      mul_comm (PowerSeries.rescale (-1 : K) _)]
    have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : K) ≠ 0)
    set c := PowerSeries.coeff (n - k)
      (PowerSeries.binomialSeries K (2 * (n : K) - 1 + r) *
        PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (1 - (k : K) - r)))
    linear_combination hsc - (2 : K) ^ (-((n - k : ℕ) : ℤ)) * c * hchoose

end HypergeometricClosedForms

/-! ### 4. Integer-parameter binomial-sum formula for $\hat S_{n,k}(-1, 2; r)$ -/

section MaierConjecture

private noncomputable def maierSum (n k : ℕ) (r : ℤ) : ℚ :=
  ∑ j ∈ Finset.Icc ((2 - r) / 2) (((n : ℤ) + 2 - r) / 2),
    Ring.choose (((n : ℤ) - j : ℤ) : ℚ) (n - k) * (n.factorial : ℚ) *
      ((n + 1).choose (2 * j + r - 1).toNat : ℚ)

private lemma maierSum_add_two_sub_of_lt {n k : ℕ} (hk : k < n) (r : ℤ) :
    maierSum n k (r + 2) - maierSum n k r = maierSum n (k + 1) r := by
  have hshift : maierSum n k (r + 2) =
      ∑ j ∈ Finset.Icc ((2 - r) / 2) (((n : ℤ) + 2 - r) / 2),
        Ring.choose ((((n : ℤ) - j : ℤ) : ℚ) + 1) (n - k) * (n.factorial : ℚ) *
          ((n + 1).choose (2 * j + r - 1).toNat : ℚ) := by
    unfold maierSum
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ mem_Icc.mpr (by rw [mem_Icc] at hj; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, mem_Icc.mpr (by rw [mem_Icc] at hj; omega), by omega⟩) fun j _ ↦ ?_
    rw [show 2 * j + (r + 2) - 1 = 2 * (j + 1) + r - 1 by ring,
      show (((n : ℤ) - j : ℤ) : ℚ) = (((n : ℤ) - (j + 1) : ℤ) : ℚ) + 1 by push_cast; ring]
  rw [hshift, maierSum, maierSum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show n - k = (n - (k + 1)) + 1 by omega, Ring.choose_succ_succ]; ring

private lemma one_add_mul_X_pow_eq_sum (s : ℚ) (m : ℕ) :
    (1 + C s * X : ℚ[X]) ^ m =
      ∑ i ∈ Finset.range (m + 1), C (s ^ i * (m.choose i : ℚ)) * X ^ i := by
  rw [add_comm, add_pow]
  exact sum_congr rfl fun i _ ↦ by
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, C_mul]; ring

private lemma one_add_X_pow_parity_sum (n : ℕ) (b : Bool) :
    (1 + X : ℚ[X]) ^ (n + 1) + (if b then -1 else 1) * (1 - X) ^ (n + 1) =
      2 * (if b then X else 1) * ∑ j ∈ Finset.range ((n + if b then 0 else 1) / 2 + 1),
        C (((n + 1).choose (2 * j + if b then 1 else 0) : ℚ)) * X ^ (2 * j) := by
  have hp := one_add_mul_X_pow_eq_sum 1 (n + 1)
  have hm := one_add_mul_X_pow_eq_sum (-1) (n + 1)
  simp only [C_1, one_mul, one_pow, map_neg, neg_mul, ← sub_eq_add_neg] at hp hm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, add_zero]
    rw [hp, hm, ← sum_add_distrib, ← sum_filter_add_sum_filter_not (Finset.range (n + 2)) Even]
    have hodd : ∑ i ∈ (Finset.range (n + 2)).filter (fun i ↦ ¬ Even i),
        (C (((n + 1).choose i : ℚ)) * (X : ℚ[X]) ^ i +
          C ((-1 : ℚ) ^ i * ((n + 1).choose i : ℚ)) * X ^ i) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [(Nat.not_even_iff_odd.mp (mem_filter.mp hi).2).neg_one_pow, neg_one_mul, map_neg,
          neg_mul, add_neg_cancel]
    rw [hodd, add_zero, mul_sum]; symm
    refine Finset.sum_bij (fun j _ ↦ 2 * j)
      (fun j hj ↦ mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hj; omega), even_two_mul j⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ by
        rw [mem_filter, mem_range] at hi; obtain ⟨j, rfl⟩ := hi.2
        exact ⟨j, mem_range.mpr (by omega), by omega⟩)
      (fun j _ ↦ by rw [(even_two_mul j).neg_one_pow, one_mul]; ring)
  · simp only [↓reduceIte, neg_one_mul, ← sub_eq_add_neg, add_zero]
    rw [hp, hm, ← sum_sub_distrib, ← sum_filter_add_sum_filter_not (Finset.range (n + 2)) Even]
    have hev : ∑ i ∈ (Finset.range (n + 2)).filter Even,
        (C (((n + 1).choose i : ℚ)) * (X : ℚ[X]) ^ i -
          C ((-1 : ℚ) ^ i * ((n + 1).choose i : ℚ)) * X ^ i) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [(mem_filter.mp hi).2.neg_one_pow, one_mul, sub_self]
    rw [hev, zero_add, mul_sum]; symm
    refine Finset.sum_bij (fun j _ ↦ 2 * j + 1)
      (fun j hj ↦ mem_filter.mpr ⟨mem_range.mpr (by rw [mem_range] at hj; omega),
        Nat.not_even_iff_odd.mpr ⟨j, rfl⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ by
        rw [mem_filter, mem_range] at hi; obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hi.2
        exact ⟨j, mem_range.mpr (by omega), rfl⟩)
      (fun j _ ↦ by
        rw [Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul, map_neg, neg_mul, sub_neg_eq_add, pow_succ]
        ring)

private lemma maierSum_self (n : ℕ) (r : ℤ) :
    maierSum n n r = scaledGeneralizedStirling (-1 : ℚ) 2 (r : ℚ) n n := by
  rw [scaledGeneralizedStirling_def, generalizedStirling_self, mul_one, maierSum, Nat.sub_self]
  simp only [Ring.choose_zero_right, one_mul]; rw [← mul_sum, mul_comm ((2 : ℚ) ^ n)]; congr 1
  have heval (b : Bool) : ∑ j ∈ Finset.range ((n + if b then 0 else 1) / 2 + 1),
      ((n + 1).choose (2 * j + if b then 1 else 0) : ℚ) = (2 : ℚ) ^ n := by
    have he := congrArg (Polynomial.evalRingHom 1) (one_add_X_pow_parity_sum n b)
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, neg_one_mul, add_zero,
      map_add, map_neg, map_pow, map_one, map_sub, map_mul, map_sum, Polynomial.coe_evalRingHom,
      eval_X, eval_C, sub_self, zero_pow (Nat.succ_ne_zero n), eval_ofNat, one_pow,
      neg_zero] at he ⊢
    · rw [show (1 + 1 : ℚ) = 2 by norm_num, pow_succ'] at he; linarith
    · rw [show (1 + 1 : ℚ) = 2 by norm_num, pow_succ'] at he; linarith
  have hbij (b : Bool) (hpar : (r - 1) % 2 = if b then 1 else 0) :
      ∑ j ∈ Finset.Icc ((2 - r) / 2) (((n : ℤ) + 2 - r) / 2),
        ((n + 1).choose (2 * j + r - 1).toNat : ℚ) =
      ∑ j ∈ Finset.range ((n + if b then 0 else 1) / 2 + 1),
        ((n + 1).choose (2 * j + if b then 1 else 0) : ℚ) :=
    Finset.sum_bij (fun j _ ↦ (2 * j + r - 1).toNat / 2)
      (fun j hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; cases b <;> simp at hpar ⊢ <;> omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Icc] at hj₁ hj₂; cases b <;> simp at hpar <;> omega)
      (fun j hj ↦ ⟨(2 * (j : ℤ) + (if b then 2 else 1) - r) / 2,
        mem_Icc.mpr (by rw [mem_range] at hj; cases b <;> simp at hpar hj ⊢ <;> omega),
        by rw [mem_range] at hj; cases b <;> simp at hpar hj ⊢ <;> omega⟩)
      (fun j hj ↦ by rw [mem_Icc] at hj; congr 2; cases b <;> simp at hpar ⊢ <;> omega)
  rcases (by omega : (r - 1) % 2 = 0 ∨ (r - 1) % 2 = 1) with hpar | hpar
  · rw [hbij false hpar, heval false]
  · rw [hbij true hpar, heval true]

private noncomputable def basisPoly (n k : ℕ) : ℚ[X] := X ^ (2 * k) * (1 - X ^ 2) ^ (n - k)

private lemma basisPoly_sum_eq_zero :
    ∀ (n : ℕ) (c : ℕ → ℚ),
      (∑ k ∈ Finset.range (n + 1), C (c k) * basisPoly n k = 0) → ∀ k ≤ n, c k = 0 := by
  intro n; induction n with
  | zero => intro c h k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; simpa [basisPoly] using h
  | succ n ih =>
    intro c hsum; rw [Finset.sum_range_succ'] at hsum
    have hc0 : c 0 = 0 := by
      have hev := congrArg (Polynomial.evalRingHom 0) hsum
      simp only [map_add, map_sum, map_mul, map_pow, map_sub, map_one, map_zero,
        Polynomial.coe_evalRingHom, eval_C, eval_X, basisPoly, zero_pow two_ne_zero, sub_zero,
        one_pow, mul_one] at hev
      have hz : ∑ x ∈ Finset.range (n + 1), c (x + 1) * (0 : ℚ) ^ (2 * (x + 1)) = 0 :=
        sum_eq_zero fun x _ ↦ by rw [zero_pow (by omega : 2 * (x + 1) ≠ 0), mul_zero]
      simpa [hz] using hev
    rw [hc0, map_zero, zero_mul, add_zero] at hsum
    have hfac : ∑ i ∈ Finset.range (n + 1), C (c (i + 1)) * basisPoly (n + 1) (i + 1) =
        X ^ 2 * ∑ i ∈ Finset.range (n + 1), C (c (i + 1)) * basisPoly n i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by
        simp only [basisPoly, Nat.succ_sub_succ_eq_sub, Nat.mul_succ, pow_add]; ring
    rw [hfac] at hsum
    have htail := (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero 2 X_ne_zero)
    intro k hk; cases k with
    | zero => exact hc0
    | succ i => exact ih (fun j ↦ c (j + 1)) htail i (Nat.le_of_succ_le_succ hk)

private noncomputable def stirlingRowPoly (r : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (scaledGeneralizedStirling (-1 : ℚ) 2 r n k) * basisPoly n k

private lemma basisPoly_step (r : ℚ) {n k : ℕ} (hk : k ≤ n) :
    (C ((n : ℚ) + r) + C ((n : ℚ) + 2 - r) * X ^ 2) * basisPoly n k +
      X * (1 - X ^ 2) * derivative (basisPoly n k) =
      C ((n : ℚ) + 2 * (k : ℚ) + r) * basisPoly (n + 1) k +
        C (2 * ((k : ℚ) + 1)) * basisPoly (n + 1) (k + 1) := by
  simp only [basisPoly, Nat.succ_sub_succ_eq_sub, show n + 1 - k = (n - k) + 1 by omega]
  have hdx : ∀ m : ℕ, X * derivative ((X : ℚ[X]) ^ m) = (m : ℚ[X]) * X ^ m := fun m ↦ by
    cases m with
    | zero => simp
    | succ m => rw [derivative_X_pow, C_eq_natCast]; push_cast; simp [pow_succ]; ring
  have hd1 : ∀ m : ℕ, (1 - X ^ 2) * derivative ((1 - X ^ 2 : ℚ[X]) ^ m) =
      -2 * (m : ℚ[X]) * X * (1 - X ^ 2) ^ m := fun m ↦ by
    cases m with
    | zero => simp
    | succ m =>
      rw [derivative_pow, show derivative (1 - X ^ 2 : ℚ[X]) = -2 * X by
        rw [derivative_sub, derivative_one, derivative_X_pow, C_eq_natCast]; simp]
      simp only [C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring
  have hder : X * (1 - X ^ 2) * derivative ((X : ℚ[X]) ^ (2 * k) * (1 - X ^ 2) ^ (n - k)) =
      (1 - X ^ 2) * (X * derivative (X ^ (2 * k))) * (1 - X ^ 2) ^ (n - k) +
        X * X ^ (2 * k) * ((1 - X ^ 2) * derivative ((1 - X ^ 2) ^ (n - k))) := by
    rw [derivative_mul]; ring
  rw [hder, hdx, hd1, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add (X : ℚ[X]) (2 * k) 2,
    pow_succ (1 - X ^ 2 : ℚ[X]) (n - k)]
  simp only [C_add, C_sub, C_mul, C_ofNat, C_1, C_eq_natCast]
  have hsub : ((n - k : ℕ) : ℚ[X]) = (n : ℚ[X]) - (k : ℚ[X]) := by
    have h := congrArg (Nat.cast (R := ℚ[X])) (Nat.sub_add_cancel hk)
    push_cast at h; linear_combination h
  rw [hsub]; push_cast; ring

private lemma stirlingRowPoly_succ (r : ℚ) (n : ℕ) :
    stirlingRowPoly r (n + 1) =
      (C ((n : ℚ) + r) + C ((n : ℚ) + 2 - r) * X ^ 2) * stirlingRowPoly r n +
        X * (1 - X ^ 2) * derivative (stirlingRowPoly r n) := by
  symm; rw [stirlingRowPoly, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (C ((n : ℚ) + r) + C ((n : ℚ) + 2 - r) * X ^ 2) *
        (C (scaledGeneralizedStirling (-1 : ℚ) 2 r n k) * basisPoly n k) +
      X * (1 - X ^ 2) * derivative
        (C (scaledGeneralizedStirling (-1 : ℚ) 2 r n k) * basisPoly n k) =
      C (((n : ℚ) + 2 * (k : ℚ) + r) * scaledGeneralizedStirling (-1 : ℚ) 2 r n k) *
        basisPoly (n + 1) k +
      C (2 * ((k : ℚ) + 1) * scaledGeneralizedStirling (-1 : ℚ) 2 r n k) *
        basisPoly (n + 1) (k + 1) := fun k hk ↦ by
    rw [derivative_C_mul]
    have hbs := congrArg (C (scaledGeneralizedStirling (-1 : ℚ) 2 r n k) * ·)
      (basisPoly_step r (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    simp only [map_mul] at hbs ⊢; linear_combination hbs
  rw [sum_congr rfl hterm, sum_add_distrib]
  let f1 (k : ℕ) : ℚ[X] :=
    C (((n : ℚ) + 2 * (k : ℚ) + r) * scaledGeneralizedStirling (-1 : ℚ) 2 r n k) *
      basisPoly (n + 1) k
  let f2 (k : ℕ) : ℚ[X] :=
    C (if k = 0 then 0 else 2 * (k : ℚ) * scaledGeneralizedStirling (-1 : ℚ) 2 r n (k - 1)) *
      basisPoly (n + 1) k
  have hs1 : ∑ k ∈ Finset.range (n + 1), f1 k = ∑ k ∈ Finset.range (n + 2), f1 k := by
    rw [sum_range_succ _ (n + 1)]
    simp [f1, scaledGeneralizedStirling_def,
      generalizedStirling_eq_zero_of_lt _ _ _ (Nat.lt_succ_self n)]
  have hs2 : ∑ k ∈ Finset.range (n + 1),
      C (2 * ((k : ℚ) + 1) * scaledGeneralizedStirling (-1 : ℚ) 2 r n k) *
        basisPoly (n + 1) (k + 1) = ∑ k ∈ Finset.range (n + 2), f2 k := by
    symm; rw [sum_range_succ']; simp [f2]
  rw [hs1, hs2, ← sum_add_distrib, stirlingRowPoly]
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp [f1, f2]; rw [← add_mul, ← map_add]; congr 2
  cases k with
  | zero =>
    simp only [↓reduceIte, add_zero, Nat.cast_zero, mul_zero, scaledGeneralizedStirling_def,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, generalizedStirling_succ_zero]; ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      scaledGeneralizedStirling_def, generalizedStirling_succ_succ, pow_succ, Nat.factorial_succ]
    push_cast; ring

private lemma stirlingRowPoly_one_two (n : ℕ) (b : Bool) :
    2 * (if b then X else 1) * stirlingRowPoly (if b then 2 else 1) n =
      C (n.factorial : ℚ) *
        ((1 + X) ^ (n + 1) + (if b then -1 else 1) * (1 - X) ^ (n + 1)) := by
  have hstep : ∀ (s : ℚ), s ^ 2 = 1 → ∀ m : ℕ,
      C ((m : ℚ) + 1) * (1 + X ^ 2) * (1 + C s * X) ^ (m + 1) +
        X * (1 - X ^ 2) * derivative ((1 + C s * X : ℚ[X]) ^ (m + 1)) =
        C ((m : ℚ) + 1) * (1 + C s * X) ^ (m + 2) := fun s hs m ↦ by
    rw [derivative_pow, derivative_add, derivative_one, derivative_C_mul, derivative_X, mul_one,
      zero_add, Nat.add_sub_cancel]
    have hs2 : (C s : ℚ[X]) ^ 2 = 1 := by rw [← C_pow, hs, C_1]
    simp only [pow_succ, C_add, C_1, C_eq_natCast]; push_cast
    linear_combination -((m : ℚ[X]) + 1) * (1 + C s * X) ^ m * X ^ 2 * hs2
  induction n with
  | zero => cases b <;> (simp [stirlingRowPoly, basisPoly, scaledGeneralizedStirling_def]; ring)
  | succ n ih =>
    have hp := hstep 1 (by norm_num) n
    have hm := hstep (-1) (by norm_num) n
    simp only [C_1, one_mul, map_neg, neg_mul, ← sub_eq_add_neg] at hp hm
    have hrec : 2 * (if b then X else 1) * stirlingRowPoly (if b then 2 else 1) (n + 1) =
        C ((n : ℚ) + 1) * (1 + X ^ 2) *
          (2 * (if b then X else 1) * stirlingRowPoly (if b then 2 else 1) n) +
        X * (1 - X ^ 2) * derivative
          (2 * (if b then X else 1) * stirlingRowPoly (if b then 2 else 1) n) := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one, stirlingRowPoly_succ]
      · rw [show (2 : ℚ[X]) * stirlingRowPoly 1 n = C 2 * stirlingRowPoly 1 n by rw [C_ofNat],
          derivative_C_mul]; simp only [C_add, C_sub, C_ofNat, C_1, C_eq_natCast]; ring
      · rw [show (2 : ℚ[X]) * X * stirlingRowPoly 2 n = C 2 * (X * stirlingRowPoly 2 n) by
          rw [C_ofNat]; ring, derivative_C_mul, derivative_mul, derivative_X, one_mul]
        simp only [C_add, C_sub, C_ofNat, C_1, C_eq_natCast]; ring
    rw [hrec, ih, derivative_C_mul, derivative_add, Nat.factorial_succ, Nat.cast_mul,
      mul_comm ((n + 1 : ℕ) : ℚ), C_mul]; push_cast
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, derivative_neg]
    · linear_combination C (n.factorial : ℚ) * (hp + hm)
    · linear_combination C (n.factorial : ℚ) * (hp - hm)

private lemma X_two_mul_eq_sum_basisPoly {n j : ℕ} (hj : j ≤ n) :
    (X : ℚ[X]) ^ (2 * j) =
      ∑ k ∈ Finset.range (n + 1), C (((n - j).choose (n - k) : ℚ)) * basisPoly n k := by
  rw [show (X : ℚ[X]) ^ (2 * j) = X ^ (2 * j) * ((1 - X ^ 2) + X ^ 2) ^ (n - j) by
    rw [sub_add_cancel, one_pow, mul_one], add_pow, mul_sum]
  have hsub : ∑ m ∈ Finset.range (n - j + 1),
      X ^ (2 * j) * ((1 - X ^ 2) ^ m * (X ^ 2) ^ (n - j - m) * ((n - j).choose m : ℚ[X])) =
      ∑ m ∈ Finset.range (n + 1),
        X ^ (2 * j) * ((1 - X ^ 2) ^ m * (X ^ 2) ^ (n - j - m) * ((n - j).choose m : ℚ[X])) :=
    sum_subset (range_mono (by omega)) fun m _ hnot ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simp at hnot; omega), Nat.cast_zero, mul_zero, mul_zero]
  rw [hsub, ← Finset.sum_range_reflect _ (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega]
  by_cases hjk : j ≤ k
  · have hexp : (X : ℚ[X]) ^ (2 * j) * (X ^ 2) ^ (n - j - (n - k)) = X ^ (2 * k) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [← C_eq_natCast, basisPoly]
    linear_combination C (((n - j).choose (n - k) : ℚ)) * (1 - X ^ 2) ^ (n - k) * hexp
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - j < n - k)]; simp

private lemma maierSum_one_two {n k : ℕ} (hk : k ≤ n) (b : Bool) :
    maierSum n k (if b then 2 else 1) =
      scaledGeneralizedStirling (-1 : ℚ) 2 (if b then 2 else 1) n k := by
  have hrow : stirlingRowPoly (if b then 2 else 1) n = C (n.factorial : ℚ) *
      ∑ j ∈ Finset.range ((n + if b then 0 else 1) / 2 + 1),
        C (((n + 1).choose (2 * j + if b then 1 else 0) : ℚ)) * X ^ (2 * j) := by
    apply mul_left_cancel₀ (a := 2 * (if b then (X : ℚ[X]) else 1))
      (mul_ne_zero (by norm_num) (by cases b <;> simp [X_ne_zero]))
    rw [stirlingRowPoly_one_two n b, one_add_X_pow_parity_sum n b]; ring
  have hpoly : ∑ m ∈ Finset.range (n + 1),
      C (maierSum n m (if b then 2 else 1)) * basisPoly n m =
      stirlingRowPoly (if b then 2 else 1) n := by
    rw [hrow, mul_sum]
    have hexp : ∀ j ∈ Finset.range ((n + if b then 0 else 1) / 2 + 1),
        C (n.factorial : ℚ) *
          (C (((n + 1).choose (2 * j + if b then 1 else 0) : ℚ)) * (X : ℚ[X]) ^ (2 * j)) =
        ∑ m ∈ Finset.range (n + 1),
          C ((((n - j).choose (n - m) : ℚ) * (n.factorial : ℚ) *
            ((n + 1).choose (2 * j + if b then 1 else 0) : ℚ))) * basisPoly n m := fun j hj ↦ by
      have hjn : j ≤ n := by rw [mem_range] at hj; cases b <;> simp at hj <;> omega
      rw [X_two_mul_eq_sum_basisPoly hjn, mul_sum, mul_sum]
      exact sum_congr rfl fun m _ ↦ by simp only [C_mul]; ring
    rw [sum_congr rfl hexp, sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← sum_mul, ← map_sum]; congr 2; rw [maierSum]
    refine Finset.sum_bij (fun j _ ↦ j.toNat)
      (fun j hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; cases b <;> simp at hj ⊢ <;> omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Icc] at hj₁ hj₂; cases b <;> simp at hj₁ hj₂ <;> omega)
      (fun j hj ↦ ⟨(j : ℤ),
        mem_Icc.mpr (by rw [mem_range] at hj; cases b <;> simp at hj ⊢ <;> omega),
        Int.toNat_natCast j⟩) fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have h1 : (((n : ℤ) - j : ℤ) : ℚ) = ((n - j.toNat : ℕ) : ℚ) := by
      exact_mod_cast (show (n : ℤ) - j = ((n - j.toNat : ℕ) : ℤ) by
        cases b <;> simp at hj <;> omega)
    rw [h1, Ring.choose_natCast, show (2 * j + (if b then (2 : ℤ) else 1) - 1).toNat =
      2 * j.toNat + if b then 1 else 0 by cases b <;> simp at hj ⊢ <;> omega]
  have hdiff : ∑ m ∈ Finset.range (n + 1),
      C (maierSum n m (if b then 2 else 1) -
        scaledGeneralizedStirling (-1 : ℚ) 2 (if b then 2 else 1) n m) * basisPoly n m = 0 := by
    simp only [map_sub, sub_mul, sum_sub_distrib, hpoly, stirlingRowPoly, sub_self]
  exact sub_eq_zero.mp (basisPoly_sum_eq_zero n _ hdiff k hk)

private lemma eq_zero_of_add_two_eq {D : ℤ → ℚ} (hper : ∀ r : ℤ, D (r + 2) = D r)
    (h1 : D 1 = 0) (h2 : D 2 = 0) (r : ℤ) : D r = 0 := by
  have hshift : ∀ (q : ℕ) (r₀ : ℤ), D (r₀ + 2 * (q : ℤ)) = D r₀ ∧ D (r₀ - 2 * (q : ℤ)) = D r₀ := by
    intro q; induction q with
    | zero => intro r₀; simp
    | succ q ih =>
      intro r₀; exact ⟨by rw [show r₀ + 2 * ((q + 1 : ℕ) : ℤ) = (r₀ + 2 * (q : ℤ)) + 2 by omega,
        hper, (ih r₀).1], by rw [← hper (r₀ - 2 * ((q + 1 : ℕ) : ℤ)),
          show r₀ - 2 * ((q + 1 : ℕ) : ℤ) + 2 = r₀ - 2 * (q : ℤ) by omega, (ih r₀).2]⟩
  have hbase : ∀ (r₀ : ℤ), D r₀ = 0 → (r - r₀) % 2 = 0 → D r = 0 := fun r₀ hr₀ hmod ↦ by
    rcases le_or_gt r₀ r with hge | hlt
    · have h := (hshift ((r - r₀) / 2).toNat r₀).1
      rwa [show r₀ + 2 * (((r - r₀) / 2).toNat : ℤ) = r by omega, hr₀] at h
    · have h := (hshift ((r₀ - r) / 2).toNat r₀).2
      rwa [show r₀ - 2 * (((r₀ - r) / 2).toNat : ℤ) = r by omega, hr₀] at h
  rcases (by omega : (r - 1) % 2 = 0 ∨ (r - 2) % 2 = 0) with h | h
  · exact hbase 1 h1 h
  · exact hbase 2 h2 h

private lemma maierSum_eq_scaledGeneralizedStirling_rat {n k : ℕ} (hk : k ≤ n) (r : ℤ) :
    scaledGeneralizedStirling (-1 : ℚ) 2 (r : ℚ) n k = maierSum n k r := by
  suffices h : ∀ m ≤ n, ∀ r : ℤ,
      maierSum n (n - m) r = scaledGeneralizedStirling (-1 : ℚ) 2 (r : ℚ) n (n - m) by
    have hm := h (n - k) (by omega) r; rw [show n - (n - k) = k by omega] at hm; exact hm.symm
  intro m; induction m with
  | zero => intro _ r; simpa using maierSum_self n r
  | succ m ih =>
    intro hm r
    set k' := n - (m + 1)
    have hk' : k' < n := by omega
    let D (t : ℤ) : ℚ := maierSum n k' t - scaledGeneralizedStirling (-1 : ℚ) 2 (t : ℚ) n k'
    have hper : ∀ t : ℤ, D (t + 2) = D t := fun t ↦ by
      have h1 := maierSum_add_two_sub_of_lt hk' t
      have h2 := (scaledGeneralizedStirling_add_beta (-1 : ℚ) 2 (t : ℚ) n k').symm
      have hih := ih (by omega : m ≤ n) t
      rw [show n - m = k' + 1 by omega] at hih
      dsimp [D]; rw [show ((t + 2 : ℤ) : ℚ) = (t : ℚ) + 2 by push_cast; ring]; linarith
    exact sub_eq_zero.mp (eq_zero_of_add_two_eq hper
      (by dsimp [D]; simpa using sub_eq_zero.mpr (maierSum_one_two (le_of_lt hk') false))
      (by dsimp [D]; simpa using sub_eq_zero.mpr (maierSum_one_two (le_of_lt hk') true)) r)

private lemma descPochhammer_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) : (descPochhammer R m).map f = descPochhammer S m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.map_mul, ih,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]

private lemma intCast_ringChoose {K : Type*} [Field K] [CharZero K] (z : ℤ) (m : ℕ) :
    ((Ring.choose z m : ℤ) : K) = Ring.choose (z : K) m := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : K) ≠ 0)
  have hz := congrArg (Int.castRingHom K) (factorial_mul_choose_eq_descPochhammer_eval z m)
  rw [map_mul, eq_intCast, Int.cast_natCast, eq_intCast, ← Polynomial.eval_map_apply,
    descPochhammer_map_eq, eq_intCast] at hz
  rw [hz, ← factorial_mul_choose_eq_descPochhammer_eval]

/-- Integer-parameter binomial-sum identity
$\hat S_{n,k}(-1, 2; r) = \sum_{j = \lfloor (2 - r) / 2 \rfloor}^{\lfloor (n + 2 - r) / 2 \rfloor}
\binom{n - j}{n - k} n! \binom{n + 1}{2j + r - 1}$ in $\mathbb{Z}$ for all $r \in \mathbb{Z}$
and $0 \le k \le n$. -/
theorem scaledGeneralizedStirling_neg_one_two_int_eq_sum {n k : ℕ} (hk : k ≤ n) (r : ℤ) :
    scaledGeneralizedStirling (-1 : ℤ) 2 r n k =
      ∑ j ∈ Finset.Icc ((2 - r) / 2) (((n : ℤ) + 2 - r) / 2),
        Ring.choose ((n : ℤ) - j) (n - k) * (n.factorial : ℤ) *
          ((n + 1).choose (2 * j + r - 1).toNat : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have hst := RingHom.map_generalizedStirling (Int.castRingHom ℚ) (-1) 2 r n k
  simp only [eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at hst
  have hsc : ((scaledGeneralizedStirling (-1 : ℤ) 2 r n k : ℤ) : ℚ) =
      scaledGeneralizedStirling (-1 : ℚ) 2 (r : ℚ) n k := by
    simp only [scaledGeneralizedStirling_def, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, hst]
  rw [hsc, maierSum_eq_scaledGeneralizedStirling_rat hk r, maierSum, Int.cast_sum]
  exact sum_congr rfl fun j _ ↦ by
    rw [Int.cast_mul, Int.cast_mul, intCast_ringChoose, Int.cast_natCast, Int.cast_natCast]

/-- Integer-parameter binomial-sum identity
$\hat S_{n,k}(-1, 2; r) = \sum_{j = \lfloor (2 - r) / 2 \rfloor}^{\lfloor (n + 2 - r) / 2 \rfloor}
\binom{n - j}{n - k} n! \binom{n + 1}{2j + r - 1}$ over any characteristic-zero field for all
$r \in \mathbb{Z}$ and $0 \le k \le n$. -/
theorem scaledGeneralizedStirling_neg_one_two_intCast_eq_sum {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hk : k ≤ n) (r : ℤ) :
    scaledGeneralizedStirling (-1 : K) 2 (r : K) n k =
      ∑ j ∈ Finset.Icc ((2 - r) / 2) (((n : ℤ) + 2 - r) / 2),
        Ring.choose (((n : ℤ) - j : ℤ) : K) (n - k) * (n.factorial : K) *
          ((n + 1).choose (2 * j + r - 1).toNat : K) := by
  have hz := congrArg (Int.castRingHom K) (scaledGeneralizedStirling_neg_one_two_int_eq_sum hk r)
  have hst := RingHom.map_generalizedStirling (Int.castRingHom K) (-1) 2 r n k
  simp only [map_neg, map_one, map_ofNat, eq_intCast] at hst
  have hsc : (Int.castRingHom K) (scaledGeneralizedStirling (-1 : ℤ) 2 r n k) =
      scaledGeneralizedStirling (-1 : K) 2 (r : K) n k := by
    simp only [scaledGeneralizedStirling_def, map_mul, map_pow, map_ofNat, map_natCast,
      eq_intCast, hst]
  rw [hsc, map_sum] at hz; rw [hz]
  exact sum_congr rfl fun j _ ↦ by
    simp only [map_mul, eq_intCast, intCast_ringChoose, Int.cast_natCast]

end MaierConjecture

/-! ### 5. Probabilists' Hermite polynomial identities and alternative summations -/

section HermiteIdentities

private lemma derivative_hermite_succ (m : ℕ) :
    derivative (Polynomial.hermite (m + 1)) = ((m + 1 : ℕ) : ℤ[X]) * Polynomial.hermite m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Polynomial.hermite_succ (m + 1), map_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_natCast, zero_mul, zero_add]
    have h1 := Polynomial.hermite_succ m; push_cast; linear_combination -((m : ℤ[X]) + 1) * h1

private lemma X_sq_sub_X_deriv_hermite_even (n k : ℕ) :
    (X ^ 2 + (n : ℤ[X])) * Polynomial.hermite (2 * k) -
      X * derivative (Polynomial.hermite (2 * k)) =
      Polynomial.hermite (2 * (k + 1)) +
        ((n + 2 * k + 1 : ℕ) : ℤ[X]) * Polynomial.hermite (2 * k) := by
  have hx (m : ℕ) : X * Polynomial.hermite (m + 1) =
      Polynomial.hermite (m + 2) + ((m + 1 : ℕ) : ℤ[X]) * Polynomial.hermite m := by
    have h := Polynomial.hermite_succ (m + 1); rw [derivative_hermite_succ] at h
    linear_combination -h
  cases k with
  | zero => simp [Polynomial.hermite_succ]; ring
  | succ k =>
    have h1 := hx (2 * k + 1); have h2 := hx (2 * k + 2)
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, derivative_hermite_succ (2 * k + 1)]
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, show 2 * k + 1 + 2 = 2 * k + 3 by ring] at h1
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by ring, show 2 * k + 2 + 2 = 2 * (k + 1 + 1) by ring] at h2
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]; push_cast at h1 h2 ⊢
    linear_combination X * h1 + h2

/-- Connection identity in $\mathbb{Z}[X]$ expanding $X^n \mathrm{He}_n(X)$ in even probabilists'
Hermite polynomials $\mathrm{He}_{2k}(X)$ with coefficients $S_{n,k}(-1, 2; 1)$. -/
theorem X_pow_mul_hermite_eq_sum_int (n : ℕ) :
    X ^ n * Polynomial.hermite n =
      ∑ k ∈ Finset.range (n + 1),
        C (generalizedStirling (-1 : ℤ) 2 1 n k) * Polynomial.hermite (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlhs : X ^ (n + 1) * Polynomial.hermite (n + 1) =
        (X ^ 2 + (n : ℤ[X])) * (X ^ n * Polynomial.hermite n) -
          X * derivative (X ^ n * Polynomial.hermite n) := by
      rw [Polynomial.hermite_succ, derivative_mul, derivative_X_pow]
      cases n with
      | zero => simp; ring
      | succ n => simp [pow_succ]; ring
    rw [hlhs, ih, map_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (X ^ 2 + (n : ℤ[X])) *
          (C (generalizedStirling (-1 : ℤ) 2 1 n k) * Polynomial.hermite (2 * k)) -
        X * derivative (C (generalizedStirling (-1 : ℤ) 2 1 n k) * Polynomial.hermite (2 * k)) =
        C (generalizedStirling (-1 : ℤ) 2 1 n k) * Polynomial.hermite (2 * (k + 1)) +
          C (((n + 2 * k + 1 : ℕ) : ℤ) * generalizedStirling (-1 : ℤ) 2 1 n k) *
            Polynomial.hermite (2 * k) := fun k _ ↦ by
      rw [derivative_C_mul, map_mul, map_natCast]
      linear_combination C (generalizedStirling (-1 : ℤ) 2 1 n k) *
        X_sq_sub_X_deriv_hermite_even n k
    rw [sum_congr rfl hterm, sum_add_distrib]
    let f1 (k : ℕ) : ℤ[X] :=
      C (if k = 0 then 0 else generalizedStirling (-1 : ℤ) 2 1 n (k - 1)) *
        Polynomial.hermite (2 * k)
    let f2 (k : ℕ) : ℤ[X] :=
      C (((n + 2 * k + 1 : ℕ) : ℤ) * generalizedStirling (-1 : ℤ) 2 1 n k) *
        Polynomial.hermite (2 * k)
    have hs1 : ∑ k ∈ Finset.range (n + 1),
        C (generalizedStirling (-1 : ℤ) 2 1 n k) * Polynomial.hermite (2 * (k + 1)) =
        ∑ k ∈ Finset.range (n + 2), f1 k := by symm; rw [sum_range_succ']; simp [f1]
    have hs2 : ∑ k ∈ Finset.range (n + 1), f2 k = ∑ k ∈ Finset.range (n + 2), f2 k := by
      rw [sum_range_succ _ (n + 1)]
      simp [f2, generalizedStirling_eq_zero_of_lt _ _ _ (Nat.lt_succ_self n)]
    rw [hs1, hs2, ← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
    dsimp [f1, f2]; rw [← add_mul, ← map_add]; congr 2
    cases k with
    | zero => simp only [↓reduceIte, zero_add, generalizedStirling_succ_zero]; push_cast; ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        generalizedStirling_succ_succ]; push_cast; ring

/-- Connection identity in $R[X]$ expanding $X^n \mathrm{He}_n(X)$ in even probabilists' Hermite
polynomials $\mathrm{He}_{2k}(X)$ with coefficients $S_{n,k}(-1, 2; 1)$. -/
theorem X_pow_mul_hermite_eq_sum {R : Type*} [CommRing R] (n : ℕ) :
    X ^ n * (Polynomial.hermite n).map (algebraMap ℤ R) =
      ∑ k ∈ Finset.range (n + 1),
        C (generalizedStirling (-1 : R) 2 1 n k) *
          (Polynomial.hermite (2 * k)).map (algebraMap ℤ R) := by
  have h := congrArg (Polynomial.map (algebraMap ℤ R)) (X_pow_mul_hermite_eq_sum_int n)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum] at h; rw [h]
  refine sum_congr rfl fun k _ ↦ ?_
  have hst := RingHom.map_generalizedStirling (algebraMap ℤ R) (-1) 2 1 n k
  simp only [map_neg, map_one, map_ofNat] at hst; rw [Polynomial.map_mul, Polynomial.map_C, hst]

/-- Pointwise evaluation of $z^n \mathrm{He}_n(z) = \sum_{k=0}^n S_{n,k}(-1, 2; 1)
\mathrm{He}_{2k}(z)$ for $z \in \mathbb{C}$. -/
theorem pow_mul_aeval_hermite_eq_sum (z : ℂ) (n : ℕ) :
    z ^ n * aeval z (Polynomial.hermite n) =
      ∑ k ∈ Finset.range (n + 1),
        generalizedStirling (-1 : ℂ) 2 1 n k * aeval z (Polynomial.hermite (2 * k)) := by
  have h := congrArg (Polynomial.evalRingHom z) (X_pow_mul_hermite_eq_sum (R := ℂ) n)
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_map, ← Polynomial.aeval_def, map_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Inverse Hermite connection identity in $R[X]$ expressing $\mathrm{He}_{2n}(X)$ as
$\sum_{k=0}^n (-1)^{n-k} S_{n,k}(-2, 1; 1) X^k \mathrm{He}_k(X)$. -/
theorem hermite_two_mul_eq_sum {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.hermite (2 * n)).map (algebraMap ℤ R) =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : R) ^ (n - k) * generalizedStirling (-2 : R) 1 1 n k) *
          (X ^ k * (Polynomial.hermite k).map (algebraMap ℤ R)) := by
  symm
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      C ((-1 : R) ^ (n - k) * generalizedStirling (-2 : R) 1 1 n k) *
        (X ^ k * (Polynomial.hermite k).map (algebraMap ℤ R)) =
      ∑ j ∈ Finset.range (n + 1),
        C (generalizedStirling (2 : R) (-1) (-1) n k * generalizedStirling (-1 : R) 2 1 k j) *
          (Polynomial.hermite (2 * j)).map (algebraMap ℤ R) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hhom := (generalizedStirling_homogeneity (-1 : R) (-2) 1 1 n k).symm
    simp only [neg_mul, one_mul, neg_neg] at hhom
    rw [hhom, X_pow_mul_hermite_eq_sum, mul_sum]
    have hsub : ∑ j ∈ Finset.range (k + 1),
        C (generalizedStirling (2 : R) (-1) (-1) n k) * (C (generalizedStirling (-1 : R) 2 1 k j) *
          (Polynomial.hermite (2 * j)).map (algebraMap ℤ R)) =
        ∑ j ∈ Finset.range (n + 1),
          C (generalizedStirling (2 : R) (-1) (-1) n k) *
            (C (generalizedStirling (-1 : R) 2 1 k j) *
              (Polynomial.hermite (2 * j)).map (algebraMap ℤ R)) :=
      sum_subset (range_mono (Nat.succ_le_succ hkn)) fun j _ hnot ↦ by
        rw [generalizedStirling_eq_zero_of_lt (-1 : R) 2 1 (by simp at hnot; omega), map_zero,
          zero_mul, mul_zero]
    rw [hsub]; exact sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← map_mul]
  rw [sum_congr rfl hexpand, sum_comm]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
        C (generalizedStirling (2 : R) (-1) (-1) n k * generalizedStirling (-1 : R) 2 1 k j) *
          (Polynomial.hermite (2 * j)).map (algebraMap ℤ R) =
      C (if n = j then (1 : R) else 0) * (Polynomial.hermite (2 * j)).map (algebraMap ℤ R) :=
    fun j _ ↦ by
      rw [← sum_mul, ← map_sum]
      have hinv := generalizedStirling_mul_inv (2 : R) (-1) (-1) n j
      rw [neg_neg] at hinv; rw [hinv]
  rw [sum_congr rfl hinner, sum_eq_single n]
  · simp
  · intro j _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, map_zero, zero_mul]
  · simp

/-- Pointwise evaluation of the inverse Hermite identity
$\mathrm{He}_{2n}(z) = \sum_{k=0}^n (-1)^{n-k} S_{n,k}(-2, 1; 1) z^k \mathrm{He}_k(z)$
for $z \in \mathbb{C}$. -/
theorem aeval_hermite_two_mul_eq_sum (z : ℂ) (n : ℕ) :
    aeval z (Polynomial.hermite (2 * n)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - k) * generalizedStirling (-2 : ℂ) 1 1 n k *
          (z ^ k * aeval z (Polynomial.hermite k)) := by
  have h := congrArg (Polynomial.evalRingHom z) (hermite_two_mul_eq_sum (R := ℂ) n)
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_map, ← Polynomial.aeval_def, map_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Alternating rising-factorial summation formula
$S_{n,k}(-1, 2; 1) = 2^{-k} \sum_{j=0}^k (-1)^{k-j}
\frac{(2j + 1)^{\overline{n}}}{j! (k - j)!}$. -/
theorem generalizedStirling_neg_one_two_one_eq_sum {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) :
    generalizedStirling (-1 : K) 2 1 n k =
      (2 : K) ^ (-(k : ℤ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * (ascPochhammer K n).eval (2 * (j : K) + 1) /
            ((j.factorial : K) * ((k - j).factorial : K)) := by
  have h := scaledGeneralizedStirling_eq_sum_choose (-1 : K) 2 1 n k
  rw [scaledGeneralizedStirling_def] at h
  have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero h2k (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  set S := ∑ j ∈ Finset.range (k + 1),
    (-1 : K) ^ (k - j) * (ascPochhammer K n).eval (2 * (j : K) + 1) /
      ((j.factorial : K) * ((k - j).factorial : K))
  rw [h, zpow_neg, zpow_natCast, show (2 : K) ^ k * (k.factorial : K) * (((2 : K) ^ k)⁻¹ * S) =
    ((2 : K) ^ k * ((2 : K) ^ k)⁻¹) * ((k.factorial : K) * S) by ring, mul_inv_cancel₀ h2k,
    one_mul, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hchoose : (k.choose j : K) * (j.factorial : K) * ((k - j).factorial : K) =
      (k.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [degenerateDescFactorial_neg_one_left]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))]
  rw [← hchoose]; ring

/-- Matrix factorization identity $S_{n,k}(-1, 2; r) = \sum_{j=k}^n \hat L_{n,j}^{(r)} B_{j,k}$
expressing $S_{n,k}(-1, 2; r)$ via unsigned $r$-Lah numbers and Bessel numbers of the second
kind. -/
theorem generalizedStirling_neg_one_two_eq_sum_unsignedRLah_mul_besselSecond {R : Type*}
    [CommRing R] (r : R) (n k : ℕ) :
    generalizedStirling (-1 : R) 2 r n k =
      ∑ j ∈ Finset.Icc k n, unsignedRLah r n j * besselSecond j k := by
  rcases lt_or_ge n k with hlt | hk
  · rw [generalizedStirling_eq_zero_of_lt _ _ _ hlt, Icc_eq_empty (by omega), sum_empty]
  · have hmul := (generalizedStirling_mul_matrix (-1 : R) 1 2 r 0 n k).symm
    rw [add_zero] at hmul; rw [hmul]; symm; simp only [unsignedRLah_apply, besselSecond_apply]
    refine sum_subset (fun j hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; omega)) fun j hj hnot ↦ ?_
    rw [mem_range] at hj; rw [mem_Icc] at hnot
    rw [generalizedStirling_eq_zero_of_lt _ _ _ (by omega : j < k), mul_zero]

/-- Positive-term factorial summation formula
$S_{n,k}(-1, 2; r) = \frac{n! (n + r - 1)!}{k!} \sum_{j=k}^n
\frac{2^{-(j-k)}}{(j + r - 1)! (n - j)!} \binom{k}{j - k}$ for positive integers $r \ge 1$. -/
theorem generalizedStirling_neg_one_two_natCast_eq_sum {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    generalizedStirling (-1 : K) 2 (r : K) n k =
      ((n.factorial : K) * ((n + r - 1).factorial : K) / (k.factorial : K)) *
        ∑ j ∈ Finset.Icc k n,
          (2 : K) ^ (-((j - k : ℕ) : ℤ)) /
            (((j + r - 1).factorial : K) * ((n - j).factorial : K)) *
            (k.choose (j - k) : K) := by
  rw [generalizedStirling_neg_one_two_eq_sum_unsignedRLah_mul_besselSecond, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rcases mem_Icc.mp hj with ⟨hkj, hjn⟩
  rw [unsignedRLah_apply, besselSecond_apply, generalizedStirling_neg_same_stride (1 : K),
    one_mul, risingStridedFactorial_one_left, generalizedStirling_one_two_zero hkj]
  have hpoch : (ascPochhammer K (n - j)).eval ((j : K) + (r : K)) *
      (((j + r - 1).factorial : K)) = ((n + r - 1).factorial : K) := by
    have hnat := congrArg (Nat.cast (R := K))
      (ascPochhammer_eval_natCast_mul_factorial (j + r) (n - j) (by omega))
    rw [show j + r + (n - j) - 1 = n + r - 1 by omega] at hnat
    simpa [← Polynomial.eval_map_apply, ascPochhammer_map, Nat.cast_add] using hnat
  have hchoose : (n.choose j : K) * (j.factorial : K) * ((n - j).factorial : K) =
      (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + r - 1)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))]
  linear_combination (k.choose (j - k) : K) *
    ((ascPochhammer K (n - j)).eval ((j : K) + (r : K)) * ((j + r - 1).factorial : K) * hchoose +
      (n.factorial : K) * hpoch)

/-- Positive-term summation formula
$S_{n,k}(-1, 2; 1) = \frac{(n!)^2}{k!} \sum_{j=k}^n \frac{2^{-(j-k)}}{j! (n - j)!}
\binom{k}{j - k}$. -/
theorem generalizedStirling_neg_one_two_one_eq_sum_pos {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) :
    generalizedStirling (-1 : K) 2 1 n k =
      ((n.factorial : K) ^ 2 / (k.factorial : K)) *
        ∑ j ∈ Finset.Icc k n,
          (2 : K) ^ (-((j - k : ℕ) : ℤ)) /
            ((j.factorial : K) * ((n - j).factorial : K)) *
            (k.choose (j - k) : K) := by
  simpa [sq] using generalizedStirling_neg_one_two_natCast_eq_sum (K := K) (le_refl 1) n k

end HermiteIdentities

end Papers.arxiv_2308_10332
