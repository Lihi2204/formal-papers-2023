module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.GaussSum

import TauCeti.Analysis.Fourier.ZMod

/-!
# Definitions and Basic Quantities for Mean Square Sums of Dirichlet $L$-Functions

This module defines the combinatorial, trigonometric, and character-sum quantities used in
Neha Elizabeth Thomas and K Vishnu Namboothiri, *A computable formula for evaluating the mean
square sum of $L$-functions* (`arXiv:2307.01889`, Sections 2–3), stated on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

1. **Exponential-derivative coefficients** (`alkanCoeff`, $A_{q,j}$): alternating binomial sums
   governing higher derivatives of $(e^w - 1)^{-1}$, together with their recurrence
   $A_{q+1, j} = -j A_{q,j} - (j - 1) A_{q, j-1}$, vanishing for $j > q + 1$, and boundary
   evaluation $A_{r-1, r} = (-1)^{r-1}(r - 1)!$.
2. **Gauss sums and character-weighted moments** (`gaussSumC`, `charWeightedMoment`): the
   complex-shifted Gauss sum $G(z, \chi) = \sum_{m=1}^k \chi(m) e^{2\pi i m z / k}$, its
   identification at integer shifts with Mathlib's `gaussSum`, and the power-weighted moment
   $S(m, \chi) = \sum_{j=1}^k (j / k)^m G(j, \chi)$.
3. **Coprime residue sine power sums** (`coprimeResidues`, `sinPowSum`): the reduced residue
   system $\{1 \le m \le k : \gcd(m, k) = 1\}$, positivity of $\sin(\pi m / k)$ for $k \ge 3$,
   the sine inverse-power sum $\mathrm{SIN}(n) = \sum_{(m, k) = 1} \sin(\pi m / k)^{-n}$, and the
   Euler-product form of Jordan's totient `ArithmeticFunction.jordanTotient`.
4. **Parity weight and closed-form mean-square kernel sums** (`evenParityWeight`, `sigma2Odd`,
   `sigma2Even`): the parity factor $E(\alpha)$ and the nested finite sums $\Sigma_2$ (for odd
   $r = 2h + 1$) and $\Sigma'_2$ (for even $r = 2h$).

## Main declarations

- `Papers.arxiv_2307_01889.alkanCoeff`: combinatorial coefficient $A_{q,j}$.
- `Papers.arxiv_2307_01889.gaussSumC`: shifted Gauss sum $G(z, \chi)$ for $z \in \mathbb{C}$.
- `Papers.arxiv_2307_01889.charWeightedMoment`: character-weighted moment $S(m, \chi)$.
- `Papers.arxiv_2307_01889.coprimeResidues`, `Papers.arxiv_2307_01889.sinPowSum`: reduced
  residue finset modulo $k$ and sine inverse-power sum $\mathrm{SIN}(n)$.
- `Papers.arxiv_2307_01889.evenParityWeight`: parity weight $E(\alpha)$.
- `Papers.arxiv_2307_01889.sigma2Odd`, `Papers.arxiv_2307_01889.sigma2Even`: nested finite
  sums $\Sigma_2$ and $\Sigma'_2$ appearing in the odd and even mean-square formulas.

## Source correspondence (`main.tex`, `arXiv:2307.01889`)

- Section 2 (Gauss sum, line 104): `gaussSumC`, `gaussSumC_intCast_eq_gaussSum`.
- Section 2 (Jordan totient, line 108): `jordanTotient_real_eq_mul_prod`.
- Section 2 (`\label{aqj}`, line 127): `alkanCoeff`, `alkanCoeff_pred_self`.
- Section 2 ($\mathrm{SIN}(n)$, line 134) & Section 3 (line 476): `coprimeResidues`, `sinPowSum`,
  `sinPowSum_zero`.
- Section 3 (`\label{sigma2}`, line 319): `sigma2Odd`.
- Section 3 (`\label{lem:sineevenpowersum}`, line 470): `evenParityWeight`.
- Section 3 (`\label{sigma2'}`, line 558): `sigma2Even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset Complex
open scoped Real

/-! ### 1. Exponential-derivative coefficients $A_{q,j}$ -/

section AlkanCoeff

/-- Combinatorial coefficient
$$A_{q,j} := \sum_{r=0}^{j-1} (-1)^{r + q} \binom{j - 1}{r} (j - r)^q$$
appearing in the $q$-th derivative of $(e^w - 1)^{-1}$. -/
def alkanCoeff (q j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range j, (-1 : ℤ) ^ (r + q) * (Nat.choose (j - 1) r : ℤ) * ((j - r : ℕ) : ℤ) ^ q

/-- Unfolded definition of `alkanCoeff`. -/
theorem alkanCoeff_def (q j : ℕ) :
    alkanCoeff q j =
      ∑ r ∈ Finset.range j,
        (-1 : ℤ) ^ (r + q) * (Nat.choose (j - 1) r : ℤ) * ((j - r : ℕ) : ℤ) ^ q :=
  rfl

/-- At $j = 0$, `alkanCoeff q 0 = 0`. -/
@[simp]
theorem alkanCoeff_zero_right (q : ℕ) : alkanCoeff q 0 = 0 := by
  simp [alkanCoeff_def]

/-- At $q = 0$ and $j = 1$, `alkanCoeff 0 1 = 1`. -/
theorem alkanCoeff_zero_one : alkanCoeff 0 1 = 1 := by
  simp [alkanCoeff_def]

/-- At $q = 0$ and $j \ge 2$, `alkanCoeff 0 j = 0` by alternating binomial sum. -/
theorem alkanCoeff_zero_of_two_le {j : ℕ} (hj : 2 ≤ j) : alkanCoeff 0 j = 0 := by
  rw [alkanCoeff_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := Int.alternating_sum_range_choose_of_ne (by omega : 1 + m ≠ 0)
  have heq : 2 + m = 1 + m + 1 := by omega
  rw [heq]
  simpa only [Nat.add_sub_cancel, pow_zero, mul_one, add_zero] using h

/-- At $j = 1$, `alkanCoeff q 1 = (-1)^q`. -/
@[simp]
theorem alkanCoeff_one_right (q : ℕ) : alkanCoeff q 1 = (-1 : ℤ) ^ q := by
  simp [alkanCoeff_def]

/-- Recurrence for $A_{q,j}$ when $2 \le j$:
$$A_{q+1, j} = -j A_{q, j} - (j - 1) A_{q, j - 1}.$$ -/
theorem alkanCoeff_succ_of_two_le (q : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    alkanCoeff (q + 1) j =
      -(j : ℤ) * alkanCoeff q j - ((j - 1 : ℕ) : ℤ) * alkanCoeff q (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hm_eq : 2 + m - 1 = m + 1 := by omega
  have hm_sub : m + 1 - 1 = m := by omega
  rw [alkanCoeff_def, alkanCoeff_def, alkanCoeff_def, hm_eq, hm_sub]
  have hsplit (r : ℕ) (hr : r ∈ Finset.range (2 + m)) :
      (-1 : ℤ) ^ (r + (q + 1)) * (Nat.choose (m + 1) r : ℤ) *
          ((2 + m - r : ℕ) : ℤ) ^ (q + 1) =
        -(2 + m : ℤ) *
            ((-1 : ℤ) ^ (r + q) * (Nat.choose (m + 1) r : ℤ) *
              ((2 + m - r : ℕ) : ℤ) ^ q) +
          (r : ℤ) *
            ((-1 : ℤ) ^ (r + q) * (Nat.choose (m + 1) r : ℤ) *
              ((2 + m - r : ℕ) : ℤ) ^ q) := by
    rw [Finset.mem_range] at hr
    have hle : r ≤ 2 + m := by omega
    have hexp : r + (q + 1) = (r + q) + 1 := by omega
    rw [pow_succ', Nat.cast_sub hle, hexp, pow_add _ (r + q) 1, pow_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_shift :
      ∑ r ∈ Finset.range (2 + m),
          (r : ℤ) * ((-1 : ℤ) ^ (r + q) * (Nat.choose (m + 1) r : ℤ) *
            ((2 + m - r : ℕ) : ℤ) ^ q) =
        -((m + 1 : ℕ) : ℤ) *
          ∑ s ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (s + q) * (Nat.choose m s : ℤ) * ((m + 1 - s : ℕ) : ℤ) ^ q := by
    have h2m : 2 + m = (m + 1) + 1 := by omega
    rw [h2m, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hchoose : ((s + 1) * Nat.choose (m + 1) (s + 1) : ℤ) =
        ((m + 1) * Nat.choose m s : ℤ) := by
      have hnat : (s + 1) * Nat.choose (m + 1) (s + 1) = (m + 1) * Nat.choose m s := by
        linarith [Nat.add_one_mul_choose_eq m s]
      exact_mod_cast hnat
    have hsub2 : m + 1 + 1 - (s + 1) = m + 1 - s := by omega
    rw [hsub2, show s + 1 + q = (s + q) + 1 by omega, pow_add _ (s + q) 1, pow_one]
    push_cast at hchoose ⊢
    calc
      ((s : ℤ) + 1) * ((-1 : ℤ) ^ (s + q) * (-1) * (Nat.choose (m + 1) (s + 1) : ℤ) *
          ((m + 1 - s : ℕ) : ℤ) ^ q)
        = -((((s : ℤ) + 1) * (Nat.choose (m + 1) (s + 1) : ℤ)) *
            ((-1 : ℤ) ^ (s + q) * ((m + 1 - s : ℕ) : ℤ) ^ q)) := by ring
      _ = -((((m : ℤ) + 1) * (Nat.choose m s : ℤ)) *
            ((-1 : ℤ) ^ (s + q) * ((m + 1 - s : ℕ) : ℤ) ^ q)) := by rw [hchoose]
      _ = -((m : ℤ) + 1) *
            ((-1 : ℤ) ^ (s + q) * (Nat.choose m s : ℤ) * ((m + 1 - s : ℕ) : ℤ) ^ q) := by ring
  rw [hsum_shift]
  push_cast
  ring

/-- Vanishing of `alkanCoeff q j` above the diagonal $j > q + 1$. -/
theorem alkanCoeff_eq_zero_of_lt {q j : ℕ} (h : q + 1 < j) : alkanCoeff q j = 0 := by
  induction q generalizing j with
  | zero => exact alkanCoeff_zero_of_two_le (by omega)
  | succ q ih =>
    rw [alkanCoeff_succ_of_two_le q (by omega), ih (by omega), ih (by omega)]
    ring

/-- Boundary evaluation $A_{r-1, r} = (-1)^{r-1} (r - 1)!$ for $r \ge 1$. -/
theorem alkanCoeff_pred_self {r : ℕ} (hr : 1 ≤ r) :
    alkanCoeff (r - 1) r = (-1 : ℤ) ^ (r - 1) * ((r - 1).factorial : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hm : 1 + m - 1 = m := by omega
  rw [hm]
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 1 + (m + 1) = m + 2 := by omega
    rw [hstep, alkanCoeff_succ_of_two_le m (by omega), alkanCoeff_eq_zero_of_lt (by omega)]
    have hsub : m + 2 - 1 = 1 + m := by omega
    rw [hsub, ih (by omega) (by omega), Nat.factorial_succ, pow_succ']
    push_cast
    ring

end AlkanCoeff

/-! ### 2. Shifted Gauss sums $G(z, \chi)$ and character-weighted moments $S(m, \chi)$ -/

section GaussAndMoment

/-- The shifted Gauss sum
$$G(z, \chi) := \sum_{m=1}^k \chi(m) e^{2\pi i m z / k}$$
for a complex Dirichlet character $\chi$ modulo $k$ and $z \in \mathbb{C}$. -/
noncomputable def gaussSumC {k : ℕ} (z : ℂ) (χ : DirichletCharacter ℂ k) : ℂ :=
  ∑ m ∈ Finset.Icc 1 k, χ m * Complex.exp (2 * Real.pi * Complex.I * m * z / k)

/-- Unfolded definition of `gaussSumC`. -/
theorem gaussSumC_def {k : ℕ} (z : ℂ) (χ : DirichletCharacter ℂ k) :
    gaussSumC z χ =
      ∑ m ∈ Finset.Icc 1 k, χ m * Complex.exp (2 * Real.pi * Complex.I * m * z / k) :=
  rfl

/-- At an integer shift $z = j$ and modulus $k \ge 2$, `gaussSumC j χ` agrees with the sum over
`Finset.Icc 1 (k - 1)` (since $\chi(k) = 0$). -/
theorem gaussSumC_intCast_eq_Icc_pred {k : ℕ} (hk : 2 ≤ k) (j : ℤ) (χ : DirichletCharacter ℂ k) :
    gaussSumC j χ =
      ∑ m ∈ Finset.Icc 1 (k - 1), χ m * Complex.exp (2 * Real.pi * Complex.I * m * j / k) := by
  rw [gaussSumC_def]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp; omega)]
  have hχk : χ (k : ℕ) = 0 := by
    have : ((k : ℕ) : ZMod k) = 0 := ZMod.natCast_self k
    rw [this]
    exact χ.map_zero' (by omega)
  rw [hχk, zero_mul, zero_add]

/-- Identification of `gaussSumC (j : ℂ) χ` with Mathlib's
`gaussSum χ (AddChar.mulShift ZMod.stdAddChar (j : ZMod k))` for any $k \ge 2$ and
$j \in \mathbb{Z}$. -/
theorem gaussSumC_intCast_eq_gaussSum {k : ℕ} [NeZero k] (hk : 2 ≤ k) (j : ℤ)
    (χ : DirichletCharacter ℂ k) :
    gaussSumC j χ = gaussSum χ (AddChar.mulShift ZMod.stdAddChar (j : ZMod k)) := by
  rw [gaussSumC_intCast_eq_Icc_pred hk j χ]
  dsimp only [gaussSum]
  have hsum_zmod :
      ∑ x : ZMod k, χ x * (AddChar.mulShift ZMod.stdAddChar (j : ZMod k)) x =
        ∑ m ∈ Finset.range k, χ m * (AddChar.mulShift ZMod.stdAddChar (j : ZMod k)) m := by
    refine Finset.sum_bij (fun (x : ZMod k) _ ↦ x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ h
      exact ZMod.val_injective k h
    · intro m hm
      refine ⟨(m : ZMod k), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩
    · intro x _
      rw [ZMod.natCast_zmod_val]
  rw [hsum_zmod]
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : χ (0 : ℕ) * (AddChar.mulShift ZMod.stdAddChar (j : ZMod k)) (0 : ℕ) = 0 := by
    simp [χ.map_zero' (by omega)]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AddChar.mulShift_apply]
  have harg : (j : ZMod k) * (m : ZMod k) = (((m : ℤ) * j : ℤ) : ZMod k) := by
    push_cast
    ring
  rw [harg, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- The character-weighted moment
$$S(m, \chi) := \sum_{j=1}^k \left(\frac{j}{k}\right)^m G(j, \chi)$$
appearing in Alkan's special-value formula for $L(r, \chi)$. -/
noncomputable def charWeightedMoment {k : ℕ} (m : ℕ) (χ : DirichletCharacter ℂ k) : ℂ :=
  ∑ j ∈ Finset.Icc 1 k, ((j : ℂ) / k) ^ m * gaussSumC j χ

/-- Unfolded definition of `charWeightedMoment`. -/
theorem charWeightedMoment_def {k : ℕ} (m : ℕ) (χ : DirichletCharacter ℂ k) :
    charWeightedMoment m χ =
      ∑ j ∈ Finset.Icc 1 k, ((j : ℂ) / k) ^ m * gaussSumC j χ :=
  rfl

/-- For $k \ge 3$ and any Dirichlet character $\chi$ modulo $k$, $S(0, \chi) = 0$. -/
theorem charWeightedMoment_zero_eq_zero {k : ℕ} (hk : 3 ≤ k) (χ : DirichletCharacter ℂ k) :
    charWeightedMoment 0 χ = 0 := by
  let _ : NeZero k := ⟨by omega⟩
  rw [charWeightedMoment_def]
  simp only [pow_zero, one_mul, gaussSumC_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  by_cases hmk : m = k
  · subst hmk
    have hzero : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    rw [hzero, χ.map_zero' (by omega)]
    simp
  · rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.Icc 1 k,
        Complex.exp (2 * Real.pi * Complex.I * m * j / k) = 0 := by
      let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / k)
      have hw_ne : w ≠ 1 := by
        intro hw1
        rw [Complex.exp_eq_one_iff] at hw1
        obtain ⟨n, hn⟩ := hw1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul : (m : ℂ) = n * k := by
          have : (2 * Real.pi * Complex.I * m / k : ℂ) = n * (2 * Real.pi * Complex.I) := hn
          field_simp at this
          linear_combination this
        have hmul_int : (m : ℤ) = n * k := by exact_mod_cast hmul
        have hdiv : (k : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
        have hdiv_nat : k ∣ m := Int.ofNat_dvd.mp hdiv
        have hle := Nat.le_of_dvd (by omega) hdiv_nat
        omega
      have hterm (j : ℕ) :
          Complex.exp (2 * Real.pi * Complex.I * m * j / k) = w ^ j := by
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      simp_rw [hterm]
      have hIcc_range : ∑ j ∈ Finset.Icc 1 k, w ^ j = w * ∑ j ∈ Finset.range k, w ^ j := by
        have h1 : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
        rw [h1, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
      rw [hIcc_range, geom_sum_eq hw_ne]
      have hwk : w ^ k = 1 := by
        rw [← Complex.exp_nat_mul]
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : (k : ℂ) * (2 * Real.pi * Complex.I * m / k) =
            ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hwk, sub_self, zero_div, mul_zero]
    rw [hgeom, mul_zero]

end GaussAndMoment

/-! ### 3. Coprime residue sine power sums and Jordan totient Euler product -/

section SineAndJordan

/-- The reduced residue system $\{1 \le m \le k : \gcd(m, k) = 1\}$. -/
def coprimeResidues (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun m ↦ Nat.Coprime m k)

/-- Unfolded definition of `coprimeResidues`. -/
theorem coprimeResidues_def (k : ℕ) :
    coprimeResidues k = (Finset.Icc 1 k).filter (fun m ↦ Nat.Coprime m k) :=
  rfl

/-- Membership characterization for `coprimeResidues k`. -/
@[simp, grind =]
theorem mem_coprimeResidues_iff {k m : ℕ} :
    m ∈ coprimeResidues k ↔ 1 ≤ m ∧ m ≤ k ∧ Nat.Coprime m k := by
  simp [coprimeResidues_def, and_assoc]

/-- For $k \ge 1$, the cardinality of `coprimeResidues k` is Euler's totient $\varphi(k)$. -/
theorem card_coprimeResidues_eq_totient {k : ℕ} (hk : 1 ≤ k) :
    (coprimeResidues k).card = k.totient := by
  rw [coprimeResidues_def, Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun m _ ↦ m % k) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt m (by omega), ?_⟩
    have hcop : Nat.Coprime (m % k + m / k * k) k := by
      rw [mul_comm, Nat.mod_add_div]
      exact hm.2
    exact ((Nat.coprime_add_mul_right_left (m % k) k (m / k)).mp hcop).symm
  · intro m₁ hm₁ m₂ hm₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    rcases eq_or_lt_of_le hm₁.1.2 with rfl | hlt₁ <;>
      rcases eq_or_lt_of_le hm₂.1.2 with rfl | hlt₂
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at hmod
      omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt₁] at hmod
      omega
    · rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rcases eq_or_ne a 0 with rfl | ha0
    · have hk1 : k = 1 := (Nat.coprime_zero_right k).mp ha.2
      subst hk1
      exact ⟨1, by simp, Nat.mod_self 1⟩
    · refine ⟨a, ?_, Nat.mod_eq_of_lt ha.1⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ha.2.symm⟩

/-- For $k \ge 3$ and $m \in \mathrm{coprimeResidues}(k)$, we have $1 \le m \le k - 1$ and hence
$0 < \sin(\pi m / k)$. -/
theorem sin_pi_mul_div_pos {k m : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k) :
    0 < Real.sin (Real.pi * m / k) := by
  rw [mem_coprimeResidues_iff] at hm
  have hmk : m ≠ k := by
    rintro rfl
    rw [Nat.coprime_self] at hm
    omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_lt : (m : ℝ) < k := Nat.cast_lt.mpr (by omega)
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · exact div_pos (mul_pos Real.pi_pos hm_pos) hk_pos
  · rw [div_lt_iff₀ hk_pos]
    nlinarith [Real.pi_pos]

/-- For $k \ge 3$ and $m \in \mathrm{coprimeResidues}(k)$, $\sin(\pi m / k) \neq 0$. -/
theorem sin_pi_mul_div_ne_zero {k m : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k) :
    Real.sin (Real.pi * m / k) ≠ 0 :=
  (sin_pi_mul_div_pos hk hm).ne'

/-- The sine inverse-power sum
$$\mathrm{SIN}(n) := \sum_{\substack{1 \le m \le k \\ (m, k) = 1}} \frac{1}{\sin(\pi m / k)^n}$$
introduced in Section 2 of `arXiv:2307.01889`. -/
noncomputable def sinPowSum (k n : ℕ) : ℝ :=
  ∑ m ∈ coprimeResidues k, 1 / (Real.sin (Real.pi * m / k)) ^ n

/-- Unfolded definition of `sinPowSum`. -/
theorem sinPowSum_def (k n : ℕ) :
    sinPowSum k n = ∑ m ∈ coprimeResidues k, 1 / (Real.sin (Real.pi * m / k)) ^ n :=
  rfl

/-- At $n = 0$ and $k \ge 1$, $\mathrm{SIN}(0) = \varphi(k)$. -/
@[simp]
theorem sinPowSum_zero {k : ℕ} (hk : 1 ≤ k) : sinPowSum k 0 = k.totient := by
  rw [sinPowSum_def]
  simp [card_coprimeResidues_eq_totient hk]

/-- For $k \ge 3$, $\mathrm{SIN}(n) > 0$. -/
theorem sinPowSum_pos {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : 0 < sinPowSum k n := by
  rw [sinPowSum_def]
  refine Finset.sum_pos (fun m hm ↦ ?_) ⟨1, mem_coprimeResidues_iff.mpr ⟨le_rfl, by omega,
    Nat.coprime_one_left k⟩⟩
  exact one_div_pos.mpr (pow_pos (sin_pi_mul_div_pos hk hm) n)

/-- Euler-product formula for Jordan's totient $J_r(k)$ in $\mathbb{R}$ for $k \ge 1$:
$$J_r(k) = k^r \prod_{p \mid k,\, p \text{ prime}} \left(1 - \frac{1}{p^r}\right).$$ -/
theorem jordanTotient_real_eq_mul_prod (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (ArithmeticFunction.jordanTotient r k : ℝ) =
      (k : ℝ) ^ r * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ r) := by
  have hk0 : k ≠ 0 := by omega
  have hmult := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (f := ArithmeticFunction.jordanTotient r) (ArithmeticFunction.isMultiplicative_jordanTotient r)
    hk0
  have hfac : (k : ℝ) ^ r = ∏ p ∈ k.primeFactors, (p : ℝ) ^ (r * k.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk0]
    rw [Finsupp.prod, Nat.cast_prod, ← Finset.prod_pow, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hmult, hfac, Finsupp.prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv_ne : k.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have h1le : 1 ≤ k.factorization p := Nat.one_le_iff_ne_zero.mpr hv_ne
  rw [ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime hv_ne]
  have hpk_le : 1 ≤ p ^ r := Nat.one_le_pow r p hp_prime.pos
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hpk_le, Nat.cast_pow, Nat.cast_one]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hpr_ne : (p : ℝ) ^ r ≠ 0 := pow_ne_zero r hp_ne
  have hexp : r * k.factorization p = r * (k.factorization p - 1) + r := by
    calc
      r * k.factorization p = r * ((k.factorization p - 1) + 1) := by
        rw [Nat.sub_add_cancel h1le]
      _ = r * (k.factorization p - 1) + r := by ring
  rw [hexp, pow_add]
  field_simp

end SineAndJordan

/-! ### 4. Parity weight $E(\alpha)$ and nested finite sums $\Sigma_2, \Sigma'_2$ -/

section NestedSums

/-- The parity weight
$$E(\alpha) := \begin{cases} \alpha & \text{if } \alpha \text{ is even}, \\
1 & \text{if } \alpha \text{ is odd} \end{cases}$$
defined in Lemma 3.3. -/
def evenParityWeight (α : ℕ) : ℕ :=
  if Even α then α else 1

/-- Unfolded definition of `evenParityWeight`. -/
theorem evenParityWeight_def (α : ℕ) : evenParityWeight α = if Even α then α else 1 :=
  rfl

/-- On even $\alpha$, `evenParityWeight α = α`. -/
@[simp]
theorem evenParityWeight_of_even {α : ℕ} (hα : Even α) : evenParityWeight α = α :=
  ite_eq_left hα

/-- On odd $\alpha$, `evenParityWeight α = 1`. -/
@[simp]
theorem evenParityWeight_of_odd {α : ℕ} (hα : Odd α) : evenParityWeight α = 1 :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hα)

/-- The nested finite sum $\Sigma_2$ (Equation `(17)`, line 319) appearing in
the odd mean-square formula for $\sum_{\chi \text{ odd}} |L(2h + 1, \chi)|^2$. -/
noncomputable def sigma2Odd (k h : ℕ) : ℝ :=
  ∑ q₁ ∈ Finset.Icc 0 (2 * h),
    ∑ q₂ ∈ Finset.Icc 0 (2 * h),
      ∑ j ∈ Finset.Icc 1 (2 * h + 1 - q₁),
        ∑ s ∈ Finset.Icc 1 (2 * h + 1 - q₂),
          ∑ α ∈ Finset.Icc 1 (2 * h + 2 - q₁ - j),
            (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
              (Nat.choose (2 * h + 1 - q₁) j : ℝ) * (Nat.choose (2 * h + 1 - q₂) s : ℝ) *
              (k : ℝ) ^ (-(4 * h + 2 : ℤ) + q₁ + q₂ + j + s) *
              (alkanCoeff (2 * h + 1 - q₁ - j) α : ℝ) *
              ((∑ β ∈ (Finset.Icc 1 (2 * h + 2 - q₂ - s)).filter (fun β ↦ Even (α + β)),
                  ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                    ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                      (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                        (alkanCoeff (2 * h + 1 - q₂ - s) β : ℝ) *
                        (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((α + β - 2 * c).factorial : ℝ))) *
                        (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                        sinPowSum k (α + β - 2 * d)) +
               (∑ β ∈ (Finset.Icc 1 (2 * h + 2 - q₂ - s)).filter (fun β ↦ ¬ Even (α + β)),
                  ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                    ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                      (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                        (alkanCoeff (2 * h + 1 - q₂ - s) β : ℝ) *
                        (((α + β - e - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α + β - 2 * e - 1).factorial : ℝ))) *
                        (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                        sinPowSum k (α + β - 2 * f - 1)))

/-- Unfolded definition of `sigma2Odd`. -/
theorem sigma2Odd_def (k h : ℕ) :
    sigma2Odd k h =
      ∑ q₁ ∈ Finset.Icc 0 (2 * h),
        ∑ q₂ ∈ Finset.Icc 0 (2 * h),
          ∑ j ∈ Finset.Icc 1 (2 * h + 1 - q₁),
            ∑ s ∈ Finset.Icc 1 (2 * h + 1 - q₂),
              ∑ α ∈ Finset.Icc 1 (2 * h + 2 - q₁ - j),
                (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
                  (Nat.choose (2 * h + 1) q₁ : ℝ) * (Nat.choose (2 * h + 1) q₂ : ℝ) *
                  (Nat.choose (2 * h + 1 - q₁) j : ℝ) * (Nat.choose (2 * h + 1 - q₂) s : ℝ) *
                  (k : ℝ) ^ (-(4 * h + 2 : ℤ) + q₁ + q₂ + j + s) *
                  (alkanCoeff (2 * h + 1 - q₁ - j) α : ℝ) *
                  ((∑ β ∈ (Finset.Icc 1 (2 * h + 2 - q₂ - s)).filter (fun β ↦ Even (α + β)),
                      ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                        ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                          (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                            (alkanCoeff (2 * h + 1 - q₂ - s) β : ℝ) *
                            (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                              ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                                ((α + β - 2 * c).factorial : ℝ))) *
                            (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                            sinPowSum k (α + β - 2 * d)) +
                   (∑ β ∈ (Finset.Icc 1 (2 * h + 2 - q₂ - s)).filter (fun β ↦ ¬ Even (α + β)),
                      ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                        ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                          (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                            (alkanCoeff (2 * h + 1 - q₂ - s) β : ℝ) *
                            (((α + β - e - 1).factorial : ℝ) /
                              ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                                ((α + β - 2 * e - 1).factorial : ℝ))) *
                            (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                            sinPowSum k (α + β - 2 * f - 1))) :=
  rfl

/-- The nested finite sum $\Sigma'_2$ (Equation `(26)`, line 558) appearing in
the even mean-square formula for $\sum_{\chi \text{ even}} |L(2h, \chi)|^2$, obtained from
$\Sigma_2$ by replacing $2h + 1$ with $2h$ and restricting $q_1, q_2 \le 2h - 2$. -/
noncomputable def sigma2Even (k h : ℕ) : ℝ :=
  ∑ q₁ ∈ Finset.Icc 0 (2 * h - 2),
    ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
      ∑ j ∈ Finset.Icc 1 (2 * h - q₁),
        ∑ s ∈ Finset.Icc 1 (2 * h - q₂),
          ∑ α ∈ Finset.Icc 1 (2 * h - q₁ - j + 1),
            (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
              (Nat.choose (2 * h - q₁) j : ℝ) * (Nat.choose (2 * h - q₂) s : ℝ) *
              (k : ℝ) ^ (-(4 * h : ℤ) + q₁ + q₂ + j + s) *
              (alkanCoeff (2 * h - q₁ - j) α : ℝ) *
              ((∑ β ∈ (Finset.Icc 1 (2 * h - q₂ - s + 1)).filter (fun β ↦ Even (α + β)),
                  ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                    ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                      (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                        (alkanCoeff (2 * h - q₂ - s) β : ℝ) *
                        (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((α + β - 2 * c).factorial : ℝ))) *
                        (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                        sinPowSum k (α + β - 2 * d)) +
               (∑ β ∈ (Finset.Icc 1 (2 * h - q₂ - s + 1)).filter (fun β ↦ ¬ Even (α + β)),
                  ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                    ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                      (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                        (alkanCoeff (2 * h - q₂ - s) β : ℝ) *
                        (((α + β - e - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α + β - 2 * e - 1).factorial : ℝ))) *
                        (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                        sinPowSum k (α + β - 2 * f - 1)))

/-- Unfolded definition of `sigma2Even`. -/
theorem sigma2Even_def (k h : ℕ) :
    sigma2Even k h =
      ∑ q₁ ∈ Finset.Icc 0 (2 * h - 2),
        ∑ q₂ ∈ Finset.Icc 0 (2 * h - 2),
          ∑ j ∈ Finset.Icc 1 (2 * h - q₁),
            ∑ s ∈ Finset.Icc 1 (2 * h - q₂),
              ∑ α ∈ Finset.Icc 1 (2 * h - q₁ - j + 1),
                (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
                  (Nat.choose (2 * h) q₁ : ℝ) * (Nat.choose (2 * h) q₂ : ℝ) *
                  (Nat.choose (2 * h - q₁) j : ℝ) * (Nat.choose (2 * h - q₂) s : ℝ) *
                  (k : ℝ) ^ (-(4 * h : ℤ) + q₁ + q₂ + j + s) *
                  (alkanCoeff (2 * h - q₁ - j) α : ℝ) *
                  ((∑ β ∈ (Finset.Icc 1 (2 * h - q₂ - s + 1)).filter (fun β ↦ Even (α + β)),
                      ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                        ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                          (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                            (alkanCoeff (2 * h - q₂ - s) β : ℝ) *
                            (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                              ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                                ((α + β - 2 * c).factorial : ℝ))) *
                            (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                            sinPowSum k (α + β - 2 * d)) +
                   (∑ β ∈ (Finset.Icc 1 (2 * h - q₂ - s + 1)).filter (fun β ↦ ¬ Even (α + β)),
                      ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                        ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                          (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                            (alkanCoeff (2 * h - q₂ - s) β : ℝ) *
                            (((α + β - e - 1).factorial : ℝ) /
                              ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                                ((α + β - 2 * e - 1).factorial : ℝ))) *
                            (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                            sinPowSum k (α + β - 2 * f - 1))) :=
  rfl

end NestedSums

end Papers.arxiv_2307_01889
