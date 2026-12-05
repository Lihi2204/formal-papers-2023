module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Log-Concavity of Infinite Product and Infinite Sum Generating Functions", arXiv:2302.13327
   (v1), https://arxiv.org/abs/2302.13327v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Log-Concavity of Infinite Product and Sum Generating Functions

This module defines the arithmetic weight sequences $\sigma_d$ and $\psi_d$, the Möbius-inverted
weights $\alpha(n) = \sum_{\ell \mid n} \mu(\ell) g(n/\ell)$, the geometric and exponential
generating power series and their coefficient sequences $q^g(n)$ and $p^g(n)$, exception sets
$E^a$ via `IsStrictLogConvexAt`, composition products, and the degree thresholds $D^g(n)$,
$D^\psi(n)$, and $D^\sigma(n)$, together with foundational `@[simp]` and positivity APIs.

## Main declarations

- `sigmaSeq`, `psiSeq`: divisor-sum and power weight sequences $\sigma_d(n)$ and $\psi_d(n)$.
- `alphaSeq`: Möbius transform $\alpha(n) = \sum_{\ell \mid n} \mu(\ell) g(n/\ell)$.
- `geomGenSeries`, `geomCoeff`: geometric generating function
  $(1 - \sum_{n \ge 1} g(n) t^n)^{-1}$ and its coefficients $q^g(n)$, with recurrence and
  lower bounds.
- `expGenSeries`, `expCoeff`, `eulerFactor`: exponential generating function
  $\exp(\sum_{n \ge 1} g(n) t^n / n)$, its coefficients $p^g(n)$, and formal factors
  $(1 - t^n)^r$.
- `exceptionSet`: log-concavity exception set $E^a = \{n \mid \mathrm{IsStrictLogConvexAt}~a~n\}$.
- `compProd`: product of parts of an integer composition.
- `thresholdD`, `thresholdPsi`, `thresholdSigma`: explicit degree thresholds $D^g(n)$,
  $D^\psi(n)$, and $D^\sigma(n)$.

## Source correspondence

- `main.tex`:
  - Abstract & Section 1:
    `sigmaSeq`, `psiSeq`, `alphaSeq`, `geomGenSeries`, `geomCoeff`, `expGenSeries`, `expCoeff`,
    `eulerFactor`, `exceptionSet`.
  - Section 1.3: `thresholdD`, `thresholdPsi`, `thresholdSigma`.

## Formalization notes

None in the definitions (see `README.md` for Lemmas 2.1 and 2.2).
-/

public section

namespace Papers.arxiv_2302_13327

open ArithmeticFunction PowerSeries

/-! ### 1. Arithmetic Weight Sequences and Möbius Transform -/

/-- Divisor-sum weight sequence $\sigma_d(n) = \sum_{\ell \mid n} \ell^d$ valued in $\mathbb{R}$. -/
def sigmaSeq (d n : ℕ) : ℝ := (ArithmeticFunction.sigma d n : ℝ)

/-- Definitional equation for `sigmaSeq`. -/
lemma sigmaSeq_def (d n : ℕ) : sigmaSeq d n = (ArithmeticFunction.sigma d n : ℝ) := (rfl)

@[simp, grind =]
lemma sigmaSeq_apply (d n : ℕ) : sigmaSeq d n = ∑ l ∈ n.divisors, (l : ℝ) ^ d := by
  simp [sigmaSeq, ArithmeticFunction.sigma_apply]

/-- Value of $\sigma_d(0) = 0$. -/
lemma sigmaSeq_zero (d : ℕ) : sigmaSeq d 0 = 0 := by simp [sigmaSeq]

/-- Value of $\sigma_d(1) = 1$. -/
lemma sigmaSeq_one (d : ℕ) : sigmaSeq d 1 = 1 := by simp [sigmaSeq]

/-- Positivity of $\sigma_d(n)$ for $n \ge 1$. -/
lemma sigmaSeq_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < sigmaSeq d n := by
  have hd : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hle : (1 : ℝ) ≤ sigmaSeq d n := by
    rw [sigmaSeq_apply]
    simpa using Finset.single_le_sum (f := fun l : ℕ ↦ (l : ℝ) ^ d)
      (fun _ _ ↦ by positivity) hd
  linarith

/-- Lower bound $n^d \le \sigma_d(n)$ for $n \ge 1$. -/
lemma pow_le_sigmaSeq (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ d ≤ sigmaSeq d n := by
  rw [sigmaSeq_apply]
  exact Finset.single_le_sum (f := fun l : ℕ ↦ (l : ℝ) ^ d)
    (fun _ _ ↦ by positivity) (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

/-- Upper bound $\sigma_0(n) \le n$ for all $n$. -/
lemma sigmaSeq_zero_le (n : ℕ) : sigmaSeq 0 n ≤ n := by
  rw [sigmaSeq_apply]
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.card_divisors_le_self n

/-- Power weight sequence $\psi_d(n) = n^d$ valued in $\mathbb{R}$. -/
def psiSeq (d n : ℕ) : ℝ := (n : ℝ) ^ d

/-- Definitional equation for `psiSeq`. -/
lemma psiSeq_def (d n : ℕ) : psiSeq d n = (n : ℝ) ^ d := (rfl)

@[simp, grind =]
lemma psiSeq_apply (d n : ℕ) : psiSeq d n = (n : ℝ) ^ d := (rfl)

/-- Value of $\psi_d(1) = 1$. -/
lemma psiSeq_one (d : ℕ) : psiSeq d 1 = 1 := by simp [psiSeq]

/-- Positivity of $\psi_d(n)$ for $n \ge 1$. -/
lemma psiSeq_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < psiSeq d n := by
  rw [psiSeq_apply]; positivity

/-- Möbius-inverted sequence $\alpha(n) = \sum_{\ell \mid n} \mu(\ell) g(n / \ell)$. -/
def alphaSeq (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ n.divisors, (ArithmeticFunction.moebius l : ℝ) * g (n / l)

/-- Definitional equation for `alphaSeq`. -/
lemma alphaSeq_def (g : ℕ → ℝ) (n : ℕ) :
    alphaSeq g n = ∑ l ∈ n.divisors, (ArithmeticFunction.moebius l : ℝ) * g (n / l) := (rfl)

@[simp]
lemma alphaSeq_zero (g : ℕ → ℝ) : alphaSeq g 0 = 0 := by simp [alphaSeq]

@[simp]
lemma alphaSeq_one (g : ℕ → ℝ) : alphaSeq g 1 = g 1 := by simp [alphaSeq]

/-- Möbius inversion identity: $\sum_{d \mid n} \alpha(d) = g(n)$ for $n \ge 1$. -/
lemma sum_divisors_alphaSeq (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, alphaSeq g d = g n := by
  have hiff := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := alphaSeq g) (g := g)).mpr
  refine hiff ?_ n (by omega)
  intro m _
  rw [Nat.sum_divisorsAntidiagonal (fun x y ↦ (ArithmeticFunction.moebius x : ℝ) * g y)]
  exact (alphaSeq_def g m).symm

/-! ### 2. Geometric and Exponential Generating Series -/

/-- Formal geometric generating series $(1 - \sum_{n \ge 1} g(n) t^n)^{-1} \in
\mathbb{R}\llbracket t \rrbracket$. -/
noncomputable def geomGenSeries (g : ℕ → ℝ) : PowerSeries ℝ :=
  (1 - PowerSeries.mk fun n ↦ if n = 0 then 0 else g n)⁻¹

/-- Definitional equation for `geomGenSeries`. -/
lemma geomGenSeries_def (g : ℕ → ℝ) :
    geomGenSeries g = (1 - PowerSeries.mk fun n ↦ if n = 0 then 0 else g n)⁻¹ := (rfl)

private lemma constantCoeff_one_sub_mk_pos (g : ℕ → ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.mk fun n ↦ if n = 0 then 0 else g n) = 1 := by
  simp

/-- Defining relation $(1 - \sum_{n \ge 1} g(n) t^n) \cdot \mathrm{geomGenSeries}(g) = 1$. -/
lemma one_sub_mk_mul_geomGenSeries (g : ℕ → ℝ) :
    (1 - PowerSeries.mk fun n ↦ if n = 0 then 0 else g n) * geomGenSeries g = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_one_sub_mk_pos]; exact one_ne_zero)

/-- Geometric generating sequence $q^g(n) = [t^n] (1 - \sum_{m \ge 1} g(m) t^m)^{-1}$. -/
noncomputable def geomCoeff (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (geomGenSeries g)

/-- Definitional equation for `geomCoeff`. -/
lemma geomCoeff_def (g : ℕ → ℝ) (n : ℕ) :
    geomCoeff g n = PowerSeries.coeff n (geomGenSeries g) := (rfl)

@[simp]
lemma geomCoeff_zero (g : ℕ → ℝ) : geomCoeff g 0 = 1 := by
  rw [geomCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, geomGenSeries_def,
    PowerSeries.constantCoeff_inv, constantCoeff_one_sub_mk_pos, inv_one]

/-- Recurrence $q^g(n + 1) = \sum_{m = 1}^{n + 1} g(m) q^g(n + 1 - m)$. -/
lemma geomCoeff_succ (g : ℕ → ℝ) (n : ℕ) :
    geomCoeff g (n + 1) = ∑ m ∈ Finset.Icc 1 (n + 1), g m * geomCoeff g (n + 1 - m) := by
  have hmul := congrArg (PowerSeries.coeff (n + 1)) (one_sub_mk_mul_geomGenSeries g)
  rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_mul, one_mul, map_sub,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x (PowerSeries.mk fun k ↦ if k = 0 then 0 else g k) *
        PowerSeries.coeff y (geomGenSeries g)),
    sub_eq_zero] at hmul
  rw [geomCoeff_def, hmul, Finset.sum_range_succ']
  have hzero : PowerSeries.coeff 0 (PowerSeries.mk fun k ↦ if k = 0 then (0 : ℝ) else g k) *
      PowerSeries.coeff (n + 1 - 0) (geomGenSeries g) = 0 := by simp
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk; simp [Finset.mem_Icc]; omega
  · intro k₁ _ k₂ _ h; omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; simp [geomCoeff_def]

@[simp]
lemma geomCoeff_one (g : ℕ → ℝ) : geomCoeff g 1 = g 1 := by
  rw [geomCoeff_succ]; simp

/-- Degree-$2$ value $q^g(2) = g(1)^2 + g(2)$. -/
lemma geomCoeff_two (g : ℕ → ℝ) : geomCoeff g 2 = g 1 ^ 2 + g 2 := by
  rw [geomCoeff_succ, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  simp [sq]

/-- Degree-$3$ value $q^g(3) = g(1)^3 + 2 g(1) g(2) + g(3)$. -/
lemma geomCoeff_three (g : ℕ → ℝ) :
    geomCoeff g 3 = g 1 ^ 3 + 2 * g 1 * g 2 + g 3 := by
  rw [geomCoeff_succ, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton, geomCoeff_two, geomCoeff_one, geomCoeff_zero]
  ring

/-- Nonnegativity of $q^g(n)$ when $g(m) \ge 0$ for $m \ge 1$. -/
lemma geomCoeff_nonneg {g : ℕ → ℝ} (hg : ∀ m, 1 ≤ m → 0 ≤ g m) (n : ℕ) :
    0 ≤ geomCoeff g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [geomCoeff_succ]
      refine Finset.sum_nonneg fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      exact mul_nonneg (hg m hm.1) (ih (k + 1 - m) (by omega))

/-- Strict positivity of $q^g(n)$ when $g(m) > 0$ for $m \ge 1$. -/
lemma geomCoeff_pos {g : ℕ → ℝ} (hg : ∀ m, 1 ≤ m → 0 < g m) (n : ℕ) :
    0 < geomCoeff g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [geomCoeff_succ, Finset.sum_Icc_succ_top (by omega)]
      have hnonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 k, g m * geomCoeff g (k + 1 - m) := by
        refine Finset.sum_nonneg fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        exact mul_nonneg (hg m hm.1).le (ih (k + 1 - m) (by omega)).le
      have htop : 0 < g (k + 1) * geomCoeff g (k + 1 - (k + 1)) := by
        simpa [Nat.sub_self] using hg (k + 1) (by omega)
      linarith

/-- Lower bound $q^g(n) \ge 2^{n - 1}$ for $n \ge 1$ when $g(m) \ge 1$ for all $m \ge 1$. -/
lemma two_pow_sub_one_le_geomCoeff {g : ℕ → ℝ} (hg : ∀ m, 1 ≤ m → 1 ≤ g m) :
    ∀ {n : ℕ}, 1 ≤ n → (2 : ℝ) ^ (n - 1) ≤ geomCoeff g n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases k with
    | zero => simpa using hg 1 le_rfl
    | succ m =>
      rw [geomCoeff_succ, Nat.add_sub_cancel]
      have hterm : ∀ j ∈ Finset.Icc 1 (m + 2),
          geomCoeff g (m + 2 - j) ≤ g j * geomCoeff g (m + 2 - j) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact le_mul_of_one_le_left (geomCoeff_nonneg (fun i hi ↦ (by linarith [hg i hi])) _)
          (hg j hj.1)
      have hsum_ge : ∑ j ∈ Finset.Icc 1 (m + 2), geomCoeff g (m + 2 - j) ≤
          ∑ j ∈ Finset.Icc 1 (m + 2), g j * geomCoeff g (m + 2 - j) :=
        Finset.sum_le_sum hterm
      have hsplit : ∑ j ∈ Finset.Icc 1 (m + 2), geomCoeff g (m + 2 - j) =
          1 + ∑ j ∈ Finset.range (m + 1), geomCoeff g (j + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, geomCoeff_zero, add_comm]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ m + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro b hb; rw [Finset.mem_range] at hb
          refine ⟨m + 1 - b, ?_, by omega⟩
          rw [Finset.mem_Icc]; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
      have hgeom : (2 : ℝ) ^ (m + 1) = 1 + ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j := by
        have h := geom_sum_mul (2 : ℝ) (m + 1)
        linarith
      have hih_sum : ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j ≤
          ∑ j ∈ Finset.range (m + 1), geomCoeff g (j + 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hle := ih (j + 1) (by omega) (by omega)
        simpa using hle
      linarith

/-- Formal exponential generating series $\exp(\sum_{n \ge 1} g(n) t^n / n) \in
\mathbb{R}\llbracket t \rrbracket$. -/
noncomputable def expGenSeries (g : ℕ → ℝ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : ℝ))

/-- Definitional equation for `expGenSeries`. -/
lemma expGenSeries_def (g : ℕ → ℝ) :
    expGenSeries g =
      (PowerSeries.exp ℝ).subst (PowerSeries.mk fun n ↦ if n = 0 then 0 else g n / (n : ℝ)) :=
  (rfl)

/-- Constant coefficient of `expGenSeries g` equals `1`. -/
@[simp]
lemma constantCoeff_expGenSeries (g : ℕ → ℝ) :
    PowerSeries.constantCoeff (expGenSeries g) = 1 := by
  rw [expGenSeries_def]
  have h0 : PowerSeries.constantCoeff
      (PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else g n / (n : ℝ)) = 0 := by simp
  change MvPowerSeries.constantCoeff _ = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, PowerSeries.constantCoeff_exp,
    map_one]

/-- Exponential generating sequence $p^g(n) = [t^n] \exp(\sum_{m \ge 1} g(m) t^m / m)$. -/
noncomputable def expCoeff (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (expGenSeries g)

/-- Definitional equation for `expCoeff`. -/
lemma expCoeff_def (g : ℕ → ℝ) (n : ℕ) :
    expCoeff g n = PowerSeries.coeff n (expGenSeries g) := (rfl)

@[simp]
lemma expCoeff_zero (g : ℕ → ℝ) : expCoeff g 0 = 1 := by
  rw [expCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expGenSeries]

/-- Formal Euler factor $(1 - t^n)^r = \exp(r \log(1 - t^n)) \in
\mathbb{R}\llbracket t \rrbracket$. -/
noncomputable def eulerFactor (r : ℝ) (n : ℕ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (r • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ n))

/-- Definitional equation for `eulerFactor`. -/
lemma eulerFactor_def (r : ℝ) (n : ℕ) :
    eulerFactor r n =
      (PowerSeries.exp ℝ).subst
        (r • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ n)) :=
  (rfl)

/-! ### 3. Exception Sets, Composition Products, and Degree Thresholds -/

/-- The exception set $E^a = \{n \ge 1 \mid a_n^2 < a_{n - 1} a_{n + 1}\}$ of indices where
$a$ fails log-concavity, defined directly via `IsStrictLogConvexAt`. -/
def exceptionSet (a : ℕ → ℝ) : Set ℕ := {n : ℕ | IsStrictLogConvexAt a n}

/-- Definitional equation for `exceptionSet`. -/
lemma exceptionSet_def (a : ℕ → ℝ) :
    exceptionSet a = {n : ℕ | IsStrictLogConvexAt a n} := (rfl)

@[simp, grind =]
lemma mem_exceptionSet_iff (a : ℕ → ℝ) (n : ℕ) :
    n ∈ exceptionSet a ↔ IsStrictLogConvexAt a n := Iff.rfl

/-- Zero is never an element of `exceptionSet a`. -/
lemma zero_not_mem_exceptionSet (a : ℕ → ℝ) : 0 ∉ exceptionSet a := by
  simp

/-- Product of all parts of an integer composition $c$. -/
def compProd {n : ℕ} (c : Composition n) : ℕ := ∏ i : Fin c.length, c.blocksFun i

/-- Definitional equation for `compProd`. -/
lemma compProd_def {n : ℕ} (c : Composition n) :
    compProd c = ∏ i : Fin c.length, c.blocksFun i := (rfl)

/-- Positivity of `compProd c`. -/
lemma compProd_pos {n : ℕ} (c : Composition n) : 0 < compProd c :=
  Finset.prod_pos fun i _ ↦ c.one_le_blocksFun i

/-- Explicit degree threshold $D^g(n)$ governing log-concavity of $q^{g_d}(n)$. -/
noncomputable def thresholdD (g₀ : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  if n = 5 then Real.logb (9 / 8) (2 * geomCoeff g₀ 4 * geomCoeff g₀ 6)
  else if n % 3 = 0 then -2 * Real.logb (9 / 8) r * (n : ℝ)
  else if n % 3 = 1 then
    Real.logb (9 / 8) 3 - 2 * (n : ℝ) * Real.logb (9 / 8) r - Real.logb (9 / 8) ((n : ℝ) + 2)
  else Real.logb (9 / 8) 2 - ((n : ℝ) + 1) * Real.logb (9 / 8) r

/-- Definitional equation for `thresholdD`. -/
lemma thresholdD_def (g₀ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    thresholdD g₀ r n =
      if n = 5 then Real.logb (9 / 8) (2 * geomCoeff g₀ 4 * geomCoeff g₀ 6)
      else if n % 3 = 0 then -2 * Real.logb (9 / 8) r * (n : ℝ)
      else if n % 3 = 1 then
        Real.logb (9 / 8) 3 - 2 * (n : ℝ) * Real.logb (9 / 8) r - Real.logb (9 / 8) ((n : ℝ) + 2)
      else Real.logb (9 / 8) 2 - ((n : ℝ) + 1) * Real.logb (9 / 8) r := (rfl)

@[simp]
lemma thresholdD_five (g₀ : ℕ → ℝ) (r : ℝ) :
    thresholdD g₀ r 5 = Real.logb (9 / 8) (2 * geomCoeff g₀ 4 * geomCoeff g₀ 6) := (rfl)

/-- Residue formula for `thresholdD` when $n \equiv 0 \pmod{3}$. -/
lemma thresholdD_of_mod_zero (g₀ : ℕ → ℝ) (r : ℝ) {n : ℕ} (hn : n % 3 = 0) :
    thresholdD g₀ r n = -2 * Real.logb (9 / 8) r * (n : ℝ) := by
  have h5 : n ≠ 5 := by omega
  simp [thresholdD_def, h5, hn]

/-- Residue formula for `thresholdD` when $n \equiv 1 \pmod{3}$. -/
lemma thresholdD_of_mod_one (g₀ : ℕ → ℝ) (r : ℝ) {n : ℕ} (hn : n % 3 = 1) :
    thresholdD g₀ r n =
      Real.logb (9 / 8) 3 - 2 * (n : ℝ) * Real.logb (9 / 8) r -
        Real.logb (9 / 8) ((n : ℝ) + 2) := by
  have h5 : n ≠ 5 := by omega
  simp [thresholdD_def, h5, hn]

/-- Residue formula for `thresholdD` when $n \equiv 2 \pmod{3}$ and $n \ne 5$. -/
lemma thresholdD_of_mod_two_ne_five (g₀ : ℕ → ℝ) (r : ℝ) {n : ℕ}
    (hn : n % 3 = 2) (h5 : n ≠ 5) :
    thresholdD g₀ r n = Real.logb (9 / 8) 2 - ((n : ℝ) + 1) * Real.logb (9 / 8) r := by
  simp [thresholdD_def, h5, hn]

/-- Threshold $D^\psi(n)$ for $\psi_d(n) = n^d$. -/
noncomputable def thresholdPsi (n : ℕ) : ℝ :=
  if n = 5 then Real.logb (9 / 8) 512
  else if n % 3 = 0 then 2 * (n : ℝ) * Real.logb (9 / 8) 2
  else if n % 3 = 1 then
    2 * (n : ℝ) * Real.logb (9 / 8) 2 + Real.logb (9 / 8) 3 - Real.logb (9 / 8) ((n : ℝ) + 2)
  else ((n : ℝ) + 2) * Real.logb (9 / 8) 2

/-- Definitional equation for `thresholdPsi`. -/
lemma thresholdPsi_def (n : ℕ) :
    thresholdPsi n =
      if n = 5 then Real.logb (9 / 8) 512
      else if n % 3 = 0 then 2 * (n : ℝ) * Real.logb (9 / 8) 2
      else if n % 3 = 1 then
        2 * (n : ℝ) * Real.logb (9 / 8) 2 + Real.logb (9 / 8) 3 - Real.logb (9 / 8) ((n : ℝ) + 2)
      else ((n : ℝ) + 2) * Real.logb (9 / 8) 2 := (rfl)

@[simp]
lemma thresholdPsi_five : thresholdPsi 5 = Real.logb (9 / 8) 512 := (rfl)

/-- Residue formula for `thresholdPsi` when $n \equiv 0 \pmod{3}$. -/
lemma thresholdPsi_of_mod_zero {n : ℕ} (hn : n % 3 = 0) :
    thresholdPsi n = 2 * (n : ℝ) * Real.logb (9 / 8) 2 := by
  have h5 : n ≠ 5 := by omega
  simp [thresholdPsi_def, h5, hn]

/-- Residue formula for `thresholdPsi` when $n \equiv 1 \pmod{3}$. -/
lemma thresholdPsi_of_mod_one {n : ℕ} (hn : n % 3 = 1) :
    thresholdPsi n =
      2 * (n : ℝ) * Real.logb (9 / 8) 2 + Real.logb (9 / 8) 3 -
        Real.logb (9 / 8) ((n : ℝ) + 2) := by
  have h5 : n ≠ 5 := by omega
  simp [thresholdPsi_def, h5, hn]

/-- Residue formula for `thresholdPsi` when $n \equiv 2 \pmod{3}$ and $n \ne 5$. -/
lemma thresholdPsi_of_mod_two_ne_five {n : ℕ} (hn : n % 3 = 2) (h5 : n ≠ 5) :
    thresholdPsi n = ((n : ℝ) + 2) * Real.logb (9 / 8) 2 := by
  simp [thresholdPsi_def, h5, hn]

/-- Threshold $D^\sigma(n)$ for $\sigma_d(n) = \sum_{\ell \mid n} \ell^d$. -/
noncomputable def thresholdSigma (n : ℕ) : ℝ :=
  if n = 5 then Real.logb (9 / 8) 3888
  else if n % 3 = 0 then 2 * Real.logb (9 / 8) 3 * (n : ℝ)
  else if n % 3 = 1 then
    (2 * (n : ℝ) + 1) * Real.logb (9 / 8) 3 - Real.logb (9 / 8) ((n : ℝ) + 2)
  else Real.logb (9 / 8) 2 + ((n : ℝ) + 1) * Real.logb (9 / 8) 3

/-- Definitional equation for `thresholdSigma`. -/
lemma thresholdSigma_def (n : ℕ) :
    thresholdSigma n =
      if n = 5 then Real.logb (9 / 8) 3888
      else if n % 3 = 0 then 2 * Real.logb (9 / 8) 3 * (n : ℝ)
      else if n % 3 = 1 then
        (2 * (n : ℝ) + 1) * Real.logb (9 / 8) 3 - Real.logb (9 / 8) ((n : ℝ) + 2)
      else Real.logb (9 / 8) 2 + ((n : ℝ) + 1) * Real.logb (9 / 8) 3 := (rfl)

@[simp]
lemma thresholdSigma_five : thresholdSigma 5 = Real.logb (9 / 8) 3888 := (rfl)

/-- Residue formula for `thresholdSigma` when $n \equiv 0 \pmod{3}$. -/
lemma thresholdSigma_of_mod_zero {n : ℕ} (hn : n % 3 = 0) :
    thresholdSigma n = 2 * Real.logb (9 / 8) 3 * (n : ℝ) := by
  have h5 : n ≠ 5 := by omega
  simp [thresholdSigma_def, h5, hn]

/-- Residue formula for `thresholdSigma` when $n \equiv 1 \pmod{3}$. -/
lemma thresholdSigma_of_mod_one {n : ℕ} (hn : n % 3 = 1) :
    thresholdSigma n =
      (2 * (n : ℝ) + 1) * Real.logb (9 / 8) 3 - Real.logb (9 / 8) ((n : ℝ) + 2) := by
  have h5 : n ≠ 5 := by omega
  simp [thresholdSigma_def, h5, hn]

/-- Residue formula for `thresholdSigma` when $n \equiv 2 \pmod{3}$ and $n \ne 5$. -/
lemma thresholdSigma_of_mod_two_ne_five {n : ℕ} (hn : n % 3 = 2) (h5 : n ≠ 5) :
    thresholdSigma n = Real.logb (9 / 8) 2 + ((n : ℝ) + 1) * Real.logb (9 / 8) 3 := by
  simp [thresholdSigma_def, h5, hn]

end Papers.arxiv_2302_13327
