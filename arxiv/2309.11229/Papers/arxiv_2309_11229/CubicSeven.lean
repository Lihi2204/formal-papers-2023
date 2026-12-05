module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.CubicSevenKernel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Nonlinearity of $\mathrm{tr}_n(x^7)$ (`Theorem \ref{theorem_1}`)

This module completes Section 3.1 (`main.tex:781-876`) and `Theorem \ref{theorem_1}`
(`main.tex:357-378`) of `arXiv:2309.11229v1`, deriving the distribution of $\mathrm{nl}(D_a f)$
(`Corollary \ref{der_nonlinearity}`) and the exact and asymptotic lower bounds on $\mathrm{nl}_2(f)$
for $f(x) = \mathrm{tr}_n(x^7)$ over $\mathbb{F}_{2^n}$.

## Main results

- `card_firstNonlinearity_deriv_cubicSevenFunc_even_not_three_dvd`,
  `card_firstNonlinearity_deriv_cubicSevenFunc_even_three_dvd`,
  `card_firstNonlinearity_deriv_cubicSevenFunc_odd_not_three_dvd`,
  `card_firstNonlinearity_deriv_cubicSevenFunc_odd_three_dvd`,
  `firstNonlinearity_deriv_cubicSevenFunc`,
  `firstNonlinearity_deriv_cubicSevenFunc_nat`:
  `Corollary \ref{der_nonlinearity}` (`main.tex:783-816`).
- `nonlinearityOrder_two_cubicSevenFunc_even_not_three_dvd`,
  `nonlinearityOrder_two_cubicSevenFunc_even_three_dvd`,
  `nonlinearityOrder_two_cubicSevenFunc_odd_not_three_dvd`,
  `nonlinearityOrder_two_cubicSevenFunc_odd_three_dvd`,
  `nonlinearityOrder_two_cubicSevenFunc`:
  exact radical lower bounds of `Theorem \ref{theorem_1}` (`main.tex:357-378, 846-876`).
- `nonlinearityOrder_two_cubicSevenFunc_asymptotic_even`,
  `nonlinearityOrder_two_cubicSevenFunc_asymptotic_odd`:
  explicit asymptotic bounds of `Theorem \ref{theorem_1}` (`main.tex:365, 375`).

## Source correspondence

- `main.tex:357-378` (`Theorem \ref{theorem_1}`), `main.tex:783-816`
  (`Corollary \ref{der_nonlinearity}`), `main.tex:844-876` (proof of `Theorem \ref{theorem_1}`).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

/-! ### 1. First-Order Nonlinearity Distribution (`Corollary \ref{der_nonlinearity}`) -/

section DerivativeNonlinearityDistribution

private noncomputable def cubicSevenKDim {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (a : F) : ℕ :=
  Module.finrank (ZMod 2) (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a))

private lemma firstNonlinearity_deriv_cubicSevenFunc_eq {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a : F) :
    firstNonlinearity F (deriv a (cubicSevenFunc F)) =
      2 ^ (Module.finrank (ZMod 2) F - 1) -
        2 ^ ((Module.finrank (ZMod 2) F + cubicSevenKDim a) / 2 - 1) :=
  firstNonlinearity_quadratic (isQuadraticFunction_deriv_cubicSevenFunc a)

private lemma firstNonlinearity_deriv_cubicSevenFunc_int {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a : F) :
    (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
      (2 : ℤ) ^ (Module.finrank (ZMod 2) F - 1) -
        (2 : ℤ) ^ ((Module.finrank (ZMod 2) F + cubicSevenKDim a) / 2 - 1) := by
  set n := Module.finrank (ZMod 2) F
  set k := cubicSevenKDim a
  have hk_le : k ≤ n := Submodule.finrank_le _
  have hle : (n + k) / 2 - 1 ≤ n - 1 := by omega
  have hpow_le : 2 ^ ((n + k) / 2 - 1) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right two_pos hle
  rw [firstNonlinearity_deriv_cubicSevenFunc_eq, Nat.cast_sub hpow_le]
  push_cast; rfl

private lemma firstNonlinearity_deriv_cubicSevenFunc_int_eq_iff {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a : F) (e : ℕ) :
    (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
        (2 : ℤ) ^ (Module.finrank (ZMod 2) F - 1) - (2 : ℤ) ^ e ↔
      (Module.finrank (ZMod 2) F + cubicSevenKDim a) / 2 - 1 = e := by
  rw [firstNonlinearity_deriv_cubicSevenFunc_int]
  constructor
  · intro h
    have hpow : (2 : ℤ) ^ ((Module.finrank (ZMod 2) F + cubicSevenKDim a) / 2 - 1) =
        (2 : ℤ) ^ e := by linarith
    have hnat : 2 ^ ((Module.finrank (ZMod 2) F + cubicSevenKDim a) / 2 - 1) = 2 ^ e :=
      Int.ofNat.inj (by simpa using hpow)
    exact Nat.pow_right_injective (by decide : 1 < 2) hnat
  · intro h; rw [h]

private lemma filter_firstNonlinearity_int_eq_dim_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) :
    (Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (Module.finrank (ZMod 2) F - 1) -
            (2 : ℤ) ^ (Module.finrank (ZMod 2) F / 2)) =
      (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 2) ∧
    (Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (Module.finrank (ZMod 2) F - 1) -
            (2 : ℤ) ^ ((Module.finrank (ZMod 2) F + 2) / 2)) =
      (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 4) := by
  have hn_pos : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos (R := ZMod 2) (M := F)
  rcases heven with ⟨m, hm⟩
  refine ⟨Finset.filter_congr fun a _ ↦ and_congr_right fun ha ↦ ?_,
    Finset.filter_congr fun a _ ↦ and_congr_right fun ha ↦ ?_⟩ <;>
  · have hmem := (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem ⟨m, hm⟩ ha).1
    change cubicSevenKDim a = 2 ∨ cubicSevenKDim a = 4 at hmem
    rw [firstNonlinearity_deriv_cubicSevenFunc_int_eq_iff]
    rcases hmem with h2 | h4 <;> omega

private lemma filter_firstNonlinearity_int_eq_dim_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) :
    (Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (Module.finrank (ZMod 2) F - 1) -
            (2 : ℤ) ^ ((Module.finrank (ZMod 2) F - 1) / 2)) =
      (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 1) ∧
    (Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (Module.finrank (ZMod 2) F - 1) -
            (2 : ℤ) ^ ((Module.finrank (ZMod 2) F + 1) / 2)) =
      (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 3) := by
  rcases hodd with ⟨m, hm⟩
  refine ⟨Finset.filter_congr fun a _ ↦ and_congr_right fun ha ↦ ?_,
    Finset.filter_congr fun a _ ↦ and_congr_right fun ha ↦ ?_⟩ <;>
  · have hmem := (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem ⟨m, hm⟩ ha).1
    change cubicSevenKDim a = 1 ∨ cubicSevenKDim a = 3 at hmem
    rw [firstNonlinearity_deriv_cubicSevenFunc_int_eq_iff]
    rcases hmem with h1 | h3 <;> omega

/-- `Corollary \ref{der_nonlinearity}` (Case 1.1, `main.tex:795-797`): distribution of
$\mathrm{nl}(D_a f)$ for $f(x) = \mathrm{tr}_n(x^7)$ when $n$ is even and $3 \nmid n$.
Stated with `ℤ` casts so it holds unconditionally for all even $n \ge 2$ without
`ℕ`-subtraction truncation at $n = 2$. -/
theorem card_firstNonlinearity_deriv_cubicSevenFunc_even_not_three_dvd {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (n / 2)) =
        (11 * 2 ^ (n - 2) - 2) / 3 ∧
      #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 2) / 2)) =
        (2 ^ (n - 2) - 1) / 3 := by
  dsimp only
  obtain ⟨hf1, hf2⟩ := filter_firstNonlinearity_int_eq_dim_even (F := F) heven
  rw [hf1, hf2]
  exact card_finrank_deriv_cubicSevenFunc_even_not_three_dvd heven hndvd

/-- `Corollary \ref{der_nonlinearity}` (Case 1.2, `main.tex:799-801`): distribution of
$\mathrm{nl}(D_a f)$ for $f(x) = \mathrm{tr}_n(x^7)$ when $n$ is even and $3 \mid n$. -/
theorem card_firstNonlinearity_deriv_cubicSevenFunc_even_three_dvd {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) (hdvd : 3 ∣ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (n / 2)) =
        2 * (2 ^ n - 1) / 3 + hammingWeight (cubicSevenFunc F) / 2 ∧
      #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 2) / 2)) =
        (2 ^ n - 1) / 3 - hammingWeight (cubicSevenFunc F) / 2 := by
  dsimp only
  obtain ⟨hf1, hf2⟩ := filter_firstNonlinearity_int_eq_dim_even (F := F) heven
  rw [hf1, hf2]
  exact card_finrank_deriv_cubicSevenFunc_even_three_dvd heven hdvd

/-- `Corollary \ref{der_nonlinearity}` (Case 2.1, `main.tex:803-805`): distribution of
$\mathrm{nl}(D_a f)$ for $f(x) = \mathrm{tr}_n(x^7)$ when $n$ is odd and $3 \nmid n$.
Stated with `ℤ` casts so it holds unconditionally for all odd $n \ge 1$ without
`ℕ`-subtraction truncation at $n = 1$. -/
theorem card_firstNonlinearity_deriv_cubicSevenFunc_odd_not_three_dvd {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n - 1) / 2)) =
        2 ^ (n - 1) ∧
      #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 1) / 2)) =
        2 ^ (n - 1) - 1 := by
  dsimp only
  obtain ⟨hf1, hf2⟩ := filter_firstNonlinearity_int_eq_dim_odd (F := F) hodd
  rw [hf1, hf2]
  exact card_finrank_deriv_cubicSevenFunc_odd_not_three_dvd hodd hndvd

/-- `Corollary \ref{der_nonlinearity}` (Case 2.2, `main.tex:807-809`): distribution of
$\mathrm{nl}(D_a f)$ for $f(x) = \mathrm{tr}_n(x^7)$ when $n$ is odd and $3 \mid n$. -/
theorem card_firstNonlinearity_deriv_cubicSevenFunc_odd_three_dvd {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) :
    let n := Module.finrank (ZMod 2) F
    #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n - 1) / 2)) =
        hammingWeight (cubicSevenFunc F) ∧
      #(Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 1) / 2)) =
        2 ^ n - 1 - hammingWeight (cubicSevenFunc F) := by
  dsimp only
  obtain ⟨hf1, hf2⟩ := filter_firstNonlinearity_int_eq_dim_odd (F := F) hodd
  rw [hf1, hf2]
  exact card_finrank_deriv_cubicSevenFunc_odd_three_dvd hodd

/-- `Corollary \ref{der_nonlinearity}` (`main.tex:783-816`): complete four-case distribution of
$\mathrm{nl}(D_a f)$ over $a \in \mathbb{F}_{2^n}^*$ for $f(x) = \mathrm{tr}_n(x^7)$. -/
theorem firstNonlinearity_deriv_cubicSevenFunc (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] :
    let n := Module.finrank (ZMod 2) F
    (Even n → ¬ 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (n / 2)) =
          (11 * 2 ^ (n - 2) - 2) / 3 ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 2) / 2)) =
          (2 ^ (n - 2) - 1) / 3) ∧
    (Even n → 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (n / 2)) =
          2 * (2 ^ n - 1) / 3 + hammingWeight (cubicSevenFunc F) / 2 ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 2) / 2)) =
          (2 ^ n - 1) / 3 - hammingWeight (cubicSevenFunc F) / 2) ∧
    (Odd n → ¬ 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n - 1) / 2)) =
          2 ^ (n - 1) ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 1) / 2)) =
          2 ^ (n - 1) - 1) ∧
    (Odd n → 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n - 1) / 2)) =
          hammingWeight (cubicSevenFunc F) ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
            (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + 1) / 2)) =
          2 ^ n - 1 - hammingWeight (cubicSevenFunc F)) :=
  ⟨card_firstNonlinearity_deriv_cubicSevenFunc_even_not_three_dvd,
   card_firstNonlinearity_deriv_cubicSevenFunc_even_three_dvd,
   card_firstNonlinearity_deriv_cubicSevenFunc_odd_not_three_dvd,
   fun ho _ ↦ card_firstNonlinearity_deriv_cubicSevenFunc_odd_three_dvd ho⟩

/-- Natural-number form of `Corollary \ref{der_nonlinearity}` for all non-degenerate field degrees
($n \ge 4$ when even, $n \ge 3$ when odd). -/
theorem firstNonlinearity_deriv_cubicSevenFunc_nat (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] :
    let n := Module.finrank (ZMod 2) F
    (Even n → 4 ≤ n → ¬ 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ (n / 2)) = (11 * 2 ^ (n - 2) - 2) / 3 ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ ((n + 2) / 2)) = (2 ^ (n - 2) - 1) / 3) ∧
    (Even n → 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ (n / 2)) =
          2 * (2 ^ n - 1) / 3 + hammingWeight (cubicSevenFunc F) / 2 ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ ((n + 2) / 2)) =
          (2 ^ n - 1) / 3 - hammingWeight (cubicSevenFunc F) / 2) ∧
    (Odd n → 3 ≤ n → ¬ 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ ((n - 1) / 2)) = 2 ^ (n - 1) ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ ((n + 1) / 2)) = 2 ^ (n - 1) - 1) ∧
    (Odd n → 3 ∣ n →
      #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ ((n - 1) / 2)) = hammingWeight (cubicSevenFunc F) ∧
        #(Finset.univ.filter fun a : F ↦
          a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) =
            2 ^ (n - 1) - 2 ^ ((n + 1) / 2)) =
          2 ^ n - 1 - hammingWeight (cubicSevenFunc F)) := by
  intro n
  have cast_eq : ∀ {u a b : ℕ}, b ≤ a →
      (u = a - b ↔ (u : ℤ) = (a : ℤ) - (b : ℤ)) := fun hba ↦ by omega
  have h1 : ∀ {e : ℕ}, e ≤ n - 1 →
      (Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ firstNonlinearity F (deriv a (cubicSevenFunc F)) = 2 ^ (n - 1) - 2 ^ e) =
      (Finset.univ.filter fun a : F ↦
        a ≠ 0 ∧ (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) =
          (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ e) := fun {e} he ↦
    Finset.filter_congr fun a _ ↦ and_congr_right fun _ ↦ by
      have hle : 2 ^ e ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right two_pos he
      simpa [Nat.cast_pow] using cast_eq (u := firstNonlinearity F (deriv a (cubicSevenFunc F))) hle
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  refine ⟨fun he hn4 hnd ↦ ?_, fun he hd ↦ ?_, fun ho hn3 hnd ↦ ?_, fun ho hd ↦ ?_⟩
  · rw [h1 (by omega), h1 (by omega)]
    exact card_firstNonlinearity_deriv_cubicSevenFunc_even_not_three_dvd he hnd
  · have hn6 : 6 ≤ n := by rcases he with ⟨m, hm⟩; rcases hd with ⟨k, hk⟩; omega
    rw [h1 (by omega), h1 (by omega)]
    exact card_firstNonlinearity_deriv_cubicSevenFunc_even_three_dvd he hd
  · rw [h1 (by omega), h1 (by omega)]
    exact card_firstNonlinearity_deriv_cubicSevenFunc_odd_not_three_dvd ho hnd
  · have hn3 : 3 ≤ n := by rcases ho with ⟨m, hm⟩; rcases hd with ⟨k, hk⟩; omega
    rw [h1 (by omega), h1 (by omega)]
    exact card_firstNonlinearity_deriv_cubicSevenFunc_odd_three_dvd ho

end DerivativeNonlinearityDistribution

/-! ### 2. Second-Order Nonlinearity Lower Bounds (`Theorem \ref{theorem_1}`) -/

section SecondOrderLowerBound

private lemma firstNonlinearity_deriv_zero {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (f : F → ZMod 2) : firstNonlinearity F (deriv 0 f) = 0 := by
  rw [deriv_zero]
  have hle : nonlinearityOrder F 1 (0 : F → ZMod 2) ≤ hammingDist (0 : F → ZMod 2) 0 :=
    nonlinearityOrder_le_hammingDist ((rmCodeOver F 1).zero_mem)
  rw [hammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

private lemma sum_firstNonlinearity_cubicSeven_two_buckets {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    (hmem : ∀ a : F, a ≠ 0 → cubicSevenKDim a = d₁ ∨ cubicSevenKDim a = d₂) :
    let n := Module.finrank (ZMod 2) F
    (∑ a : F, (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℝ)) =
      (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = d₁) : ℝ) *
        ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n + d₁) / 2 - 1)) +
      (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = d₂) : ℝ) *
        ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n + d₂) / 2 - 1)) := by
  intro n
  set S₁ := Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = d₁
  set S₂ := Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = d₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hunion : S₁ ∪ S₂ = (Finset.univ : Finset F).erase 0 := by
    ext a
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    exact ⟨fun h ↦ h.elim And.left And.left, fun ha ↦
      (hmem a ha).elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr ⟨ha, h⟩)⟩
  have hval : ∀ a : F,
      (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℝ) =
        (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n + cubicSevenKDim a) / 2 - 1) := fun a ↦ by
    have hi := firstNonlinearity_deriv_cubicSevenFunc_int a
    have hr : ((firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℤ) : ℝ) =
        (((2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ ((n + cubicSevenKDim a) / 2 - 1) : ℤ) : ℝ) :=
      congrArg (Int.cast (R := ℝ)) hi
    simpa using hr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), firstNonlinearity_deriv_zero,
    Nat.cast_zero, zero_add, ← hunion, Finset.sum_union hdisj]
  have hsum1 : ∑ a ∈ S₁, (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℝ) =
      (#S₁ : ℝ) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n + d₁) / 2 - 1)) := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hval a, (Finset.mem_filter.mp ha).2.2],
      Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ a ∈ S₂, (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℝ) =
      (#S₂ : ℝ) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n + d₂) / 2 - 1)) := by
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hval a, (Finset.mem_filter.mp ha).2.2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum1, hsum2]

private lemma two_rpow_eq_two_pow {x : ℝ} {k : ℕ} (hx : x = (k : ℝ)) :
    (2 : ℝ) ^ x = (2 : ℝ) ^ k := by
  rw [hx, Real.rpow_natCast]

private lemma two_rpow_add_half {k : ℕ} :
    (2 : ℝ) ^ ((k : ℝ) + 1 / 2) = (2 : ℝ) ^ k * Real.sqrt 2 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]

private lemma hammingWeight_cubicSevenFunc_ge {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    (hammingWeight (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        3 * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  have h := hammingWeight_absTrace_pow_ge (F := F) (d := 7) (by decide) ⟨3, rfl⟩
  rw [cubicSevenFunc_def]
  norm_num at h
  linarith

private lemma nonlinearityOrder_two_cubicSevenFunc_ge_of_rad_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {R : ℝ}
    (hR : (2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) -
      2 * ∑ a : F, (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℝ) ≤ R) :
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) - (1 / 2 : ℝ) * Real.sqrt R := by
  have hlb := lower_nonlinearity_of_deriv (F := F) (r := 2) (by omega) (cubicSevenFunc F)
  have hsq := Real.sqrt_le_sqrt hR
  change (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) -
          2 * ∑ a : F, (firstNonlinearity F (deriv a (cubicSevenFunc F)) : ℝ)) at hlb
  linarith

/-- `Theorem \ref{theorem_1}` (Case 1.1, `main.tex:362, 847-853`):
for $f(x) = \mathrm{tr}_n(x^7)$ with even $n$ and $3 \nmid n$. -/
theorem nonlinearityOrder_two_cubicSevenFunc_even_not_three_dvd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
          (2 : ℝ) ^ n - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3)) := by
  classical
  intro n
  refine nonlinearityOrder_two_cubicSevenFunc_ge_of_rad_le (le_of_eq ?_)
  have hsum := sum_firstNonlinearity_cubicSeven_two_buckets (F := F) (d₁ := 2) (d₂ := 4)
    (by decide) fun a ha ↦ (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem heven ha).1
  obtain ⟨hc2, hc4⟩ := card_finrank_deriv_cubicSevenFunc_even_not_three_dvd (F := F) heven hndvd
  rcases heven with ⟨m, hm⟩
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hm1 : 1 ≤ m := by omega
  have hdiv1 : 3 ∣ 11 * 2 ^ (n - 2) - 2 := by
    have h3 : 3 ∣ 2 ^ (n - 2) - 1 := three_dvd_two_pow_sub_one_of_even ⟨m - 1, by omega⟩
    have hge : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 two_pos
    have : 11 * 2 ^ (n - 2) - 2 = 11 * (2 ^ (n - 2) - 1) + 9 := by omega
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right h3 11) (by decide)
  have hdiv2 : 3 ∣ 2 ^ (n - 2) - 1 := three_dvd_two_pow_sub_one_of_even ⟨m - 1, by omega⟩
  have hge2 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 two_pos
  have hc2_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 2) : ℝ) =
      (11 * (2 : ℝ) ^ (n - 2) - 2) / 3 := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 2) : ℕ) = _ at hc2
    rw [hc2, Nat.cast_div hdiv1 (by norm_num), Nat.cast_sub (by omega)]
    push_cast; rfl
  have hc4_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 4) : ℝ) =
      ((2 : ℝ) ^ (n - 2) - 1) / 3 := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 4) : ℕ) = _ at hc4
    rw [hc4, Nat.cast_div hdiv2 (by norm_num), Nat.cast_sub hge2]
    push_cast; rfl
  rw [hsum, hc2_r, hc4_r]
  set x : ℝ := (2 : ℝ) ^ (m - 1)
  have h2m : (2 : ℝ) ^ m = 2 * x := by rw [← pow_succ', Nat.sub_add_cancel hm1]
  have h2n2 : (2 : ℝ) ^ (n - 2) = x ^ 2 := by
    rw [show n - 2 = (m - 1) + (m - 1) by omega, pow_add, sq]
  have h2n1 : (2 : ℝ) ^ (n - 1) = 2 * x ^ 2 := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ', h2n2]
  have h2n : (2 : ℝ) ^ n = 4 * x ^ 2 := by
    rw [show n = (n - 1) + 1 by omega, pow_succ', h2n1]; ring
  have h22n : (2 : ℝ) ^ (2 * n) = 16 * x ^ 4 := by
    rw [mul_comm 2 n, pow_mul, h2n]; ring
  have hd1 : (2 : ℝ) ^ ((n + 2) / 2 - 1) = 2 * x := by
    rw [show (n + 2) / 2 - 1 = m by omega, h2m]
  have hd2 : (2 : ℝ) ^ ((n + 4) / 2 - 1) = 4 * x := by
    rw [show (n + 4) / 2 - 1 = m + 1 by omega, pow_succ', h2m]; ring
  have hnm : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n = 2 * m by omega)
  have hm_r : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hr1 : (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) = 4 * x ^ 3 := by
    rw [two_rpow_eq_two_pow (k := 3 * (m - 1) + 2) (by push_cast; linarith),
      pow_add, mul_comm 3, pow_mul]; ring
  have hr2 : (2 : ℝ) ^ ((n : ℝ) / 2 + 3) = 16 * x := by
    rw [two_rpow_eq_two_pow (k := (m - 1) + 4) (by push_cast; linarith), pow_add]; ring
  rw [h22n, h2n, h2n1, h2n2, hd1, hd2, hr1, hr2]; ring

/-- `Theorem \ref{theorem_1}` (Case 1.2, `main.tex:363, 854-860`):
for $f(x) = \mathrm{tr}_n(x^7)$ with even $n$ and $3 \mid n$. -/
theorem nonlinearityOrder_two_cubicSevenFunc_even_three_dvd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hdvd : 3 ∣ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
          (2 : ℝ) ^ (n + 2) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3)) := by
  classical
  intro n
  refine nonlinearityOrder_two_cubicSevenFunc_ge_of_rad_le ?_
  have hsum := sum_firstNonlinearity_cubicSeven_two_buckets (F := F) (d₁ := 2) (d₂ := 4)
    (by decide) fun a ha ↦ (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem heven ha).1
  obtain ⟨hc2, hc4⟩ := card_finrank_deriv_cubicSevenFunc_even_three_dvd (F := F) heven hdvd
  rcases heven with ⟨m, hm⟩
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hm1 : 1 ≤ m := by omega
  have hdiv3 : 3 ∣ 2 ^ n - 1 := three_dvd_two_pow_sub_one_of_even ⟨m, hm⟩
  have hdiv2w : 2 ∣ hammingWeight (cubicSevenFunc F) :=
    dvd_trans (by decide : 2 ∣ 14) (fourteen_dvd_hammingWeight_cubicSevenFunc ⟨m, hm⟩ hdvd)
  have hwt_le : 3 * hammingWeight (cubicSevenFunc F) ≤ 2 * (2 ^ n - 1) :=
    three_mul_hammingWeight_cubicSevenFunc_le ⟨m, hm⟩ hdvd
  have hsub_le : hammingWeight (cubicSevenFunc F) / 2 ≤ (2 ^ n - 1) / 3 := by omega
  have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 two_pos
  have hc2_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 2) : ℝ) =
      2 * ((2 : ℝ) ^ n - 1) / 3 + (hammingWeight (cubicSevenFunc F) : ℝ) / 2 := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 2) : ℕ) = _ at hc2
    rw [hc2, Nat.cast_add, Nat.cast_div (dvd_mul_of_dvd_right hdiv3 2) (by norm_num),
      Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_div hdiv2w (by norm_num)]
    push_cast; ring
  have hc4_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 4) : ℝ) =
      ((2 : ℝ) ^ n - 1) / 3 - (hammingWeight (cubicSevenFunc F) : ℝ) / 2 := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 4) : ℕ) = _ at hc4
    rw [hc4, Nat.cast_sub hsub_le, Nat.cast_div hdiv3 (by norm_num), Nat.cast_sub hge1,
      Nat.cast_div hdiv2w (by norm_num)]
    push_cast; ring
  rw [hsum, hc2_r, hc4_r]
  set x : ℝ := (2 : ℝ) ^ (m - 1)
  have h2m : (2 : ℝ) ^ m = 2 * x := by rw [← pow_succ', Nat.sub_add_cancel hm1]
  have h2n1 : (2 : ℝ) ^ (n - 1) = 2 * x ^ 2 := by
    rw [show n - 1 = (m - 1) + (m - 1) + 1 by omega, pow_succ', pow_add, sq]
  have h2n : (2 : ℝ) ^ n = 4 * x ^ 2 := by
    rw [show n = (n - 1) + 1 by omega, pow_succ', h2n1]; ring
  have h2n_p2 : (2 : ℝ) ^ (n + 2) = 16 * x ^ 2 := by
    rw [pow_add, h2n]; ring
  have h22n : (2 : ℝ) ^ (2 * n) = 16 * x ^ 4 := by
    rw [mul_comm 2 n, pow_mul, h2n]; ring
  have hd1 : (2 : ℝ) ^ ((n + 2) / 2 - 1) = 2 * x := by
    rw [show (n + 2) / 2 - 1 = m by omega, h2m]
  have hd2 : (2 : ℝ) ^ ((n + 4) / 2 - 1) = 4 * x := by
    rw [show (n + 4) / 2 - 1 = m + 1 by omega, pow_succ', h2m]; ring
  have hnm : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n = 2 * m by omega)
  have hm_r : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hr1 : (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) = 4 * x ^ 3 := by
    rw [two_rpow_eq_two_pow (k := 3 * (m - 1) + 2) (by push_cast; linarith),
      pow_add, mul_comm 3, pow_mul]; ring
  have hr2 : (2 : ℝ) ^ ((n : ℝ) / 2 + 3) = 16 * x := by
    rw [two_rpow_eq_two_pow (k := (m - 1) + 4) (by push_cast; linarith), pow_add]; ring
  have hhalf : (2 : ℝ) ^ ((n : ℝ) / 2) = 2 * x := by
    rw [two_rpow_eq_two_pow (k := m) (by linarith), h2m]
  have hweil := hammingWeight_cubicSevenFunc_ge (F := F)
  change (hammingWeight (cubicSevenFunc F) : ℝ) ≥
    (2 : ℝ) ^ (n - 1) - 3 * (2 : ℝ) ^ ((n : ℝ) / 2) at hweil
  rw [h2n1, hhalf] at hweil
  have hx_nonneg : 0 ≤ x := by positivity
  rw [h22n, h2n, h2n1, h2n_p2, hd1, hd2, hr1, hr2]
  nlinarith

/-- `Theorem \ref{theorem_1}` (Case 2.1, `main.tex:372, 862-868`):
for $f(x) = \mathrm{tr}_n(x^7)$ with odd $n$ and $3 \nmid n$. -/
theorem nonlinearityOrder_two_cubicSevenFunc_odd_not_three_dvd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt (3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) +
          (2 : ℝ) ^ n - (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2)) := by
  classical
  intro n
  refine nonlinearityOrder_two_cubicSevenFunc_ge_of_rad_le (le_of_eq ?_)
  have hsum := sum_firstNonlinearity_cubicSeven_two_buckets (F := F) (d₁ := 1) (d₂ := 3)
    (by decide) fun a ha ↦ (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem hodd ha).1
  obtain ⟨hc1, hc3⟩ := card_finrank_deriv_cubicSevenFunc_odd_not_three_dvd (F := F) hodd hndvd
  rcases hodd with ⟨k, hk⟩
  have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 two_pos
  have hc1_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 1) : ℝ) =
      (2 : ℝ) ^ (n - 1) := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 1) : ℕ) = _ at hc1
    rw [hc1]; push_cast; rfl
  have hc3_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 3) : ℝ) =
      (2 : ℝ) ^ (n - 1) - 1 := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 3) : ℕ) = _ at hc3
    rw [hc3, Nat.cast_sub hge1]; push_cast; rfl
  rw [hsum, hc1_r, hc3_r]
  set y : ℝ := (2 : ℝ) ^ k
  have h2n1 : (2 : ℝ) ^ (n - 1) = y ^ 2 := by
    rw [show n - 1 = k + k by omega, pow_add, sq]
  have h2n : (2 : ℝ) ^ n = 2 * y ^ 2 := by
    rw [show n = (n - 1) + 1 by omega, pow_succ', h2n1]
  have h22n : (2 : ℝ) ^ (2 * n) = 4 * y ^ 4 := by
    rw [mul_comm 2 n, pow_mul, h2n]; ring
  have hd1 : (2 : ℝ) ^ ((n + 1) / 2 - 1) = y := by
    rw [show (n + 1) / 2 - 1 = k by omega]
  have hd2 : (2 : ℝ) ^ ((n + 3) / 2 - 1) = 2 * y := by
    rw [show (n + 3) / 2 - 1 = k + 1 by omega, pow_succ']
  have hr1 : (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) = 2 * y ^ 3 := by
    have hdiv : ((3 * n - 1 : ℕ) : ℝ) / 2 = ((3 * k + 1 : ℕ) : ℝ) := by
      have : 3 * n - 1 = 2 * (3 * k + 1) := by omega
      rw [this]; push_cast; ring
    rw [two_rpow_eq_two_pow hdiv, pow_succ', mul_comm 3 k, pow_mul]
  have hr2 : (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2) = 4 * y := by
    have hdiv : ((n + 3 : ℕ) : ℝ) / 2 = ((k + 2 : ℕ) : ℝ) := by
      have : n + 3 = 2 * (k + 2) := by omega
      rw [this]; push_cast; ring
    rw [two_rpow_eq_two_pow hdiv, pow_add]; ring
  rw [h22n, h2n, h2n1, hd1, hd2, hr1, hr2]; ring

/-- `Theorem \ref{theorem_1}` (Case 2.2, `main.tex:373, 869-875`):
for $f(x) = \mathrm{tr}_n(x^7)$ with odd $n$ and $3 \mid n$. -/
theorem nonlinearityOrder_two_cubicSevenFunc_odd_three_dvd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt (3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) +
          (2 : ℝ) ^ n + 3 * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) -
          (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2)) := by
  classical
  intro n
  refine nonlinearityOrder_two_cubicSevenFunc_ge_of_rad_le ?_
  have hsum := sum_firstNonlinearity_cubicSeven_two_buckets (F := F) (d₁ := 1) (d₂ := 3)
    (by decide) fun a ha ↦ (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem hodd ha).1
  obtain ⟨hc1, hc3⟩ := card_finrank_deriv_cubicSevenFunc_odd_three_dvd (F := F) hodd
  rcases hodd with ⟨k, hk⟩
  have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 two_pos
  have hwt_le : hammingWeight (cubicSevenFunc F) ≤ 2 ^ n - 1 := hammingWeight_cubicSevenFunc_le
  have hc1_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 1) : ℝ) =
      (hammingWeight (cubicSevenFunc F) : ℝ) := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 1) : ℕ) = _ at hc1
    rw [hc1]
  have hc3_r : (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 3) : ℝ) =
      (2 : ℝ) ^ n - 1 - (hammingWeight (cubicSevenFunc F) : ℝ) := by
    change (#(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ cubicSevenKDim a = 3) : ℕ) = _ at hc3
    rw [hc3, Nat.cast_sub hwt_le, Nat.cast_sub hge1]; push_cast; rfl
  rw [hsum, hc1_r, hc3_r]
  set y : ℝ := (2 : ℝ) ^ k
  have h2n1 : (2 : ℝ) ^ (n - 1) = y ^ 2 := by
    rw [show n - 1 = k + k by omega, pow_add, sq]
  have h2n : (2 : ℝ) ^ n = 2 * y ^ 2 := by
    rw [show n = (n - 1) + 1 by omega, pow_succ', h2n1]
  have h22n : (2 : ℝ) ^ (2 * n) = 4 * y ^ 4 := by
    rw [mul_comm 2 n, pow_mul, h2n]; ring
  have hd1 : (2 : ℝ) ^ ((n + 1) / 2 - 1) = y := by
    rw [show (n + 1) / 2 - 1 = k by omega]
  have hd2 : (2 : ℝ) ^ ((n + 3) / 2 - 1) = 2 * y := by
    rw [show (n + 3) / 2 - 1 = k + 1 by omega, pow_succ']
  have hr1 : (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) = 2 * y ^ 3 := by
    have hdiv : ((3 * n - 1 : ℕ) : ℝ) / 2 = ((3 * k + 1 : ℕ) : ℝ) := by
      have : 3 * n - 1 = 2 * (3 * k + 1) := by omega
      rw [this]; push_cast; ring
    rw [two_rpow_eq_two_pow hdiv, pow_succ', mul_comm 3 k, pow_mul]
  have hr2 : (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2) = 4 * y := by
    have hdiv : ((n + 3 : ℕ) : ℝ) / 2 = ((k + 2 : ℕ) : ℝ) := by
      have : n + 3 = 2 * (k + 2) := by omega
      rw [this]; push_cast; ring
    rw [two_rpow_eq_two_pow hdiv, pow_add]; ring
  have hr3 : (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = 2 * y ^ 2 * Real.sqrt 2 := by
    rw [two_rpow_add_half, h2n]
  have hhalf : (2 : ℝ) ^ ((n : ℝ) / 2) = y * Real.sqrt 2 := by
    have hdiv : (n : ℝ) / 2 = (k : ℝ) + 1 / 2 := by
      have : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      linarith
    rw [hdiv, two_rpow_add_half]
  have hweil := hammingWeight_cubicSevenFunc_ge (F := F)
  change (hammingWeight (cubicSevenFunc F) : ℝ) ≥
    (2 : ℝ) ^ (n - 1) - 3 * (2 : ℝ) ^ ((n : ℝ) / 2) at hweil
  rw [h2n1, hhalf] at hweil
  have hy_nonneg : 0 ≤ y := by positivity
  rw [h22n, h2n, h2n1, hd1, hd2, hr1, hr2, hr3]
  nlinarith

/-- `Theorem \ref{theorem_1}` (`main.tex:357-378`): combined four-case radical lower bound on
$\mathrm{nl}_2(f)$ for $f(x) = \mathrm{tr}_n(x^7)$ over $\mathbb{F}_{2^n}$. -/
theorem nonlinearityOrder_two_cubicSevenFunc (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    let n := Module.finrank (ZMod 2) F
    (Even n → ¬ 3 ∣ n →
      (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
            (2 : ℝ) ^ n - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3))) ∧
    (Even n → 3 ∣ n →
      (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
            (2 : ℝ) ^ (n + 2) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3))) ∧
    (Odd n → ¬ 3 ∣ n →
      (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt (3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) +
            (2 : ℝ) ^ n - (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2))) ∧
    (Odd n → 3 ∣ n →
      (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt (3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) +
            (2 : ℝ) ^ n + 3 * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) -
            (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2))) :=
  ⟨nonlinearityOrder_two_cubicSevenFunc_even_not_three_dvd,
   nonlinearityOrder_two_cubicSevenFunc_even_three_dvd,
   nonlinearityOrder_two_cubicSevenFunc_odd_not_three_dvd,
   fun ho _ ↦ nonlinearityOrder_two_cubicSevenFunc_odd_three_dvd ho⟩

private lemma two_rpow_log_div {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (2 : ℝ) ^ (t * (Real.log c / Real.log 2)) = c ^ t := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hc]
  congr 1
  field_simp

/-- Asymptotic form of `Theorem \ref{theorem_1}` for even $n$ (`main.tex:365, 852, 858`):
$\mathrm{nl}_2(\mathrm{tr}_n(x^7)) \ge
2^{n-1} - 2^{\frac{3n}{4} - \frac{3}{2} + \frac{1}{2}\log_2 13 - \frac{1}{2}\log_2 3} -
2^{\frac{n}{4}}$. -/
theorem nonlinearityOrder_two_cubicSevenFunc_asymptotic_even {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (2 : ℝ) ^ ((3 : ℝ) * n / 4 - 3 / 2 +
          (1 / 2 : ℝ) * (Real.log 13 / Real.log 2) -
          (1 / 2 : ℝ) * (Real.log 3 / Real.log 2)) -
        (2 : ℝ) ^ ((n : ℝ) / 4) := by
  intro n
  have hbase : (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
          (2 : ℝ) ^ (n + 2) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3)) := by
    by_cases hdvd : 3 ∣ n
    · exact nonlinearityOrder_two_cubicSevenFunc_even_three_dvd heven hdvd
    · have h1 := nonlinearityOrder_two_cubicSevenFunc_even_not_three_dvd heven hdvd
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 2) := by
        rw [pow_add]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
      have hsq : Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
            (2 : ℝ) ^ n - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3)) ≤
          Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
            (2 : ℝ) ^ (n + 2) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3)) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
  set A : ℝ := Real.sqrt (13 / 6) * (2 : ℝ) ^ ((3 : ℝ) * n / 4)
  set B : ℝ := 2 * (2 : ℝ) ^ ((n : ℝ) / 4)
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hA_sq : A ^ 2 = (13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num)]
    have hsplit : (2 : ℝ) ^ ((3 : ℝ) * n / 4 * ((2 : ℕ) : ℝ)) =
        (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) * (2 : ℝ) ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [hsplit, Real.rpow_one]; ring
  have h2AB : 2 * A * B = 4 * Real.sqrt (13 / 6) * (2 : ℝ) ^ n := by
    dsimp only [A, B]
    have hmul : (2 : ℝ) ^ ((3 : ℝ) * n / 4) * (2 : ℝ) ^ ((n : ℝ) / 4) = (2 : ℝ) ^ n := by
      rw [← Real.rpow_add (by norm_num), show (3 : ℝ) * n / 4 + (n : ℝ) / 4 = n by ring,
        Real.rpow_natCast]
    calc 2 * (Real.sqrt (13 / 6) * (2 : ℝ) ^ ((3 : ℝ) * n / 4)) * (2 * (2 : ℝ) ^ ((n : ℝ) / 4))
        = 4 * Real.sqrt (13 / 6) * ((2 : ℝ) ^ ((3 : ℝ) * n / 4) * (2 : ℝ) ^ ((n : ℝ) / 4)) := by
            ring
      _ = 4 * Real.sqrt (13 / 6) * (2 : ℝ) ^ n := by rw [hmul]
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (13 / 6) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrad : (13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
      (2 : ℝ) ^ (n + 2) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3) ≤ (A + B) ^ 2 := by
    have h2n2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
    have hterm : (2 : ℝ) ^ (n + 2) ≤ 2 * A * B := by
      rw [h2n2, h2AB]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have hneg : 0 ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3) := by positivity
    nlinarith [sq_nonneg B, hA_sq]
  have hsq : Real.sqrt ((13 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) +
      (2 : ℝ) ^ (n + 2) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 3)) ≤ A + B :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (add_nonneg hA_nonneg hB_nonneg))
  have hA_half : (1 / 2 : ℝ) * A =
      (2 : ℝ) ^ ((3 : ℝ) * n / 4 - 3 / 2 +
        (1 / 2 : ℝ) * (Real.log 13 / Real.log 2) -
        (1 / 2 : ℝ) * (Real.log 3 / Real.log 2)) := by
    have h13 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (Real.log 13 / Real.log 2)) = Real.sqrt 13 := by
      rw [two_rpow_log_div (by norm_num), Real.sqrt_eq_rpow]
    have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (Real.log 3 / Real.log 2)) = (Real.sqrt 3)⁻¹ := by
      rw [two_rpow_log_div (by norm_num), Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    have hexp : (3 : ℝ) * n / 4 - 3 / 2 +
        (1 / 2 : ℝ) * (Real.log 13 / Real.log 2) -
        (1 / 2 : ℝ) * (Real.log 3 / Real.log 2) =
        ((3 : ℝ) * n / 4 + (-3 / 2 : ℝ)) +
        ((1 / 2 : ℝ) * (Real.log 13 / Real.log 2) +
          (-(1 / 2 : ℝ) * (Real.log 3 / Real.log 2))) := by ring
    rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_add (by norm_num), h13, h3]
    have hm32 : (2 : ℝ) ^ (-3 / 2 : ℝ) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hm32]
    have hrt : Real.sqrt (13 / 6) = Real.sqrt 13 * (Real.sqrt 2 * Real.sqrt 3)⁻¹ := by
      rw [Real.sqrt_div (by norm_num), div_eq_mul_inv,
        show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    dsimp only [A]
    rw [hrt, mul_inv, mul_inv]
    ring
  have hB_half : (1 / 2 : ℝ) * B = (2 : ℝ) ^ ((n : ℝ) / 4) := by dsimp only [B]; ring
  linarith

/-- Asymptotic form of `Theorem \ref{theorem_1}` for odd $n$ (`main.tex:375, 867, 873`):
$\mathrm{nl}_2(\mathrm{tr}_n(x^7)) \ge
2^{n-1} - 2^{\frac{3n-5}{4} + \frac{1}{2}\log_2 3} - 2^{\frac{n}{4}}$. -/
theorem nonlinearityOrder_two_cubicSevenFunc_asymptotic_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 2 (cubicSevenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (2 : ℝ) ^ (((3 * n - 5 : ℝ) / 4) + (1 / 2 : ℝ) * (Real.log 3 / Real.log 2)) -
        (2 : ℝ) ^ ((n : ℝ) / 4) := by
  intro n
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hbase := nonlinearityOrder_two_cubicSevenFunc_odd_three_dvd (F := F) hodd
  dsimp only at hbase
  set A : ℝ := Real.sqrt 3 * (2 : ℝ) ^ (((3 : ℝ) * n - 1) / 4)
  set B : ℝ := 2 * (2 : ℝ) ^ ((n : ℝ) / 4)
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hA_sq : A ^ 2 = 3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num)]
    congr 2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have h2AB : 2 * A * B = 4 * Real.sqrt 3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ n := by
    dsimp only [A, B]
    have hmul : (2 : ℝ) ^ (((3 : ℝ) * n - 1) / 4) * (2 : ℝ) ^ ((n : ℝ) / 4) =
        (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ n := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc 2 * (Real.sqrt 3 * (2 : ℝ) ^ (((3 : ℝ) * n - 1) / 4)) * (2 * (2 : ℝ) ^ ((n : ℝ) / 4))
        = 4 * Real.sqrt 3 *
            ((2 : ℝ) ^ (((3 : ℝ) * n - 1) / 4) * (2 : ℝ) ^ ((n : ℝ) / 4)) := by ring
      _ = 4 * Real.sqrt 3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ n := by rw [hmul]; ring
  have hconst : (1 : ℝ) + 3 * Real.sqrt 2 ≤ 4 * Real.sqrt 3 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2m14_sq : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    have hsq_le : ((1 : ℝ) + 3 * Real.sqrt 2) ^ 2 ≤
        (4 * Real.sqrt 3 * (2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), h2m14_sq]
      have h18 : (19 : ℝ) ≤ 18 * Real.sqrt 2 := by
        have := Real.le_sqrt_of_sq_le (show (19 / 18 : ℝ) ^ 2 ≤ 2 by norm_num)
        linarith
      have hmul : ((1 : ℝ) + 3 * Real.sqrt 2) ^ 2 * Real.sqrt 2 ≤ 48 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hdiv : ((1 : ℝ) + 3 * Real.sqrt 2) ^ 2 ≤ 48 * (Real.sqrt 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hs2_pos]
        exact hmul
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hrad : 3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) + (2 : ℝ) ^ n +
      3 * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) - (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2) ≤ (A + B) ^ 2 := by
    have h2nh : (2 : ℝ) ^ ((n : ℝ) + 1 / 2) = (2 : ℝ) ^ n * Real.sqrt 2 := two_rpow_add_half
    have hterm : (2 : ℝ) ^ n + 3 * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) ≤ 2 * A * B := by
      rw [h2nh, h2AB]
      have h2n_nn : 0 ≤ (2 : ℝ) ^ n := by positivity
      nlinarith
    have hneg : 0 ≤ (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2) := by positivity
    nlinarith [sq_nonneg B, hA_sq]
  have hsq : Real.sqrt (3 * (2 : ℝ) ^ (((3 * n - 1 : ℕ) : ℝ) / 2) + (2 : ℝ) ^ n +
      3 * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) - (2 : ℝ) ^ (((n + 3 : ℕ) : ℝ) / 2)) ≤ A + B :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (add_nonneg hA_nonneg hB_nonneg))
  have hA_half : (1 / 2 : ℝ) * A =
      (2 : ℝ) ^ (((3 * n - 5 : ℝ) / 4) + (1 / 2 : ℝ) * (Real.log 3 / Real.log 2)) := by
    have h3 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (Real.log 3 / Real.log 2)) = Real.sqrt 3 := by
      rw [two_rpow_log_div (by norm_num), Real.sqrt_eq_rpow]
    rw [Real.rpow_add (by norm_num), h3]
    have hhalf2 : (2 : ℝ) ^ ((3 * (n : ℝ) - 5) / 4) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (((3 : ℝ) * n - 1) / 4) := by
      rw [show (3 * (n : ℝ) - 5) / 4 = (-1 : ℝ) + ((3 : ℝ) * n - 1) / 4 by ring,
        Real.rpow_add (by norm_num), show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]
    rw [hhalf2]; dsimp only [A]; ring
  have hB_half : (1 / 2 : ℝ) * B = (2 : ℝ) ^ ((n : ℝ) / 4) := by dsimp only [B]; ring
  linarith

end SecondOrderLowerBound

end Papers.arxiv_2309_11229
