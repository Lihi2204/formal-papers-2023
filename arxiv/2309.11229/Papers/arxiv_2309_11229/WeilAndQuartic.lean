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

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
public import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
public import Papers.arxiv_2309_11229.Preliminary

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Linearized-Polynomial Root Counts, Quartic Equations, and Weil Character Bounds

This module establishes the finite-field root-counting lemmas and Weil character-sum bounds used in
Sections 3 and 4 and Appendix C of `arXiv:2309.11229v1`:

- `card_roots_isQLinearized`: `Lemma \ref{root_number1}` (`main.tex:615-617`), showing that the
  number of roots in `F` of a `q`-linearized polynomial (`q = Nat.card K`) is a power of `q`.
- `card_roots_sq_add_self`, `card_roots_quartic_odd`, `card_roots_quartic_even_not_cube`,
  `card_roots_quartic_even_cube`: quadratic Artin–Schreier fibers and `Lemma \ref{num_root_quar}`
  (`main.tex:619-629`) classifying the number of solutions to $x^4 + a x + b = 0$ over
  $\mathbb{F}_{2^n}$.
- `norm_sum_addChar_polynomial_le`, `abs_sum_zmod2Sign_absTrace_pow_le`,
  `hammingWeight_absTrace_pow_ge`: sharp repaired `Theorem \ref{Weil's Theorem}`
  (`main.tex:818-824`, replacing the typo `(n - 1)` by `(d - 1)`) and `Lemma \ref{Weil's bound}`
  (`main.tex:826-828`).
- `abs_walshTransform_inv_le`, `abs_walshTransform_deriv_one_finv_le`,
  `abs_walshTransform_deriv_two_finv_le`: Kloosterman and rational-function Bombieri–Weil bounds on
  `F` for the inverse function $\mathrm{tr}_n(x^{2^n-2})$ and its first- and second-order
  derivatives.

## Formalization notes

- `Theorem \ref{Weil's Theorem}` (`main.tex:818-824`): line 821 writes `(n - 1) q^{1/2}` instead
  of `(d - 1) q^{1/2}` where `d = f.natDegree` is the degree of `f` (used with `d - 1` immediately
  afterwards in the proof of `Lemma \ref{Weil's bound}`, `main.tex:836`). Formalized in sharp
  repaired form as `norm_sum_addChar_polynomial_le`; see `Errata.lean` for a counterexample on
  `GaloisField 2 2`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2309_11229

/-! ### 1. Roots of $q$-linearized polynomials and Artin–Schreier / quartic equations -/

section LinearizedAndQuartic

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- `Lemma \ref{root_number1}` \cite[Theorem 3.50]{LN97}: for a finite subfield `K` (`q = |K|`) of a
finite field `F` and any `q`-linearized polynomial `P : F[X]`, the number of elements `x ∈ F` with
`P.eval x = 0` is `q ^ k` where `k = Module.finrank K hP.rootSubmodule`. -/
theorem card_roots_isQLinearized_eq {K F : Type*} [Field K] [Finite K] [Field F] [Fintype F]
    [DecidableEq F] [Algebra K F] {P : F[X]} (hP : P.IsQLinearized (Nat.card K)) :
    #(Finset.univ.filter fun x : F ↦ P.eval x = 0) =
      Nat.card K ^ Module.finrank K hP.rootSubmodule := by
  classical
  have _ : Finite hP.rootSubmodule := Subtype.finite
  let _ : Fintype hP.rootSubmodule := Fintype.ofFinite _
  have hcard : #(Finset.univ.filter fun x : F ↦ P.eval x = 0) =
      Nat.card hP.rootSubmodule := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [Polynomial.IsQLinearized.mem_rootSubmodule]
  rw [hcard, Module.natCard_eq_pow_finrank (K := K) (V := hP.rootSubmodule)]

/-- `Lemma \ref{root_number1}` (existential power-of-`q` form): the number of roots in `F` of a
`q`-linearized polynomial `P : F[X]` equals `q ^ k` for some `k ≤ Module.finrank K F`. -/
theorem card_roots_isQLinearized {K F : Type*} [Field K] [Finite K] [Field F] [Fintype F]
    [DecidableEq F] [Algebra K F] {P : F[X]} (hP : P.IsQLinearized (Nat.card K)) :
    ∃ k ≤ Module.finrank K F,
      #(Finset.univ.filter fun x : F ↦ P.eval x = 0) = Nat.card K ^ k :=
  ⟨Module.finrank K hP.rootSubmodule, Submodule.finrank_le _, card_roots_isQLinearized_eq hP⟩

/-- Over a `ZMod 2`-field `F`, a `2`-linearized polynomial `P : F[X]` has `#roots = 2 ^ k` with
`k = Module.finrank (ZMod 2) _`. -/
theorem card_roots_isTwoLinearized {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {P : F[X]} (hP : P.IsQLinearized 2) :
    ∃ k ≤ Module.finrank (ZMod 2) F,
      #(Finset.univ.filter fun x : F ↦ P.eval x = 0) = 2 ^ k := by
  have hP' : P.IsQLinearized (Nat.card (ZMod 2)) := by rwa [Nat.card_zmod]
  simpa [Nat.card_zmod] using card_roots_isQLinearized (K := ZMod 2) hP'

/-- Quadratic Artin–Schreier root count in characteristic `2`: `x ^ 2 + x = c` has `2` solutions in
`F` if `absTrace F c = 0`, and `0` solutions if `absTrace F c ≠ 0`. -/
theorem card_roots_sq_add_self {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] (c : F) :
    #(Finset.univ.filter fun x : F ↦ x ^ 2 + x = c) =
      if absTrace F c = 0 then 2 else 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hsub : ∀ x : F, x ^ 2 + x = x ^ Nat.card (ZMod 2) - x := fun x ↦ by
    rw [Nat.card_zmod, CharTwo.sub_eq_add]
  have hcard : #(Finset.univ.filter fun x : F ↦ x ^ 2 + x = c) =
      Nat.card {x : F // x ^ Nat.card (ZMod 2) - x = c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [hsub]
  rw [hcard, FiniteField.natCard_pow_natCard_sub_fiber (K := ZMod 2) (L := F) c, Nat.card_zmod,
    absTrace_def]

/-- Characterization of solvability of `x ^ 2 + x = c` via `absTrace F c = 0`. -/
theorem exists_sq_add_self_eq_iff {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (c : F) :
    (∃ x : F, x ^ 2 + x = c) ↔ absTrace F c = 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h := (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := ZMod 2) (L := F) c).symm
  simpa [Nat.card_zmod, CharTwo.sub_eq_add, absTrace_def] using h

/-- Cube map `x ↦ x ^ 3` is bijective on `F` when `Odd (Module.finrank (ZMod 2) F)`. -/
theorem pow_three_bijective_of_odd_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (fun x : F ↦ x ^ 3) := by
  let _ : Fintype F := Fintype.ofFinite F
  set n := Module.finrank (ZMod 2) F
  have hcard : Fintype.card F = 2 ^ n := BooleanFunction.card_eq_two_pow_finrank F
  have hcop : Nat.Coprime 3 (Fintype.card F - 1) := by
    rw [hcard]
    rcases hodd with ⟨m, hm⟩
    have hmod : (2 ^ n - 1) % 3 = 1 := by
      have h4 : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
          omega
      have hge : 2 ≤ 2 ^ n := by
        have : 1 ≤ n := by omega
        exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos this)
      have h2 := h4 m
      rw [← hm] at h2
      omega
    rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    omega
  exact FiniteField.pow_bijective_of_coprime (by decide) hcop

/-- Unique cube root exponent `(2 ^ n - 2) / 3` when `n = Module.finrank (ZMod 2) F` is odd: for
`a ≠ 0`, `(a ^ ((2 ^ n - 2) / 3)) ^ 3 = a⁻¹`. -/
theorem pow_div_three_cube_eq_inv_of_odd {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) {a : F} (ha : a ≠ 0) :
    (a ^ ((2 ^ Module.finrank (ZMod 2) F - 2) / 3)) ^ 3 = a⁻¹ := by
  let _ : Fintype F := Fintype.ofFinite F
  set n := Module.finrank (ZMod 2) F
  have hcard : Fintype.card F = 2 ^ n := BooleanFunction.card_eq_two_pow_finrank F
  have hn1 : 1 ≤ n := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hge2 : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn1)
  have hdvd : 3 ∣ 2 ^ n - 2 := by
    rcases hodd with ⟨m, hm⟩
    have h4 : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
        omega
    have h2 := h4 m
    rw [← hm] at h2
    omega
  have hpow1 : a ^ (2 ^ n - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  apply mul_left_cancel₀ ha
  rw [mul_inv_cancel₀ ha, ← pow_mul, Nat.div_mul_cancel hdvd, ← pow_succ',
    show 2 ^ n - 2 + 1 = 2 ^ n - 1 by omega, hpow1]

/-- `Lemma \ref{num_root_quar}` (Case 1, odd `n`): over $\mathbb{F}_{2^n}$ with `n` odd and `a ≠ 0`,
the quartic equation $x^4 + a x + b = 0$ has either `0` or `2` solutions in `F`. -/
theorem card_roots_quartic_odd {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hodd : Odd (Module.finrank (ZMod 2) F)) {a : F} (ha : a ≠ 0) (b : F) :
    #(Finset.univ.filter fun x : F ↦ x ^ 4 + a * x + b = 0) = 0 ∨
      #(Finset.univ.filter fun x : F ↦ x ^ 4 + a * x + b = 0) = 2 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  let P0 : F[X] := X ^ 4 + C a * X
  have hP0_lin : P0.IsQLinearized (Nat.card (ZMod 2)) := by
    rw [Nat.card_zmod]
    have h4 : (X ^ 4 : F[X]) = X ^ 2 ^ 2 := by norm_num
    rw [show P0 = X ^ 4 + C a * X from rfl, h4]
    exact (Polynomial.IsQLinearized.X_pow 2 2).add (Polynomial.IsQLinearized.C_mul_X 2 a)
  have hker_card : #(Finset.univ.filter fun x : F ↦ x ^ 4 + a * x = 0) = 2 := by
    obtain ⟨u, hu⟩ := (pow_three_bijective_of_odd_finrank hodd).2 a
    have hu0 : u ≠ 0 := by rintro rfl; simp [ha.symm] at hu
    have hset : (Finset.univ.filter fun x : F ↦ x ^ 4 + a * x = 0) = {0, u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hcube : x ^ 3 = a := by
            have hfac : x * (x ^ 3 + a) = 0 := by linear_combination hx
            have h0 := (mul_eq_zero.mp hfac).resolve_left hx0
            exact CharTwo.add_eq_zero.mp h0
          exact (pow_three_bijective_of_odd_finrank hodd).1 (hcube.trans hu.symm)
      · rintro (rfl | rfl)
        · simp
        · dsimp only at hu
          rw [← hu]
          have hpow : x ^ 4 = x ^ 3 * x := by ring
          rw [hpow, CharTwo.add_self_eq_zero]
    rw [hset, Finset.card_pair hu0.symm]
  by_cases hsol : ∃ x₀ : F, x₀ ^ 4 + a * x₀ + b = 0
  · right
    obtain ⟨x₀, hx₀⟩ := hsol
    have hbij : #(Finset.univ.filter fun x : F ↦ x ^ 4 + a * x + b = 0) =
        #(Finset.univ.filter fun z : F ↦ z ^ 4 + a * z = 0) := by
      refine Finset.card_bij (fun x _ ↦ x + x₀) ?_
        (fun x₁ _ x₂ _ h ↦ add_right_cancel h) ?_
      · intro x hx
        have hx' : x ^ 4 + a * x + b = 0 := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hadd : (x + x₀) ^ 4 + a * (x + x₀) =
            (x ^ 4 + a * x + b) + (x₀ ^ 4 + a * x₀ + b) := by
          have hp := hP0_lin.eval_add x x₀
          simp only [P0, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hp
          rw [hp]
          have hb2 : b + b = 0 := CharTwo.add_self_eq_zero b
          linear_combination -hb2
        rw [hadd, hx', hx₀, add_zero]
      · intro z hz
        have hz' : z ^ 4 + a * z = 0 := (Finset.mem_filter.mp hz).2
        refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hp := hP0_lin.eval_add z x₀
          simp only [P0, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hp
          calc
            (z + x₀) ^ 4 + a * (z + x₀) + b = (z ^ 4 + a * z) + (x₀ ^ 4 + a * x₀ + b) := by
              rw [hp]; ring
            _ = 0 := by rw [hz', hx₀, add_zero]
        · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hbij, hker_card]
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hsol ⟨x, hx⟩

/-- `Lemma \ref{num_root_quar}` (Case 2, even `n`, `a` not a cube): over $\mathbb{F}_{2^n}$ with `n`
even and `a ≠ 0` not a cube (`∀ u : F, u ^ 3 ≠ a`), the equation $x^4 + a x + b = 0$ has a unique
solution in `F`. -/
theorem card_roots_quartic_even_not_cube {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] {a : F} (_ha : a ≠ 0) (hncube : ∀ u : F, u ^ 3 ≠ a) (b : F) :
    #(Finset.univ.filter fun x : F ↦ x ^ 4 + a * x + b = 0) = 1 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  let P0 : F[X] := X ^ 4 + C a * X
  have hP0_lin : P0.IsQLinearized (Nat.card (ZMod 2)) := by
    rw [Nat.card_zmod]
    have h4 : (X ^ 4 : F[X]) = X ^ 2 ^ 2 := by norm_num
    rw [show P0 = X ^ 4 + C a * X from rfl, h4]
    exact (Polynomial.IsQLinearized.X_pow 2 2).add (Polynomial.IsQLinearized.C_mul_X 2 a)
  let L : F →ₗ[ZMod 2] F := hP0_lin.evalLinearMap
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    change P0.eval x = 0 at hx
    simp only [P0, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
    have hfac : x * (x ^ 3 + a) = 0 := by linear_combination hx
    have hcube : x ^ 3 = a := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hx0)
    exact hncube x hcube
  have hbij : Function.Bijective L := (Finite.injective_iff_bijective).mp hinj
  obtain ⟨x₀, hx₀⟩ := hbij.2 b
  have hset : (Finset.univ.filter fun x : F ↦ x ^ 4 + a * x + b = 0) = {x₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have heval : x ^ 4 + a * x = L x := by
      change x ^ 4 + a * x = P0.eval x
      simp [P0]
    rw [heval, CharTwo.add_eq_zero, ← hx₀]
    exact ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
  rw [hset, Finset.card_singleton]

/-- `Lemma \ref{num_root_quar}` (Case 3, even `n`, `a = u ^ 3` a nonzero cube): over
$\mathbb{F}_{2^n}$ with `Even n` and `F4 := IntermediateField.frobeniusPow (ZMod 2) F 2` (the unique
subfield $\mathbb{F}_4 \subseteq \mathbb{F}_{2^n}$), if `a = u ^ 3` with `u ≠ 0`, then
$x^4 + a x + b = 0$ has `4` solutions in `F` if $\mathrm{tr}_{F / \mathbb{F}_4}(b / u^4) = 0$, and
`0` solutions otherwise. -/
theorem card_roots_quartic_even_cube {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] (heven : Even (Module.finrank (ZMod 2) F)) {u : F} (hu : u ≠ 0) (b : F) :
    #(Finset.univ.filter fun x : F ↦ x ^ 4 + u ^ 3 * x + b = 0) =
      if relTrace (IntermediateField.frobeniusPow (ZMod 2) F 2) F (b / u ^ 4) = 0
      then 4 else 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  set F4 := IntermediateField.frobeniusPow (ZMod 2) F 2
  have hdvd : 2 ∣ Module.finrank (ZMod 2) F := even_iff_two_dvd.mp heven
  have hcard4 : Nat.card F4 = 4 := by
    have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd
    rwa [Nat.card_zmod] at hc
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have hbij : #(Finset.univ.filter fun x : F ↦ x ^ 4 + u ^ 3 * x + b = 0) =
      #(Finset.univ.filter fun y : F ↦ y ^ 4 - y = b / u ^ 4) := by
    refine Finset.card_bij (fun x _ ↦ x / u) ?_
      (fun x₁ _ x₂ _ h ↦ (div_left_inj₀ hu).mp h) ?_
    · intro x hx
      have hx' : x ^ 4 + u ^ 3 * x + b = 0 := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [CharTwo.sub_eq_add, div_pow, eq_div_iff hu4]
      calc
        (x ^ 4 / u ^ 4 + x / u) * u ^ 4
            = x ^ 4 / u ^ 4 * u ^ 4 + x / u * (u * u ^ 3) := by ring
        _ = x ^ 4 + u ^ 3 * x := by
            rw [div_mul_cancel₀ _ hu4, ← mul_assoc, div_mul_cancel₀ _ hu, mul_comm]
        _ = b := CharTwo.add_eq_zero.mp hx'
    · intro y hy
      have hy' : y ^ 4 - y = b / u ^ 4 := (Finset.mem_filter.mp hy).2
      rw [CharTwo.sub_eq_add] at hy'
      refine ⟨y * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_div_cancel_right₀ y hu⟩
      have hb : b = (y ^ 4 + y) * u ^ 4 := ((eq_div_iff hu4).mp hy').symm
      rw [hb]
      have hcalc : (y * u) ^ 4 + u ^ 3 * (y * u) + (y ^ 4 + y) * u ^ 4 =
          ((y ^ 4 + y) * u ^ 4) + ((y ^ 4 + y) * u ^ 4) := by ring
      rw [hcalc, CharTwo.add_self_eq_zero]
  rw [hbij]
  have hcard_sub : #(Finset.univ.filter fun y : F ↦ y ^ 4 - y = b / u ^ 4) =
      Nat.card {y : F // y ^ Nat.card F4 - y = b / u ^ 4} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hcard4]
  rw [hcard_sub, FiniteField.natCard_pow_natCard_sub_fiber (K := F4) (L := F) (b / u ^ 4),
    hcard4, relTrace_def]

end LinearizedAndQuartic

/-! ### 2. Repaired Weil theorem for polynomials, weight bound, and rational-function bounds -/

section WeilBounds

/-- Evaluation of `placeFieldTraceEval` at `adicOfIrreducible (irreducible_X_sub_C a)` for a
polynomial `f : k[X]` gives `f.eval a`. -/
private lemma placeFieldTraceEval_polynomial_X_sub_C {k : Type*} [Field k] (f : k[X]) (a : k) :
    ExponentialSum.placeFieldTraceEval (Place.adicOfIrreducible (irreducible_X_sub_C a))
      (algebraMap k[X] (RatFunc k) f) = f.eval a := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hdeg : P.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  have hmem : algebraMap k[X] (RatFunc k) f ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg]
    exact (Place.forall_ord_adicOfIrreducible_nonneg_iff.mpr ⟨f, rfl⟩) _ _
  refine ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one hdeg hmem (f.eval a) ?_
  rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    Place.residue_adicOfIrreducible_eq_zero_iff]
  have hcoe : ((⟨algebraMap k[X] (RatFunc k) f, hmem⟩ -
      algebraMap k P.integers (f.eval a) : P.integers) : RatFunc k) =
      algebraMap k[X] (RatFunc k) (f - C (f.eval a)) := by
    simp [RatFunc.algebraMap_C]
  rw [hcoe, RatFunc.num_algebraMap, Polynomial.dvd_iff_isRoot]
  simp

/-- Evaluation of `placeFieldTraceEval` at `adicOfIrreducible (irreducible_X_sub_C x)` for
`(X - C c)⁻¹` when `x ≠ c` gives `(x - c)⁻¹`. -/
private lemma placeFieldTraceEval_inv_X_sub_C {k : Type*} [Field k] {c x : k} (hne : x ≠ c) :
    ExponentialSum.placeFieldTraceEval (Place.adicOfIrreducible (irreducible_X_sub_C x))
      ((RatFunc.X - RatFunc.C c : RatFunc k)⁻¹) = (x - c)⁻¹ := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C x)
  have hdeg : P.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C x
  have hP_ne : P ≠ Place.adicOfIrreducible (irreducible_X_sub_C c) := fun h ↦
    hne (Place.adicOfIrreducible_X_sub_C_injective h)
  have hord0 : P.ord (RatFunc.X - RatFunc.C c) = 0 :=
    Place.ord_X_sub_C_eq_zero_of_ne c hP_ne (Place.adicOfIrreducible_ne_infty _)
  have hmem_lin : (RatFunc.X - RatFunc.C c : RatFunc k) ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, hord0]
  have hmem_inv : (RatFunc.X - RatFunc.C c : RatFunc k)⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, hord0, neg_zero]
  refine ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one hdeg hmem_inv (x - c)⁻¹ ?_
  have hsub_ne : x - c ≠ 0 := sub_ne_zero.mpr hne
  have hlin_res : IsLocalRing.residue P.integers ⟨RatFunc.X - RatFunc.C c, hmem_lin⟩ =
      algebraMap k P.ResidueField (x - c) := by
    have hX := Place.residue_X_adicOfIrreducible_X_sub_C x
    have hsplit : (⟨RatFunc.X - RatFunc.C c, hmem_lin⟩ : P.integers) =
        ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩ - algebraMap k P.integers c := by
      ext; simp
    rw [hsplit, map_sub, hX, map_sub,
      ← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k P.integers P.ResidueField]
  have hprod1 : (⟨(RatFunc.X - RatFunc.C c)⁻¹, hmem_inv⟩ : P.integers) *
      ⟨RatFunc.X - RatFunc.C c, hmem_lin⟩ = 1 := by
    ext
    exact inv_mul_cancel₀ (RatFunc.X_sub_C_ne_zero c)
  have hres_mul := congrArg (IsLocalRing.residue P.integers) hprod1
  rw [map_mul, map_one, hlin_res] at hres_mul
  have ha_ne : algebraMap k P.ResidueField (x - c) ≠ 0 :=
    (_root_.map_ne_zero _).mpr hsub_ne
  apply mul_right_cancel₀ ha_ne
  rw [hres_mul, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one]

/-- Additivity of `placeFieldTraceEval P` on functions regular at `P`. -/
private lemma placeFieldTraceEval_add_of_mem {k K : Type*} [Field k] [Field K] [Algebra k K]
    {P : Place k K} {x y : K} (hx : x ∈ P.integers) (hy : y ∈ P.integers) :
    ExponentialSum.placeFieldTraceEval P (x + y) =
      ExponentialSum.placeFieldTraceEval P x + ExponentialSum.placeFieldTraceEval P y := by
  have hxy : x + y ∈ P.integers := add_mem hx hy
  rw [ExponentialSum.placeFieldTraceEval_of_mem_integers hxy,
    ExponentialSum.placeFieldTraceEval_of_mem_integers hx,
    ExponentialSum.placeFieldTraceEval_of_mem_integers hy,
    show (⟨x + y, hxy⟩ : P.integers) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add]

/-- Sharp repaired `Theorem \ref{Weil's Theorem}` (`main.tex:818-824`, \cite[Theorem 5.38]{LN97}):
let `Fq` be a finite field of prime characteristic `p`, `f ∈ Fq[X]` a polynomial of degree
`d = f.natDegree ≥ 1` with `¬ p ∣ d` (equivalently `Nat.Coprime d (Fintype.card Fq)`), and
`ψ : AddChar Fq ℂ` a nontrivial additive character (`ψ ≠ 1`). Then
`‖∑ x : Fq, ψ (f.eval x)‖ ≤ (d - 1) * √|Fq|`. -/
theorem norm_sum_addChar_polynomial_le (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] {f : Fq[X]} (hd1 : 1 ≤ f.natDegree) (hndvd : ¬ p ∣ f.natDegree)
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) :
    ‖∑ x : Fq, (ψ (f.eval x) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card Fq) := by
  classical
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hd1
  set hK := IsFunctionField.ratFunc Fq
  set S : Finset (Place Fq (RatFunc Fq)) := {Place.infty Fq}
  have hbound := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hK
    isIntegrallyClosedIn_ratFunc S (fun _ ↦ f.natDegree)
    ⟨Place.infty Fq, Finset.mem_singleton_self _⟩
    (x := algebraMap Fq[X] (RatFunc Fq) f)
    (fun P hP ↦ by
      rw [Finset.mem_singleton.mp hP, Place.ord_infty, RatFunc.intDegree_polynomial])
    (fun _ _ ↦ hndvd)
    (fun P hP ↦ by
      by_contra hnot
      exact hP (Finset.mem_singleton.mpr
        (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩)))
    hψ
  rw [genus_ratFunc, Finset.sum_singleton, Place.degree_infty, Nat.card_eq_fintype_card] at hbound
  have hsum_eq : ∑ x : Fq, (ψ (f.eval x) : ℂ) =
      ∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ψ (ExponentialSum.placeFieldTraceEval P (algebraMap Fq[X] (RatFunc Fq) f)) : ℂ) := by
    refine Finset.sum_bij
      (fun a _ ↦ Place.adicOfIrreducible (irreducible_X_sub_C a))
      (fun a _ ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Place.adicOfIrreducible_X_sub_C_injective h)
      (fun P hP ↦ ?_)
      (fun a _ ↦ by rw [placeFieldTraceEval_polynomial_X_sub_C])
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨Place.degree_adicOfIrreducible_X_sub_C a, fun h ↦
        Place.adicOfIrreducible_ne_infty _ (Finset.mem_singleton.mp h)⟩
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hP
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP.1 with rfl | ⟨a, rfl⟩
      · exact (hP.2 (Finset.mem_singleton_self _)).elim
      · exact ⟨a, Finset.mem_univ a, rfl⟩
  rw [hsum_eq]
  refine hbound.trans_eq ?_
  congr 1
  rw [Nat.cast_sub hd1]
  push_cast
  ring

/-- `Theorem \ref{Weil's Theorem}` with hypothesis `Nat.Coprime f.natDegree (Fintype.card Fq)` as
written in `main.tex:819`. -/
theorem norm_sum_addChar_polynomial_le_of_coprime {Fq : Type*} [Field Fq] [Fintype Fq]
    {f : Fq[X]} (hd1 : 1 ≤ f.natDegree) (hcop : Nat.Coprime f.natDegree (Fintype.card Fq))
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) :
    ‖∑ x : Fq, (ψ (f.eval x) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card Fq) := by
  set p := ringChar Fq
  have hp : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  obtain ⟨m, _, hcard⟩ := FiniteField.card Fq p
  have hndvd : ¬ p ∣ f.natDegree := by
    intro hdvd
    have hdvd_card : p ∣ Fintype.card Fq := by
      rw [hcard]
      exact dvd_pow_self p m.ne_zero
    have hdvd1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hdvd hdvd_card
    exact hp.out.not_dvd_one hdvd1
  exact norm_sum_addChar_polynomial_le p hd1 hndvd hψ

/-- Bridge between `BooleanFunction.zmod2Sign (absTrace F x)` and `FiniteField.traceAddChar 2 F x`
in `ℂ`. -/
private lemma traceAddChar_two_eq_zmod2Sign {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [CharP F 2] (x : F) :
    FiniteField.traceAddChar 2 F x = ((BooleanFunction.zmod2Sign (absTrace F x) : ℝ) : ℂ) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := ExponentialSum.traceAddChar_pow_val_mul 2 (k := F) (1 : ZMod 2) 1 x
  rw [ZMod.val_one, one_mul, pow_one, one_mul, Nat.cast_one, one_mul, ← absTrace_def] at h1
  rw [h1]
  have hz : ∀ u : ZMod 2, u = 0 ∨ u = 1
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  rcases hz (absTrace F x) with h0 | h1'
  · rw [h0, AddChar.map_zero_eq_one, BooleanFunction.zmod2Sign_zero, Complex.ofReal_one]
  · rw [h1', BooleanFunction.zmod2Sign_one, Complex.ofReal_neg, Complex.ofReal_one]
    have hc := ZMod.stdAddChar_coe (N := 2) 1
    simp only [Int.cast_one] at hc
    rw [hc]
    have hexp : (2 : ℂ) * Real.pi * Complex.I * 1 / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]

/-- Exponential-sum bound for `∑ x : F, (-1)^(tr_n(x^d))` when `d ≥ 1` is odd
(`main.tex:832-837`). -/
theorem abs_sum_zmod2Sign_absTrace_pow_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {d : ℕ} (hd1 : 1 ≤ d) (hodd : Odd d) :
    |∑ x : F, BooleanFunction.zmod2Sign (absTrace F (x ^ d))| ≤
      ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hndvd : ¬ 2 ∣ (X ^ d : F[X]).natDegree := by
    rw [natDegree_X_pow]
    exact fun h ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h)
  have hd_deg : 1 ≤ (X ^ d : F[X]).natDegree := by rwa [natDegree_X_pow]
  have hbound := norm_sum_addChar_polynomial_le 2 (Fq := F) (f := (X ^ d : F[X])) hd_deg hndvd
    (FiniteField.traceAddChar_ne_one 2 F)
  rw [natDegree_X_pow] at hbound
  have hsum : (∑ x : F, (FiniteField.traceAddChar 2 F ((X ^ d : F[X]).eval x) : ℂ)) =
      ((∑ x : F, BooleanFunction.zmod2Sign (absTrace F (x ^ d)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_X_pow, traceAddChar_two_eq_zmod2Sign]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at hbound
  refine hbound.trans_eq ?_
  congr 1
  have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) F := by
    exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
  rw [hcard, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `Lemma \ref{Weil's bound}` (`main.tex:826-828`): for any odd integer `d ≥ 1`,
`wt(tr_n(x^d)) ≥ 2^(n - 1) - ((d - 1) / 2) * 2^(n / 2)`. -/
theorem hammingWeight_absTrace_pow_ge {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {d : ℕ} (hd1 : 1 ≤ d) (hodd : Odd d) :
    (hammingWeight (fun x : F ↦ absTrace F (x ^ d)) : ℝ) ≥
      (2 : ℝ) ^ (Module.finrank (ZMod 2) F - 1) -
        (((d - 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2) := by
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcard : (Fintype.card F : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BooleanFunction.card_eq_two_pow_finrank F
  have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hwt : (hammingWeight (fun x : F ↦ absTrace F (x ^ d)) : ℝ) =
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * ∑ x : F, BooleanFunction.zmod2Sign (absTrace F (x ^ d)) := by
    rw [hammingWeight_apply, Finset.card_filter, Nat.cast_sum]
    have hpt : ∀ x : F, ((if absTrace F (x ^ d) ≠ 0 then 1 else 0 : ℕ) : ℝ) =
        (1 - BooleanFunction.zmod2Sign (absTrace F (x ^ d))) / 2 := fun x ↦ by
      have hz : ∀ u : ZMod 2, u = 0 ∨ u = 1
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr rfl
      rcases hz (absTrace F (x ^ d)) with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hcard, hpow2]
    ring
  have habs := abs_sum_zmod2Sign_absTrace_pow_le (F := F) hd1 hodd
  have hle : ∑ x : F, BooleanFunction.zmod2Sign (absTrace F (x ^ d)) ≤
      ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
    (le_abs_self _).trans habs
  rw [hwt]
  linarith

/-- Kloosterman bound for the Walsh transform of `x ↦ absTrace F (x⁻¹)` on `F` (`0⁻¹ = 0`): for
every `α : F`, `|walshTransform F (fun x ↦ absTrace F x⁻¹) α| ≤ 2 * √|F| + 1`. -/
theorem abs_walshTransform_inv_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (α : F) :
    |walshTransform F (fun x : F ↦ absTrace F x⁻¹) α| ≤
      2 * Real.sqrt (Fintype.card F) + 1 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  rw [walshTransform_apply, Fintype.sum_eq_zero_add_sum_units]
  simp only [inv_zero, mul_zero, add_zero, absTrace_zero, BooleanFunction.zmod2Sign_zero]
  have hrew : (∑ u : Fˣ, BooleanFunction.zmod2Sign (absTrace F (u : F)⁻¹ + absTrace F (α * u))) =
      ∑ u : Fˣ, BooleanFunction.zmod2Sign (absTrace F ((u : F)⁻¹ + α * (u : F))) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [absTrace_add]
  rw [hrew]
  have hkloos : ((∑ u : Fˣ,
        BooleanFunction.zmod2Sign (absTrace F ((u : F)⁻¹ + α * (u : F))) : ℝ) : ℂ) =
      AddChar.kloostermanSum (FiniteField.traceAddChar 2 F) α 1 := by
    rw [Complex.ofReal_sum, AddChar.kloostermanSum_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← traceAddChar_two_eq_zmod2Sign, one_mul, Units.val_inv_eq_inv_val, add_comm]
  have hnorm : |∑ u : Fˣ, BooleanFunction.zmod2Sign (absTrace F ((u : F)⁻¹ + α * (u : F)))| ≤
      2 * Real.sqrt (Fintype.card F) := by
    have h1 := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card (F := F)
      (FiniteField.traceAddChar_ne_one 2 F) (a := α) (b := 1) (Or.inr one_ne_zero)
    rwa [← hkloos, Complex.norm_real, Real.norm_eq_abs] at h1
  have htri : |1 + ∑ u : Fˣ, BooleanFunction.zmod2Sign (absTrace F ((u : F)⁻¹ + α * (u : F)))| ≤
      |1| + |∑ u : Fˣ, BooleanFunction.zmod2Sign (absTrace F ((u : F)⁻¹ + α * (u : F)))| :=
    abs_add_le _ _
  rw [abs_one] at htri
  linarith

/-- Order of `(X - C c)⁻¹` at a finite place `P = adicOfIrreducible (irreducible_X_sub_C d)`. -/
private lemma ord_inv_X_sub_C_adic {k : Type*} [Field k] (c d : k) [Decidable (d = c)] :
    (Place.adicOfIrreducible (irreducible_X_sub_C d)).ord
      ((RatFunc.X - RatFunc.C c : RatFunc k)⁻¹) =
      if d = c then -1 else 0 := by
  rw [Place.ord_inv]
  split_ifs with h
  · subst h
    rw [Place.ord_adicOfIrreducible_X_sub_C_self]
  · rw [Place.ord_X_sub_C_eq_zero_of_ne c
      (fun hp ↦ h (Place.adicOfIrreducible_X_sub_C_injective hp))
      (Place.adicOfIrreducible_ne_infty _), neg_zero]

/-- Regularity of `(X - C c)⁻¹` at every place other than `X = c`. -/
private lemma inv_X_sub_C_mem_integers_of_ne {k : Type*} [Field k] (c : k)
    {P : Place k (RatFunc k)} (hP : P ≠ Place.adicOfIrreducible (irreducible_X_sub_C c)) :
    (RatFunc.X - RatFunc.C c : RatFunc k)⁻¹ ∈ P.integers := by
  rw [P.mem_integers_iff_ord_nonneg, P.ord_inv]
  by_cases hinf : P = Place.infty k
  · rw [hinf, Place.ord_infty]
    have hdeg : (RatFunc.X - RatFunc.C c : RatFunc k).intDegree = 1 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
        RatFunc.intDegree_polynomial, natDegree_X_sub_C, Nat.cast_one]
    omega
  · rw [Place.ord_X_sub_C_eq_zero_of_ne c hP hinf, neg_zero]

/-- Order of `f + g` when `P.ord f < 0` and `g ∈ P.integers` (`0 ≤ P.ord g` or `g = 0`):
`P.ord (f + g) = P.ord f`. -/
private lemma ord_add_eq_left_of_neg_of_mem {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : Place k K) {f g : K} (hf : P.ord f < 0) (hg : g ∈ P.integers) :
    P.ord (f + g) = P.ord f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [P.ord_zero] at hf
    exact lt_irrefl 0 hf
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  · have hg_ge : 0 ≤ P.ord g := P.mem_integers_iff_ord_nonneg.mp hg
    rw [P.ord_add_eq_min_of_ord_ne hf0 hg0 (by omega)]
    omega

/-- Bombieri–Weil exponential-sum bound for a sum of distinct simple poles
`∑ c ∈ T, (x - c)⁻¹ + α * x` on `F` (`CharP F 2`), when `#T = m` (`1 ≤ m`):
`|∑ x : F, zmod2Sign (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x))| ≤
  2 * m * √|F| + m`. -/
private lemma abs_sum_zmod2Sign_sum_inv_add_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (T : Finset F) (hT : T.Nonempty) (α : F) :
    |∑ x : F, BooleanFunction.zmod2Sign
        (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x))| ≤
      2 * (#T : ℝ) * Real.sqrt (Fintype.card F) + (#T : ℝ) := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set hK := IsFunctionField.ratFunc F
  have hP_inj := Place.adicOfIrreducible_X_sub_C_injective (k := F)
  let r0 : RatFunc F := ∑ c ∈ T, (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹
  let R : RatFunc F := r0 + algebraMap F (RatFunc F) α * RatFunc.X
  set Sfin : Finset (Place F (RatFunc F)) :=
    T.image (fun c ↦ Place.adicOfIrreducible (irreducible_X_sub_C c))
  have hSfin_card : #Sfin = #T := Finset.card_image_of_injective T hP_inj
  have hSfin_ne : Sfin.Nonempty := hT.image _
  have hord_Sfin : ∀ P ∈ Sfin, P.ord R = -1 := by
    intro P hP
    obtain ⟨c, hcT, rfl⟩ := Finset.mem_image.mp hP
    set Pc := Place.adicOfIrreducible (irreducible_X_sub_C c)
    have h1 : Pc.ord ((RatFunc.X - RatFunc.C c : RatFunc F)⁻¹) = -1 := by
      rw [Pc.ord_inv, Place.ord_adicOfIrreducible_X_sub_C_self]
    have hrest_reg : (∑ d ∈ T.erase c, (RatFunc.X - RatFunc.C d : RatFunc F)⁻¹) +
        algebraMap F (RatFunc F) α * RatFunc.X ∈ Pc.integers := by
      refine add_mem (sum_mem fun d hd ↦ ?_)
        (mul_mem (Pc.algebraMap_mem_integers α) (Place.X_mem_integers_adicOfIrreducible _))
      exact inv_X_sub_C_mem_integers_of_ne d fun h ↦ (Finset.mem_erase.mp hd).1 (hP_inj h).symm
    have hsplit : R = (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹ +
        ((∑ d ∈ T.erase c, (RatFunc.X - RatFunc.C d : RatFunc F)⁻¹) +
          algebraMap F (RatFunc F) α * RatFunc.X) := by
      dsimp only [R, r0]
      rw [← Finset.add_sum_erase _ _ hcT, add_assoc]
    rw [hsplit, ord_add_eq_left_of_neg_of_mem Pc (by omega) hrest_reg]
    exact h1
  have hr0_ne : r0 ≠ 0 := by
    obtain ⟨c₀, hc₀⟩ := hT
    intro hr0_eq
    set Pc₀ := Place.adicOfIrreducible (irreducible_X_sub_C c₀)
    have h1 : Pc₀.ord ((RatFunc.X - RatFunc.C c₀ : RatFunc F)⁻¹) = -1 := by
      rw [Pc₀.ord_inv, Place.ord_adicOfIrreducible_X_sub_C_self]
    have hrest_reg : (∑ d ∈ T.erase c₀, (RatFunc.X - RatFunc.C d : RatFunc F)⁻¹) ∈
        Pc₀.integers :=
      sum_mem fun d hd ↦
        inv_X_sub_C_mem_integers_of_ne d fun h ↦ (Finset.mem_erase.mp hd).1 (hP_inj h).symm
    have hsplit : r0 = (RatFunc.X - RatFunc.C c₀ : RatFunc F)⁻¹ +
        ∑ d ∈ T.erase c₀, (RatFunc.X - RatFunc.C d : RatFunc F)⁻¹ :=
      (Finset.add_sum_erase _ _ hc₀).symm
    have hord_r0 : Pc₀.ord r0 = -1 := by
      rw [hsplit, ord_add_eq_left_of_neg_of_mem Pc₀ (by omega) hrest_reg, h1]
    rw [hr0_eq, Pc₀.ord_zero] at hord_r0
    omega
  have hr0_infty_pos : 0 < (Place.infty F).ord r0 := by
    have hterm : ∀ c : F, 0 < (Place.infty F).ord ((RatFunc.X - RatFunc.C c : RatFunc F)⁻¹) := by
      intro c
      rw [Place.ord_inv, Place.ord_infty]
      have hd : (RatFunc.X - RatFunc.C c : RatFunc F).intDegree = 1 := by
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
          RatFunc.intDegree_polynomial, natDegree_X_sub_C, Nat.cast_one]
      omega
    have hind : ∀ (U : Finset F),
        (∑ c ∈ U, (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹) = 0 ∨
          0 < (Place.infty F).ord (∑ c ∈ U, (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹) := by
      intro U
      induction U using Finset.cons_induction with
      | empty => exact Or.inl (by simp)
      | cons c U hc ih =>
        rw [Finset.sum_cons]
        by_cases hsum0 : (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹ +
            ∑ d ∈ U, (RatFunc.X - RatFunc.C d : RatFunc F)⁻¹ = 0
        · exact Or.inl hsum0
        · right
          rcases ih with hU0 | hUpos
          · rw [hU0, add_zero]
            exact hterm c
          · exact lt_of_lt_of_le (lt_min (hterm c) hUpos)
              ((Place.infty F).min_ord_le_ord_add hsum0)
    exact (hind T).resolve_left hr0_ne
  have hreg_other : ∀ P : Place F (RatFunc F), P ∉ Sfin → P ≠ Place.infty F → R ∈ P.integers := by
    intro P hPS hPinf
    have hX : (RatFunc.X : RatFunc F) ∈ P.integers := by
      by_contra hnot
      exact hPinf (Place.X_notMem_integers_iff_eq_infty.mp hnot)
    refine add_mem (sum_mem fun c hcT ↦ inv_X_sub_C_mem_integers_of_ne c fun hEq ↦ hPS ?_)
      (mul_mem (P.algebraMap_mem_integers α) hX)
    exact hEq ▸ Finset.mem_image_of_mem _ hcT
  set S : Finset (Place F (RatFunc F)) := if α = 0 then Sfin else insert (Place.infty F) Sfin
  have hS_ne : S.Nonempty := by
    by_cases hα : α = 0
    · simpa [S, hα] using hSfin_ne
    · simp [S, hα]
  have hS_ord : ∀ P ∈ S, P.ord R = -1 := by
    intro P hP
    by_cases hα : α = 0
    · simp only [S, hα, ↓reduceIte] at hP
      exact hord_Sfin P hP
    · simp only [S, hα, ↓reduceIte, Finset.mem_insert] at hP
      rcases hP with rfl | hP'
      · have hlin : (Place.infty F).ord (algebraMap F (RatFunc F) α * RatFunc.X) = -1 := by
          rw [(Place.infty F).ord_mul ((_root_.map_ne_zero _).mpr hα) RatFunc.X_ne_zero,
            Place.ord_algebraMap, Place.ord_infty, RatFunc.intDegree_X, zero_add]
        have hr0_mem : r0 ∈ (Place.infty F).integers :=
          (Place.infty F).mem_integers_iff_ord_nonneg.mpr hr0_infty_pos.le
        rw [show R = algebraMap F (RatFunc F) α * RatFunc.X + r0 by dsimp [R]; ring,
          ord_add_eq_left_of_neg_of_mem (Place.infty F) (by omega) hr0_mem]
        exact hlin
      · exact hord_Sfin P hP'
  have hS_reg : ∀ P : Place F (RatFunc F), P ∉ S → R ∈ P.integers := by
    intro P hP
    by_cases hα : α = 0
    · simp only [S, hα, ↓reduceIte] at hP
      by_cases hinf : P = Place.infty F
      · rw [hinf, show R = r0 by simp [R, hα], (Place.infty F).mem_integers_iff_ord_nonneg]
        exact hr0_infty_pos.le
      · exact hreg_other P hP hinf
    · simp only [S, hα, ↓reduceIte, Finset.mem_insert, not_or] at hP
      exact hreg_other P hP.2 hP.1
  have hweil := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le 2 hK
    isIntegrallyClosedIn_ratFunc S (fun _ ↦ 1) hS_ne
    (x := R) (fun P hP ↦ by simpa using hS_ord P hP) (fun _ _ ↦ by decide) hS_reg
    (FiniteField.traceAddChar_ne_one 2 F)
  rw [genus_ratFunc, Nat.card_eq_fintype_card] at hweil
  have hdeg_S : ∀ P ∈ S, P.degree = 1 := by
    intro P hP
    by_cases hα : α = 0 <;> simp only [S, hα, ↓reduceIte, Finset.mem_insert] at hP
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hP
      exact Place.degree_adicOfIrreducible_X_sub_C c
    · rcases hP with rfl | hP'
      · exact Place.degree_infty F
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hP'
        exact Place.degree_adicOfIrreducible_X_sub_C c
  have hsum_deg_of : ∀ U : Finset (Place F (RatFunc F)), (∀ P ∈ U, P.degree = 1) →
      ∑ P ∈ U, (((1 : ℕ) : ℤ) + 1) * (P.degree : ℤ) = 2 * (#U : ℤ) := by
    intro U hU
    calc
      ∑ P ∈ U, (((1 : ℕ) : ℤ) + 1) * (P.degree : ℤ) = ∑ _P ∈ U, (2 : ℤ) :=
        Finset.sum_congr rfl fun P hP ↦ by rw [hU P hP]; ring
      _ = 2 * (#U : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have heval_sum : ∀ (x : F) (U : Finset F), x ∉ U →
      (∑ c ∈ U, (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹) ∈
        (Place.adicOfIrreducible (irreducible_X_sub_C x)).integers ∧
      ExponentialSum.placeFieldTraceEval (Place.adicOfIrreducible (irreducible_X_sub_C x))
        (∑ c ∈ U, (RatFunc.X - RatFunc.C c : RatFunc F)⁻¹) = ∑ c ∈ U, (x + c)⁻¹ := by
    intro x U hxU
    induction U using Finset.cons_induction with
    | empty =>
      simp [(Place.adicOfIrreducible (irreducible_X_sub_C x)).integers.zero_mem]
    | cons c U hc ih =>
      rw [Finset.mem_cons, not_or] at hxU
      obtain ⟨hmU, heU⟩ := ih hxU.2
      have hmc := inv_X_sub_C_mem_integers_of_ne c fun h ↦ hxU.1 (hP_inj h)
      rw [Finset.sum_cons, Finset.sum_cons]
      refine ⟨add_mem hmc hmU, ?_⟩
      rw [placeFieldTraceEval_add_of_mem hmc hmU, placeFieldTraceEval_inv_X_sub_C hxU.1,
        CharTwo.sub_eq_add, heU]
  have heval_good : ∀ x : F, x ∉ T →
      ExponentialSum.placeFieldTraceEval (Place.adicOfIrreducible (irreducible_X_sub_C x)) R =
        (∑ c ∈ T, (x + c)⁻¹) + α * x := by
    intro x hxT
    obtain ⟨hmr0, her0⟩ := heval_sum x T hxT
    set Px := Place.adicOfIrreducible (irreducible_X_sub_C x)
    have hmX : algebraMap F (RatFunc F) α * RatFunc.X ∈ Px.integers :=
      mul_mem (Px.algebraMap_mem_integers α) (Place.X_mem_integers_adicOfIrreducible _)
    change ExponentialSum.placeFieldTraceEval Px
      (r0 + algebraMap F (RatFunc F) α * RatFunc.X) = _
    rw [placeFieldTraceEval_add_of_mem hmr0 hmX, her0,
      ExponentialSum.placeFieldTraceEval_smul,
      show (RatFunc.X : RatFunc F) = algebraMap F[X] (RatFunc F) X from RatFunc.algebraMap_X.symm,
      placeFieldTraceEval_polynomial_X_sub_C X x, eval_X]
  set Pgood : Finset (Place F (RatFunc F)) :=
    ((finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ Sfin)).filter (· ≠ Place.infty F)
  have hbij_place :
      ((∑ x ∈ Finset.univ \ T,
          BooleanFunction.zmod2Sign
            (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) : ℝ) : ℂ) =
        ∑ P ∈ Pgood,
          (FiniteField.traceAddChar 2 F (ExponentialSum.placeFieldTraceEval P R) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij
      (fun x _ ↦ Place.adicOfIrreducible (irreducible_X_sub_C x))
      (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ hP_inj h)
      (fun P hP ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨Place.degree_adicOfIrreducible_X_sub_C x, ?_⟩, Place.adicOfIrreducible_ne_infty _⟩
      intro hmem
      obtain ⟨c, hcT, heq⟩ := Finset.mem_image.mp hmem
      exact hx.2 (hP_inj heq ▸ hcT)
    · rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset] at hP
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP.1.1 with rfl | ⟨x, rfl⟩
      · exact (hP.2 rfl).elim
      · refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩, rfl⟩
        exact fun hxT ↦ hP.1.2 (Finset.mem_image_of_mem _ hxT)
    · rw [Finset.mem_sdiff] at hx
      rw [heval_good x hx.2, traceAddChar_two_eq_zmod2Sign, absTrace_add]
  have hsum_good :
      ‖((∑ x ∈ Finset.univ \ T,
          BooleanFunction.zmod2Sign
            (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) : ℝ) : ℂ)‖ ≤
        2 * (#T : ℝ) * Real.sqrt (Fintype.card F) := by
    by_cases hα : α = 0
    · have hr0_ne : r0 ≠ 0 := by
        intro h0
        rw [h0, Place.ord_zero] at hr0_infty_pos
        exact lt_irrefl 0 hr0_infty_pos
      have hR_inf0 : ExponentialSum.placeFieldTraceEval (Place.infty F) R = 0 := by
        have hR0 : R = r0 := by simp [R, hα]
        have hmem_inf : r0 ∈ (Place.infty F).integers :=
          (Place.infty F).mem_integers_iff_ord_nonneg.mpr hr0_infty_pos.le
        rw [hR0]
        refine ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one (Place.degree_infty F)
          hmem_inf 0 ?_
        rw [map_zero,
          (Place.infty F).residue_eq_zero_iff_ord_pos (fun h0 ↦ hr0_ne (by simpa using h0))]
        exact hr0_infty_pos
      have hS_eq : S = Sfin := by simp [S, hα]
      have hdiff1 :
          ∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
              (FiniteField.traceAddChar 2 F (ExponentialSum.placeFieldTraceEval P R) : ℂ) =
            1 + ((∑ x ∈ Finset.univ \ T,
              BooleanFunction.zmod2Sign
                (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) : ℝ) : ℂ) := by
        have hmem_inf : Place.infty F ∈
            (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ Sfin) := by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          refine ⟨Place.degree_infty F, ?_⟩
          intro hmem
          obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hmem
          exact Place.adicOfIrreducible_ne_infty _ heq
        have herase_eq : ((finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ Sfin)).erase
            (Place.infty F) = Pgood := by
          ext P
          simp [Pgood, Finset.mem_erase, Finset.mem_filter, and_comm]
        rw [hS_eq, ← Finset.add_sum_erase _ _ hmem_inf, hR_inf0, AddChar.map_zero_eq_one,
          herase_eq, hbij_place]
      have hweil_sub : ‖∑ P ∈ (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
          (FiniteField.traceAddChar 2 F (ExponentialSum.placeFieldTraceEval P R) : ℂ)‖ ≤
          (2 * (#T : ℝ) - 2) * Real.sqrt (Fintype.card F) := by
        refine hweil.trans_eq ?_
        rw [hsum_deg_of S hdeg_S, hS_eq, hSfin_card]
        push_cast
        ring
      have hsqrt1 : 1 ≤ Real.sqrt (Fintype.card F) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
      have htri := norm_sub_le
        (1 + ((∑ x ∈ Finset.univ \ T,
          BooleanFunction.zmod2Sign
            (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) : ℝ) : ℂ)) 1
      rw [add_sub_cancel_left, ← hdiff1, norm_one] at htri
      linarith
    · have hS_eq : (finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S) = Pgood := by
        ext P
        simp only [Pgood, S, hα, ↓reduceIte, Finset.mem_filter, Finset.mem_insert, not_or]
        tauto
      have hcoeff_le :
          ((2 * (0 : ℤ) - 2 + ∑ P ∈ S, (((1 : ℕ) : ℤ) + 1) * (P.degree : ℤ) : ℤ) : ℝ) ≤
            2 * (#T : ℝ) := by
        have hcard_le : #S ≤ #T + 1 := by
          simp only [S, hα, ↓reduceIte]
          exact (Finset.card_insert_le _ _).trans (by rw [hSfin_card])
        rw [hsum_deg_of S hdeg_S]
        exact_mod_cast (by omega : 2 * (0 : ℤ) - 2 + 2 * (#S : ℤ) ≤ 2 * (#T : ℤ))
      rw [hbij_place, ← hS_eq]
      exact hweil.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.sqrt_nonneg _))
  rw [Complex.norm_real, Real.norm_eq_abs] at hsum_good
  have hpart : (∑ x : F, BooleanFunction.zmod2Sign
      (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x))) =
      (∑ x ∈ Finset.univ \ T, BooleanFunction.zmod2Sign
        (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x))) +
      ∑ x ∈ T, BooleanFunction.zmod2Sign
        (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) :=
    (Finset.sum_sdiff (Finset.subset_univ T)).symm
  rw [hpart]
  have hbad : |∑ x ∈ T,
      BooleanFunction.zmod2Sign
        (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x))| ≤ (#T : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [BooleanFunction.abs_zmod2Sign, Finset.sum_const, nsmul_eq_mul, mul_one, le_rfl]
  exact (abs_add_le _ _).trans (add_le_add hsum_good hbad)

/-- Bombieri–Weil bound on the Walsh transform of a first-order derivative of
`x ↦ absTrace F x⁻¹`: for `a ≠ 0` and every `α : F`,
`|walshTransform F (deriv a fun x ↦ absTrace F x⁻¹) α| ≤ 4 * √|F| + 2`. -/
theorem abs_walshTransform_deriv_one_finv_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) (α : F) :
    |walshTransform F (deriv a fun x : F ↦ absTrace F x⁻¹) α| ≤
      4 * Real.sqrt (Fintype.card F) + 2 := by
  classical
  set T : Finset F := {0, a}
  have hcard : #T = 2 := Finset.card_pair ha.symm
  have hbound := abs_sum_zmod2Sign_sum_inv_add_le T ⟨0, by simp [T]⟩ α
  rw [hcard, Nat.cast_ofNat] at hbound
  rw [walshTransform_apply]
  have heq : (∑ x : F, BooleanFunction.zmod2Sign
      (deriv a (fun y : F ↦ absTrace F y⁻¹) x + absTrace F (α * x))) =
      ∑ x : F, BooleanFunction.zmod2Sign
        (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    rw [Finset.sum_pair ha.symm, add_zero, absTrace_add, deriv_apply]
  rw [heq]
  linarith

/-- Bombieri–Weil bound on the Walsh transform of a second-order derivative of `x ↦ absTrace F x⁻¹`:
for `a ≠ 0` and `b ∉ ({0, a} : Set F)`, every `α : F` satisfies
`|walshTransform F (deriv b (deriv a fun x ↦ absTrace F x⁻¹)) α| ≤ 8 * √|F| + 4`. -/
theorem abs_walshTransform_deriv_two_finv_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a) (α : F) :
    |walshTransform F (deriv b (deriv a fun x : F ↦ absTrace F x⁻¹)) α| ≤
      8 * Real.sqrt (Fintype.card F) + 4 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hc03 : (0 : F) ≠ a + b := fun h ↦ hba (CharTwo.add_eq_zero.mp h.symm).symm
  have hc13 : a ≠ a + b := fun h ↦ hb0 (by
    have h' : a + 0 = a + b := by simpa using h
    exact (add_left_cancel h').symm)
  have hc23 : b ≠ a + b := fun h ↦ ha (by
    have h' : 0 + b = a + b := by simpa using h
    exact (add_right_cancel h').symm)
  set T : Finset F := {0, a, b, a + b}
  have h0_mem : (0 : F) ∉ ({a, b, a + b} : Finset F) := by
    simp [ha.symm, hb0.symm, hc03]
  have ha_mem : a ∉ ({b, a + b} : Finset F) := by
    simp [hba.symm, hc13]
  have hb_mem : b ∉ ({a + b} : Finset F) := by
    simp [hc23]
  have hcard : #T = 4 := by
    change #(insert 0 (insert a (insert b {a + b}))) = 4
    rw [Finset.card_insert_of_notMem h0_mem, Finset.card_insert_of_notMem ha_mem,
      Finset.card_insert_of_notMem hb_mem, Finset.card_singleton]
  have hbound := abs_sum_zmod2Sign_sum_inv_add_le T ⟨0, by simp [T]⟩ α
  rw [hcard, Nat.cast_ofNat] at hbound
  rw [walshTransform_apply]
  have heq : (∑ x : F, BooleanFunction.zmod2Sign
      (deriv b (deriv a fun y : F ↦ absTrace F y⁻¹) x + absTrace F (α * x))) =
      ∑ x : F, BooleanFunction.zmod2Sign
        (absTrace F (∑ c ∈ T, (x + c)⁻¹) + absTrace F (α * x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    have hsumT : ∑ c ∈ T, (x + c)⁻¹ =
        x⁻¹ + (x + a)⁻¹ + (x + b)⁻¹ + (x + (a + b))⁻¹ := by
      change ∑ c ∈ insert 0 (insert a (insert b {a + b})), (x + c)⁻¹ = _
      rw [Finset.sum_insert h0_mem, Finset.sum_insert ha_mem, Finset.sum_insert hb_mem,
        Finset.sum_singleton, add_zero]
      ring
    rw [hsumT]
    simp only [deriv_apply, ← absTrace_add]
    congr 1
    ring
  rw [heq]
  linarith

end WeilBounds

end Papers.arxiv_2309_11229
