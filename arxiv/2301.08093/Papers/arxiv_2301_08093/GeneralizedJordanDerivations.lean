module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Aziz, Arindam Ghosh, Om Prakash, "Some
   generalized Jordan maps on triangular rings force additivity", arXiv:2301.08093,
   https://arxiv.org/abs/2301.08093. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08093.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 2: Generalized Jordan Derivations on Triangular Rings

This module formalizes Section 2 (*Generalized Jordan Derivations on Triangular Rings*,
`main.tex` lines 153–515) of Sk Aziz, Arindam Ghosh, and Om Prakash, *"Some generalized Jordan
maps on triangular rings force additivity"* (`arXiv:2301.08093`):

- **Functional equations (`IsJordanMulMap`, `IsGenJordanMulMap`)**: the Jordan product equations
  $\tau(ab + ba) = \tau(a)b + a\tau(b) + \tau(b)a + b\tau(a)$ and
  $\delta(ab + ba) = \delta(a)b + a\tau(b) + \delta(b)a + b\tau(a)$ from Theorem 2.1
  (`\label{der1}`, lines 167–178), together with $\tau(0) = 0$ and $\delta(0) = 0$ (line 182).
- **Lemmas 2.2–2.6 (`lem1`–`lem5`, `\label{lem1}`–`\label{lem5}`, lines 184–430)**: piecewise
  additivity of $\delta$ across the Peirce corners $\mathcal{T}_{11}$, $\mathcal{T}_{12}$, and
  $\mathcal{T}_{22}$ when $\tau$ is additive.
- **Ferreira's Theorem 3.1 (`ferreira_2015_thm3_1`, lines 181 & 452)**: on a `2`-torsion-free
  triangular ring with unital corners, every map $\tau$ satisfying `IsJordanMulMap τ` is additive
  and a Jordan derivation.
- **Theorem 2.1 (`der1_of_tau_additive`, `der1`, lines 155–179 & 434–462) and
  characteristic-`2` counterexample (`der1_char_two_counterexample`)**: proof of Theorem 2.1 when
  $\tau$ is additive or $\mathcal{T}$ is `2`-torsion-free, together with a counterexample over
  $\mathbb{Z}/2\mathbb{Z}$ showing that `2`-torsion-freeness cannot be dropped when deducing
  additivity of $\tau$ and $\delta$ from the anticommutator equations alone.
- **Example 2.7 (`\label{ex1}`, lines 468–489) and Conjecture 2.8 (lines 493–514)**: verification
  of the explicit maps $\tau$ and $\delta$ on the non-unital triangular ring
  $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$, and formal statement of the non-unital
  Conjecture 2.8 (`NonUnitalGenJordanAdditivityConjectureFor`,
  `NonUnitalGenJordanAdditivityConjecture`).
-/

public section

namespace Papers.arxiv_2301_08093

open MulOpposite PaperLib _root_.FormalTriangular PaperLib.FormalTriangular

/-! ### 1. Generalized Jordan product functional equations -/

/-- The Jordan product functional equation
`τ (a * b + b * a) = τ a * b + a * τ b + τ b * a + b * τ a` (`main.tex` lines 173–175), without
assuming additivity of `τ` a priori. -/
def IsJordanMulMap {R : Type*} [NonUnitalNonAssocRing R] (τ : R → R) : Prop :=
  ∀ a b : R, τ (a * b + b * a) = τ a * b + a * τ b + τ b * a + b * τ a

/-- Definitional unfolding of `IsJordanMulMap`. -/
theorem isJordanMulMap_def {R : Type*} [NonUnitalNonAssocRing R] (τ : R → R) :
    IsJordanMulMap τ =
      ∀ a b : R, τ (a * b + b * a) = τ a * b + a * τ b + τ b * a + b * τ a := by rfl

@[simp, grind =]
theorem isJordanMulMap_iff {R : Type*} [NonUnitalNonAssocRing R] {τ : R → R} :
    IsJordanMulMap τ ↔
      ∀ a b : R, τ (a * b + b * a) = τ a * b + a * τ b + τ b * a + b * τ a := by rfl

/-- Any map satisfying `IsJordanMulMap` sends `0` to `0`. -/
theorem IsJordanMulMap.map_zero {R : Type*} [NonUnitalNonAssocRing R]
    {τ : R → R} (hτ : IsJordanMulMap τ) : τ 0 = 0 := by
  simpa using hτ 0 0

/-- The generalized Jordan product functional equation
`δ (a * b + b * a) = δ a * b + a * τ b + δ b * a + b * τ a` (`main.tex` lines 168–170), without
assuming additivity of `δ` or `τ` a priori. -/
def IsGenJordanMulMap {R : Type*} [NonUnitalNonAssocRing R] (δ τ : R → R) : Prop :=
  ∀ a b : R, δ (a * b + b * a) = δ a * b + a * τ b + δ b * a + b * τ a

/-- Definitional unfolding of `IsGenJordanMulMap`. -/
theorem isGenJordanMulMap_def {R : Type*} [NonUnitalNonAssocRing R] (δ τ : R → R) :
    IsGenJordanMulMap δ τ =
      ∀ a b : R, δ (a * b + b * a) = δ a * b + a * τ b + δ b * a + b * τ a := by rfl

@[simp, grind =]
theorem isGenJordanMulMap_iff {R : Type*} [NonUnitalNonAssocRing R] {δ τ : R → R} :
    IsGenJordanMulMap δ τ ↔
      ∀ a b : R, δ (a * b + b * a) = δ a * b + a * τ b + δ b * a + b * τ a := by rfl

/-- Any map `δ` satisfying `IsGenJordanMulMap δ τ` sends `0` to `0`
(`main.tex` line 182: *"Note that $\delta(0)=0$"*). -/
theorem IsGenJordanMulMap.map_zero {R : Type*} [NonUnitalNonAssocRing R]
    {δ τ : R → R} (hδ : IsGenJordanMulMap δ τ) : δ 0 = 0 := by
  simpa using hδ 0 0

/-- Every map satisfying `IsJordanMulMap τ` satisfies `IsGenJordanMulMap τ τ`. -/
theorem IsJordanMulMap.isGenJordanMulMap {R : Type*} [NonUnitalNonAssocRing R]
    {τ : R → R} (hτ : IsJordanMulMap τ) : IsGenJordanMulMap τ τ :=
  hτ

/-! ### 2. Lemmas 2.2–2.6 (`\label{lem1}`–`\label{lem5}`) -/

private lemma sub_mul_eq_zero_of_genJordan {R : Type*} [NonUnitalRing R]
    {δ τ : R → R} (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ)
    (x₁ x₂ y : R)
    (hsplit : δ ((x₁ + x₂) * y + y * (x₁ + x₂)) =
      δ (x₁ * y + y * x₁) + δ (x₂ * y + y * x₂)) :
    (δ (x₁ + x₂) - δ x₁ - δ x₂) * y = 0 := by
  have hτ' := isAdditiveMap_iff.mp hτ
  rw [hδ (x₁ + x₂) y, hδ x₁ y, hδ x₂ y, hτ' x₁ x₂] at hsplit
  have hcancel :
      (δ (x₁ + x₂) - δ x₁ - δ x₂) * y =
        (δ (x₁ + x₂) * y + (x₁ + x₂) * τ y + δ y * (x₁ + x₂) + y * (τ x₁ + τ x₂)) -
          ((δ x₁ * y + x₁ * τ y + δ y * x₁ + y * τ x₁) +
            (δ x₂ * y + x₂ * τ y + δ y * x₂ + y * τ x₂)) := by noncomm_ring
  rw [hcancel, hsplit, sub_self]

private lemma sub_three_mul_eq_zero_of_genJordan {R : Type*} [NonUnitalRing R]
    {δ τ : R → R} (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ)
    (x₁ x₂ x₃ y : R)
    (hsplit : δ ((x₁ + x₂ + x₃) * y + y * (x₁ + x₂ + x₃)) =
      δ (x₁ * y + y * x₁) + δ (x₂ * y + y * x₂) + δ (x₃ * y + y * x₃)) :
    (δ (x₁ + x₂ + x₃) - δ x₁ - δ x₂ - δ x₃) * y = 0 := by
  have hτ' := isAdditiveMap_iff.mp hτ
  rw [hδ (x₁ + x₂ + x₃) y, hδ x₁ y, hδ x₂ y, hδ x₃ y, hτ' (x₁ + x₂) x₃, hτ' x₁ x₂] at hsplit
  have hcancel :
      (δ (x₁ + x₂ + x₃) - δ x₁ - δ x₂ - δ x₃) * y =
        (δ (x₁ + x₂ + x₃) * y + (x₁ + x₂ + x₃) * τ y + δ y * (x₁ + x₂ + x₃) +
            y * (τ x₁ + τ x₂ + τ x₃)) -
          ((δ x₁ * y + x₁ * τ y + δ y * x₁ + y * τ x₁) +
            (δ x₂ * y + x₂ * τ y + δ y * x₂ + y * τ x₂) +
            (δ x₃ * y + x₃ * τ y + δ y * x₃ + y * τ x₃)) := by noncomm_ring
  rw [hcancel, hsplit, sub_self]

section Lemmas

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [IsTriangularBimodule A B M]

/-- **Lemma 2.2(i) (`\label{lem1}`, `main.tex` lines 184–265)**: for $a \in \mathcal{T}_{11}$ and
$m \in \mathcal{T}_{12}$, $\delta(a + m) = \delta(a) + \delta(m)$. -/
theorem lem1_left {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (a : A) (m : M) :
    δ (diagLeft A B M a + offDiagMk A B M m) =
      δ (diagLeft A B M a) + δ (offDiagMk A B M m) := by
  rw [← sub_eq_zero, ← sub_sub]
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun b ↦ ?_) (fun m' ↦ ?_)
  · refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h0 : diagLeft A B M a * diagRight A B M b + diagRight A B M b * diagLeft A B M a = 0 := by
      ext <;> simp
    have h1 : (diagLeft A B M a + offDiagMk A B M m) * diagRight A B M b +
        diagRight A B M b * (diagLeft A B M a + offDiagMk A B M m) =
        offDiagMk A B M m * diagRight A B M b + diagRight A B M b * offDiagMk A B M m := by
      ext <;> simp
    rw [h1, h0, hδ.map_zero, zero_add]
  · refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h0 : offDiagMk A B M m * offDiagMk A B M m' +
        offDiagMk A B M m' * offDiagMk A B M m = 0 := by ext <;> simp
    have h1 : (diagLeft A B M a + offDiagMk A B M m) * offDiagMk A B M m' +
        offDiagMk A B M m' * (diagLeft A B M a + offDiagMk A B M m) =
        diagLeft A B M a * offDiagMk A B M m' + offDiagMk A B M m' * diagLeft A B M a := by
      ext <;> simp
    rw [h1, h0, hδ.map_zero, add_zero]

/-- **Lemma 2.2(ii) (`\label{lem1}`, `main.tex` lines 184–265)**: for $b \in \mathcal{T}_{22}$ and
$m \in \mathcal{T}_{12}$, $\delta(b + m) = \delta(b) + \delta(m)$. -/
theorem lem1_right {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (b : B) (m : M) :
    δ (diagRight A B M b + offDiagMk A B M m) =
      δ (diagRight A B M b) + δ (offDiagMk A B M m) := by
  rw [← sub_eq_zero, ← sub_sub]
  set D := δ (diagRight A B M b + offDiagMk A B M m) -
    δ (diagRight A B M b) - δ (offDiagMk A B M m)
  have hfst : D.fst = 0 := by
    refine fst_eq_zero_of_mul_offDiagMk fun m' ↦ ?_
    refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h0 : offDiagMk A B M m * offDiagMk A B M m' +
        offDiagMk A B M m' * offDiagMk A B M m = 0 := by ext <;> simp
    have h1 : (diagRight A B M b + offDiagMk A B M m) * offDiagMk A B M m' +
        offDiagMk A B M m' * (diagRight A B M b + offDiagMk A B M m) =
        diagRight A B M b * offDiagMk A B M m' + offDiagMk A B M m' * diagRight A B M b := by
      ext <;> simp
    rw [h1, h0, hδ.map_zero, add_zero]
  have hy : D * ⟨-1, 0, 1⟩ = 0 := by
    refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h0 : offDiagMk A B M m * (⟨-1, 0, 1⟩ : FormalTriangular A B M) +
        (⟨-1, 0, 1⟩ : FormalTriangular A B M) * offDiagMk A B M m = 0 := by ext <;> simp
    have h1 : (diagRight A B M b + offDiagMk A B M m) * (⟨-1, 0, 1⟩ : FormalTriangular A B M) +
        (⟨-1, 0, 1⟩ : FormalTriangular A B M) * (diagRight A B M b + offDiagMk A B M m) =
        diagRight A B M b * (⟨-1, 0, 1⟩ : FormalTriangular A B M) +
          (⟨-1, 0, 1⟩ : FormalTriangular A B M) * diagRight A B M b := by
      rw [add_mul, mul_add]
      have hre :
          diagRight A B M b * (⟨-1, 0, 1⟩ : FormalTriangular A B M) +
              offDiagMk A B M m * ⟨-1, 0, 1⟩ +
              (⟨-1, 0, 1⟩ * diagRight A B M b + ⟨-1, 0, 1⟩ * offDiagMk A B M m) =
            (diagRight A B M b * ⟨-1, 0, 1⟩ + ⟨-1, 0, 1⟩ * diagRight A B M b) +
              (offDiagMk A B M m * ⟨-1, 0, 1⟩ + ⟨-1, 0, 1⟩ * offDiagMk A B M m) := by abel
      rw [hre, h0, add_zero]
    rw [h1, h0, hδ.map_zero, add_zero]
  exact FormalTriangular.ext hfst (by simpa using congrArg offDiag hy)
    (by simpa using congrArg snd hy)

/-- **Lemma 2.2 (`\label{lem1}`, `main.tex` lines 184–193)**: combined statement of (i) and (ii). -/
theorem lem1 {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (a : A) (b : B) (m : M) :
    δ (diagLeft A B M a + offDiagMk A B M m) =
        δ (diagLeft A B M a) + δ (offDiagMk A B M m) ∧
      δ (diagRight A B M b + offDiagMk A B M m) =
        δ (diagRight A B M b) + δ (offDiagMk A B M m) :=
  ⟨lem1_left hδ hτ a m, lem1_right hδ hτ b m⟩

omit [IsTriangularBimodule A B M] in
private lemma genJordan_mul_offDiagMk_add
    {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (a : A) (b : B) (m n : M)
    (hδL : δ (diagLeft A B M a + offDiagMk A B M n) =
      δ (diagLeft A B M a) + δ (offDiagMk A B M n))
    (hδR : δ (diagRight A B M b + offDiagMk A B M m) =
      δ (diagRight A B M b) + δ (offDiagMk A B M m))
    (hτL : τ (diagLeft A B M a + offDiagMk A B M n) =
      τ (diagLeft A B M a) + τ (offDiagMk A B M n))
    (hτR : τ (diagRight A B M b + offDiagMk A B M m) =
      τ (diagRight A B M b) + τ (offDiagMk A B M m)) :
    δ (diagLeft A B M a * offDiagMk A B M m + offDiagMk A B M n * diagRight A B M b) =
      δ (diagLeft A B M a * offDiagMk A B M m) +
        δ (offDiagMk A B M n * diagRight A B M b) := by
  have hprod :
      diagLeft A B M a * offDiagMk A B M m + offDiagMk A B M n * diagRight A B M b =
        (diagLeft A B M a + offDiagMk A B M n) * (diagRight A B M b + offDiagMk A B M m) +
          (diagRight A B M b + offDiagMk A B M m) * (diagLeft A B M a + offDiagMk A B M n) := by
    ext <;> simp [add_comm]
  have h1 := hδ (diagLeft A B M a + offDiagMk A B M n) (diagRight A B M b + offDiagMk A B M m)
  rw [← hprod, hδL, hδR, hτL, hτR] at h1
  have hma : offDiagMk A B M m * diagLeft A B M a = 0 := by ext <;> simp
  have hbn : diagRight A B M b * offDiagMk A B M n = 0 := by ext <;> simp
  have hmn : offDiagMk A B M n * offDiagMk A B M m +
      offDiagMk A B M m * offDiagMk A B M n = 0 := by ext <;> simp
  have hab : diagLeft A B M a * diagRight A B M b +
      diagRight A B M b * diagLeft A B M a = 0 := by ext <;> simp
  have h2 := hδ (diagLeft A B M a) (offDiagMk A B M m)
  have h3 := hδ (offDiagMk A B M n) (diagRight A B M b)
  have h4 := hδ (offDiagMk A B M n) (offDiagMk A B M m)
  have h5 := hδ (diagLeft A B M a) (diagRight A B M b)
  rw [hma, add_zero] at h2
  rw [hbn, add_zero] at h3
  rw [hmn, hδ.map_zero] at h4
  rw [hab, hδ.map_zero] at h5
  have hsum :
      (δ (diagLeft A B M a) + δ (offDiagMk A B M n)) *
          (diagRight A B M b + offDiagMk A B M m) +
        (diagLeft A B M a + offDiagMk A B M n) *
          (τ (diagRight A B M b) + τ (offDiagMk A B M m)) +
        (δ (diagRight A B M b) + δ (offDiagMk A B M m)) *
          (diagLeft A B M a + offDiagMk A B M n) +
        (diagRight A B M b + offDiagMk A B M m) *
          (τ (diagLeft A B M a) + τ (offDiagMk A B M n)) =
      (δ (diagLeft A B M a) * offDiagMk A B M m + diagLeft A B M a * τ (offDiagMk A B M m) +
          δ (offDiagMk A B M m) * diagLeft A B M a + offDiagMk A B M m * τ (diagLeft A B M a)) +
        (δ (offDiagMk A B M n) * diagRight A B M b + offDiagMk A B M n * τ (diagRight A B M b) +
          δ (diagRight A B M b) * offDiagMk A B M n +
          diagRight A B M b * τ (offDiagMk A B M n)) +
        (δ (offDiagMk A B M n) * offDiagMk A B M m + offDiagMk A B M n * τ (offDiagMk A B M m) +
          δ (offDiagMk A B M m) * offDiagMk A B M n +
          offDiagMk A B M m * τ (offDiagMk A B M n)) +
        (δ (diagLeft A B M a) * diagRight A B M b + diagLeft A B M a * τ (diagRight A B M b) +
          δ (diagRight A B M b) * diagLeft A B M a +
          diagRight A B M b * τ (diagLeft A B M a)) := by noncomm_ring
  rw [h1, hsum, ← h2, ← h3, ← h4, ← h5, add_zero, add_zero]

/-- **Lemma 2.3 (`\label{lem2}`, `main.tex` lines 267–290)**: for $a \in \mathcal{T}_{11}$,
$b \in \mathcal{T}_{22}$, and $m, n \in \mathcal{T}_{12}$,
$\delta(am + nb) = \delta(am) + \delta(nb)$. -/
theorem lem2 {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (a : A) (b : B) (m n : M) :
    δ (diagLeft A B M a * offDiagMk A B M m + offDiagMk A B M n * diagRight A B M b) =
      δ (diagLeft A B M a * offDiagMk A B M m) +
        δ (offDiagMk A B M n * diagRight A B M b) :=
  genJordan_mul_offDiagMk_add hδ a b m n (lem1_left hδ hτ a n) (lem1_right hδ hτ b m)
    (isAdditiveMap_iff.mp hτ _ _) (isAdditiveMap_iff.mp hτ _ _)

/-- **Lemma 2.4 (`\label{lem3}`, `main.tex` lines 294–304)**: for $m, n \in \mathcal{T}_{12}$,
$\delta(m + n) = \delta(m) + \delta(n)$. -/
theorem lem3 {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (m n : M) :
    δ (offDiagMk A B M m + offDiagMk A B M n) =
      δ (offDiagMk A B M m) + δ (offDiagMk A B M n) := by
  have h := lem2 hδ hτ 1 1 m n
  have hm : diagLeft A B M 1 * offDiagMk A B M m = offDiagMk A B M m := by ext <;> simp
  have hn : offDiagMk A B M n * diagRight A B M 1 = offDiagMk A B M n := by ext <;> simp
  rwa [hm, hn] at h

/-- **Lemma 2.5(i) (`\label{lem4}`, `main.tex` lines 307–374)**: for
$a_1, a_2 \in \mathcal{T}_{11}$, $\delta(a_1 + a_2) = \delta(a_1) + \delta(a_2)$. -/
theorem lem4_left {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (a₁ a₂ : A) :
    δ (diagLeft A B M a₁ + diagLeft A B M a₂) =
      δ (diagLeft A B M a₁) + δ (diagLeft A B M a₂) := by
  rw [← sub_eq_zero, ← sub_sub]
  refine eq_zero_of_mul_diagRight_and_mul_offDiagMk (fun b ↦ ?_) (fun m ↦ ?_)
  · refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h01 : diagLeft A B M a₁ * diagRight A B M b +
        diagRight A B M b * diagLeft A B M a₁ = 0 := by ext <;> simp
    have h02 : diagLeft A B M a₂ * diagRight A B M b +
        diagRight A B M b * diagLeft A B M a₂ = 0 := by ext <;> simp
    have h12 : (diagLeft A B M a₁ + diagLeft A B M a₂) * diagRight A B M b +
        diagRight A B M b * (diagLeft A B M a₁ + diagLeft A B M a₂) = 0 := by ext <;> simp
    rw [h12, h01, h02, hδ.map_zero, add_zero]
  · refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h01 : diagLeft A B M a₁ * offDiagMk A B M m +
        offDiagMk A B M m * diagLeft A B M a₁ = offDiagMk A B M (a₁ • m) := by ext <;> simp
    have h02 : diagLeft A B M a₂ * offDiagMk A B M m +
        offDiagMk A B M m * diagLeft A B M a₂ = offDiagMk A B M (a₂ • m) := by ext <;> simp
    have h12 : (diagLeft A B M a₁ + diagLeft A B M a₂) * offDiagMk A B M m +
        offDiagMk A B M m * (diagLeft A B M a₁ + diagLeft A B M a₂) =
        offDiagMk A B M (a₁ • m) + offDiagMk A B M (a₂ • m) := by ext <;> simp [add_smul]
    rw [h12, h01, h02, lem3 hδ hτ (a₁ • m) (a₂ • m)]

omit [IsTriangularBimodule A B M] in
private lemma delta_diagRight_mul_one {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (b : B) :
    δ (diagRight A B M b) * diagRight A B M 1 +
        δ (diagRight A B M 1 + diagRight A B M 1) * diagRight A B M b =
      diagRight A B M b * τ (diagRight A B M 1) * diagRight A B M 1 +
        δ (diagRight A B M 1) * diagRight A B M b +
        diagRight A B M 1 * τ (diagRight A B M b) * diagRight A B M 1 +
        δ (diagRight A B M 1) * (diagRight A B M b + diagRight A B M b) := by
  have hτ' := isAdditiveMap_iff.mp hτ
  set x := diagRight A B M b
  set e₂ := diagRight A B M 1
  have hxe : x * e₂ = x := by ext <;> simp [x, e₂]
  have hex : e₂ * x = x := by ext <;> simp [x, e₂]
  have hee : e₂ * e₂ = e₂ := by ext <;> simp [e₂]
  have h2x : x * e₂ + e₂ * x = x + x := by rw [hxe, hex]
  have h4x₁ : (x + x) * e₂ + e₂ * (x + x) = (x + x) + (x + x) := by
    rw [add_mul, mul_add, hxe, hex]
  have h4x₂ : x * (e₂ + e₂) + (e₂ + e₂) * x = (x + x) + (x + x) := by
    rw [mul_add, add_mul, hxe, hex]
  have hw1 := hδ (x + x) e₂
  have hw2 := hδ x (e₂ + e₂)
  have hdx := hδ x e₂
  rw [h2x] at hdx
  have hdxe : (δ x * e₂ + x * τ e₂ + δ e₂ * x + e₂ * τ x) * e₂ =
      δ x * e₂ + x * τ e₂ * e₂ + δ e₂ * x + e₂ * τ x * e₂ := by
    simp only [add_mul, mul_assoc, hee, hxe]
  rw [h4x₁, hdx, hdxe, hτ' x x] at hw1
  rw [h4x₂, hτ' e₂ e₂] at hw2
  have heq := hw2.symm.trans hw1
  have hsimp :
      (δ x * e₂ + δ (e₂ + e₂) * x) -
        (x * τ e₂ * e₂ + δ e₂ * x + e₂ * τ x * e₂ + δ e₂ * (x + x)) =
      (δ x * (e₂ + e₂) + x * (τ e₂ + τ e₂) + δ (e₂ + e₂) * x + (e₂ + e₂) * τ x) -
        ((δ x * e₂ + x * τ e₂ * e₂ + δ e₂ * x + e₂ * τ x * e₂) +
          (x + x) * τ e₂ + δ e₂ * (x + x) + e₂ * (τ x + τ x)) := by noncomm_ring
  exact sub_eq_zero.mp (hsimp.trans (sub_eq_zero.mpr heq))

/-- **Lemma 2.5(ii) (`\label{lem4}`, `main.tex` lines 307–374)**: for
$b_1, b_2 \in \mathcal{T}_{22}$, $\delta(b_1 + b_2) = \delta(b_1) + \delta(b_2)$. -/
theorem lem4_right {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (b₁ b₂ : B) :
    δ (diagRight A B M b₁ + diagRight A B M b₂) =
      δ (diagRight A B M b₁) + δ (diagRight A B M b₂) := by
  rw [← sub_eq_zero, ← sub_sub]
  set D := δ (diagRight A B M b₁ + diagRight A B M b₂) -
    δ (diagRight A B M b₁) - δ (diagRight A B M b₂)
  have hfst : D.fst = 0 := by
    refine fst_eq_zero_of_mul_offDiagMk fun m ↦ ?_
    refine sub_mul_eq_zero_of_genJordan hδ hτ _ _ _ ?_
    have h01 : diagRight A B M b₁ * offDiagMk A B M m +
        offDiagMk A B M m * diagRight A B M b₁ = offDiagMk A B M (op b₁ • m) := by ext <;> simp
    have h02 : diagRight A B M b₂ * offDiagMk A B M m +
        offDiagMk A B M m * diagRight A B M b₂ = offDiagMk A B M (op b₂ • m) := by ext <;> simp
    have h12 : (diagRight A B M b₁ + diagRight A B M b₂) * offDiagMk A B M m +
        offDiagMk A B M m * (diagRight A B M b₁ + diagRight A B M b₂) =
        offDiagMk A B M (op b₁ • m) + offDiagMk A B M (op b₂ • m) := by ext <;> simp [add_smul]
    rw [h12, h01, h02, lem3 hδ hτ (op b₁ • m) (op b₂ • m)]
  have he₂ : D * diagRight A B M 1 = 0 := by
    have h1 := delta_diagRight_mul_one hδ hτ b₁
    have h2 := delta_diagRight_mul_one hδ hτ b₂
    have h12 := delta_diagRight_mul_one hδ hτ (b₁ + b₂)
    rw [diagRight_add, isAdditiveMap_iff.mp hτ (diagRight A B M b₁) (diagRight A B M b₂)] at h12
    have hlin :
        D * diagRight A B M 1 =
          (δ (diagRight A B M b₁ + diagRight A B M b₂) * diagRight A B M 1 +
              δ (diagRight A B M 1 + diagRight A B M 1) *
                (diagRight A B M b₁ + diagRight A B M b₂)) -
            ((δ (diagRight A B M b₁) * diagRight A B M 1 +
                δ (diagRight A B M 1 + diagRight A B M 1) * diagRight A B M b₁) +
              (δ (diagRight A B M b₂) * diagRight A B M 1 +
                δ (diagRight A B M 1 + diagRight A B M 1) * diagRight A B M b₂)) := by
      dsimp only [D]; noncomm_ring
    rw [hlin, h12, h1, h2]
    noncomm_ring
  exact FormalTriangular.ext hfst (by simpa using congrArg offDiag he₂)
    (by simpa using congrArg snd he₂)

/-- **Lemma 2.5 (`\label{lem4}`, `main.tex` lines 307–316)**: combined statement of (i) and (ii). -/
theorem lem4 {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (a₁ a₂ : A) (b₁ b₂ : B) :
    δ (diagLeft A B M a₁ + diagLeft A B M a₂) =
        δ (diagLeft A B M a₁) + δ (diagLeft A B M a₂) ∧
      δ (diagRight A B M b₁ + diagRight A B M b₂) =
        δ (diagRight A B M b₁) + δ (diagRight A B M b₂) :=
  ⟨lem4_left hδ hτ a₁ a₂, lem4_right hδ hτ b₁ b₂⟩

/-- **Lemma 2.6 (`\label{lem5}`, `main.tex` lines 376–430)**: for $a \in \mathcal{T}_{11}$,
$m \in \mathcal{T}_{12}$, and $b \in \mathcal{T}_{22}$,
$\delta(a + m + b) = \delta(a) + \delta(m) + \delta(b)$. -/
theorem lem5 {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsAdditiveMap τ) (a : A) (m : M) (b : B) :
    δ (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
      δ (diagLeft A B M a) + δ (offDiagMk A B M m) + δ (diagRight A B M b) := by
  rw [← sub_eq_zero, ← sub_sub, ← sub_sub]
  refine eq_zero_of_mul_diagRight_and_mul_diagLeft (fun b' ↦ ?_) (fun a' ↦ ?_)
  · refine sub_three_mul_eq_zero_of_genJordan hδ hτ _ _ _ _ ?_
    have h1 : diagLeft A B M a * diagRight A B M b' +
        diagRight A B M b' * diagLeft A B M a = 0 := by ext <;> simp
    have h2 : offDiagMk A B M m * diagRight A B M b' +
        diagRight A B M b' * offDiagMk A B M m = offDiagMk A B M (op b' • m) := by ext <;> simp
    have h3 : diagRight A B M b * diagRight A B M b' +
        diagRight A B M b' * diagRight A B M b = diagRight A B M (b * b' + b' * b) := by
      ext <;> simp
    have h123 : (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) * diagRight A B M b' +
        diagRight A B M b' * (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
        diagRight A B M (b * b' + b' * b) + offDiagMk A B M (op b' • m) := by ext <;> simp
    rw [h123, h1, h2, h3, hδ.map_zero, zero_add, add_comm (δ (offDiagMk A B M (op b' • m))),
      lem1_right hδ hτ (b * b' + b' * b) (op b' • m)]
  · refine sub_three_mul_eq_zero_of_genJordan hδ hτ _ _ _ _ ?_
    have h1 : diagLeft A B M a * diagLeft A B M a' +
        diagLeft A B M a' * diagLeft A B M a = diagLeft A B M (a * a' + a' * a) := by ext <;> simp
    have h2 : offDiagMk A B M m * diagLeft A B M a' +
        diagLeft A B M a' * offDiagMk A B M m = offDiagMk A B M (a' • m) := by ext <;> simp
    have h3 : diagRight A B M b * diagLeft A B M a' +
        diagLeft A B M a' * diagRight A B M b = 0 := by ext <;> simp
    have h123 : (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) * diagLeft A B M a' +
        diagLeft A B M a' * (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
        diagLeft A B M (a * a' + a' * a) + offDiagMk A B M (a' • m) := by ext <;> simp
    rw [h123, h1, h2, h3, hδ.map_zero, add_zero, lem1_left hδ hτ (a * a' + a' * a) (a' • m)]

end Lemmas

/-! ### 3. Ferreira's Theorem 3.1 (`\cite{ferreira2015jordan}`) and Theorem 2.1 -/

section FerreiraAndTheorem21

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [IsTriangularBimodule A B M]

private lemma anticommutator_sub_eq_zero_of_jordanMul {R : Type*} [NonUnitalRing R]
    {τ : R → R} (hτ : IsJordanMulMap τ) (x₁ x₂ y : R)
    (hsplit : τ ((x₁ + x₂) * y + y * (x₁ + x₂)) =
      τ (x₁ * y + y * x₁) + τ (x₂ * y + y * x₂)) :
    (τ (x₁ + x₂) - τ x₁ - τ x₂) * y + y * (τ (x₁ + x₂) - τ x₁ - τ x₂) = 0 := by
  rw [hτ (x₁ + x₂) y, hτ x₁ y, hτ x₂ y] at hsplit
  have hcancel :
      (τ (x₁ + x₂) - τ x₁ - τ x₂) * y + y * (τ (x₁ + x₂) - τ x₁ - τ x₂) =
        (τ (x₁ + x₂) * y + (x₁ + x₂) * τ y + τ y * (x₁ + x₂) + y * τ (x₁ + x₂)) -
          ((τ x₁ * y + x₁ * τ y + τ y * x₁ + y * τ x₁) +
            (τ x₂ * y + x₂ * τ y + τ y * x₂ + y * τ x₂)) := by noncomm_ring
  rw [hcancel, hsplit, sub_self]

private lemma anticommutator_sub_three_eq_zero_of_jordanMul {R : Type*} [NonUnitalRing R]
    {τ : R → R} (hτ : IsJordanMulMap τ) (x₁ x₂ x₃ y : R)
    (hsplit : τ ((x₁ + x₂ + x₃) * y + y * (x₁ + x₂ + x₃)) =
      τ (x₁ * y + y * x₁) + τ (x₂ * y + y * x₂) + τ (x₃ * y + y * x₃)) :
    (τ (x₁ + x₂ + x₃) - τ x₁ - τ x₂ - τ x₃) * y +
      y * (τ (x₁ + x₂ + x₃) - τ x₁ - τ x₂ - τ x₃) = 0 := by
  rw [hτ (x₁ + x₂ + x₃) y, hτ x₁ y, hτ x₂ y, hτ x₃ y] at hsplit
  have hcancel :
      (τ (x₁ + x₂ + x₃) - τ x₁ - τ x₂ - τ x₃) * y +
          y * (τ (x₁ + x₂ + x₃) - τ x₁ - τ x₂ - τ x₃) =
        (τ (x₁ + x₂ + x₃) * y + (x₁ + x₂ + x₃) * τ y +
            τ y * (x₁ + x₂ + x₃) + y * τ (x₁ + x₂ + x₃)) -
          ((τ x₁ * y + x₁ * τ y + τ y * x₁ + y * τ x₁) +
            (τ x₂ * y + x₂ * τ y + τ y * x₂ + y * τ x₂) +
            (τ x₃ * y + x₃ * τ y + τ y * x₃ + y * τ x₃)) := by noncomm_ring
  rw [hcancel, hsplit, sub_self]

omit [IsTriangularBimodule A B M] in
private lemma offDiag_and_snd_eq_zero_of_anticommutator_diagRight_one
    [IsTwoTorsionFree (FormalTriangular A B M)] {D : FormalTriangular A B M}
    (h : D * diagRight A B M 1 + diagRight A B M 1 * D = 0) :
    D.offDiag = 0 ∧ D.snd = 0 := by
  have hoff : D.offDiag = 0 := by simpa using congrArg offDiag h
  have hsnd2 : D.snd + D.snd = 0 := by simpa using congrArg snd h
  have hdiag : (2 : ℕ) • diagRight A B M D.snd = 0 := by
    rw [two_nsmul, ← diagRight_add, hsnd2, diagRight_zero]
  exact ⟨hoff, congrArg snd (eq_zero_of_two_nsmul_eq_zero hdiag)⟩

omit [IsTriangularBimodule A B M] in
private lemma fst_and_offDiag_eq_zero_of_anticommutator_diagLeft_one
    [IsTwoTorsionFree (FormalTriangular A B M)] {D : FormalTriangular A B M}
    (h : D * diagLeft A B M 1 + diagLeft A B M 1 * D = 0) :
    D.fst = 0 ∧ D.offDiag = 0 := by
  have hoff : D.offDiag = 0 := by simpa using congrArg offDiag h
  have hfst2 : D.fst + D.fst = 0 := by simpa using congrArg fst h
  have hdiag : (2 : ℕ) • diagLeft A B M D.fst = 0 := by
    rw [two_nsmul, ← diagLeft_add, hfst2, diagLeft_zero]
  exact ⟨congrArg fst (eq_zero_of_two_nsmul_eq_zero hdiag), hoff⟩

private lemma tau_add_diagLeft_offDiagMk [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ)
    (a : A) (m : M) :
    τ (diagLeft A B M a + offDiagMk A B M m) =
      τ (diagLeft A B M a) + τ (offDiagMk A B M m) := by
  rw [← sub_eq_zero, ← sub_sub]
  set D := τ (diagLeft A B M a + offDiagMk A B M m) -
    τ (diagLeft A B M a) - τ (offDiagMk A B M m)
  have he₂ : D * diagRight A B M 1 + diagRight A B M 1 * D = 0 := by
    refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
    have h0 : diagLeft A B M a * diagRight A B M 1 +
        diagRight A B M 1 * diagLeft A B M a = 0 := by ext <;> simp
    have h1 : (diagLeft A B M a + offDiagMk A B M m) * diagRight A B M 1 +
        diagRight A B M 1 * (diagLeft A B M a + offDiagMk A B M m) =
        offDiagMk A B M m * diagRight A B M 1 + diagRight A B M 1 * offDiagMk A B M m := by
      ext <;> simp
    rw [h1, h0, hτ.map_zero, zero_add]
  obtain ⟨hoff, hsnd⟩ := offDiag_and_snd_eq_zero_of_anticommutator_diagRight_one he₂
  have hfst : D.fst = 0 := by
    refine IsTriangularBimodule.eq_zero_of_forall_left_smul (B := B) (M := M) fun m' ↦ ?_
    have hm' : D * offDiagMk A B M m' + offDiagMk A B M m' * D = 0 := by
      refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
      have h0 : offDiagMk A B M m * offDiagMk A B M m' +
          offDiagMk A B M m' * offDiagMk A B M m = 0 := by ext <;> simp
      have h1 : (diagLeft A B M a + offDiagMk A B M m) * offDiagMk A B M m' +
          offDiagMk A B M m' * (diagLeft A B M a + offDiagMk A B M m) =
          diagLeft A B M a * offDiagMk A B M m' + offDiagMk A B M m' * diagLeft A B M a := by
        ext <;> simp
      rw [h1, h0, hτ.map_zero, add_zero]
    simpa [hsnd] using congrArg offDiag hm'
  exact FormalTriangular.ext hfst hoff hsnd

private lemma tau_add_diagRight_offDiagMk [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ)
    (b : B) (m : M) :
    τ (diagRight A B M b + offDiagMk A B M m) =
      τ (diagRight A B M b) + τ (offDiagMk A B M m) := by
  rw [← sub_eq_zero, ← sub_sub]
  set D := τ (diagRight A B M b + offDiagMk A B M m) -
    τ (diagRight A B M b) - τ (offDiagMk A B M m)
  have he₁ : D * diagLeft A B M 1 + diagLeft A B M 1 * D = 0 := by
    refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
    have h0 : diagRight A B M b * diagLeft A B M 1 +
        diagLeft A B M 1 * diagRight A B M b = 0 := by ext <;> simp
    have h1 : (diagRight A B M b + offDiagMk A B M m) * diagLeft A B M 1 +
        diagLeft A B M 1 * (diagRight A B M b + offDiagMk A B M m) =
        offDiagMk A B M m * diagLeft A B M 1 + diagLeft A B M 1 * offDiagMk A B M m := by
      ext <;> simp
    rw [h1, h0, hτ.map_zero, zero_add]
  obtain ⟨hfst, hoff⟩ := fst_and_offDiag_eq_zero_of_anticommutator_diagLeft_one he₁
  have hsnd : D.snd = 0 := by
    refine IsTriangularBimodule.eq_zero_of_forall_right_smul (A := A) (M := M) fun m' ↦ ?_
    have hm' : D * offDiagMk A B M m' + offDiagMk A B M m' * D = 0 := by
      refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
      have h0 : offDiagMk A B M m * offDiagMk A B M m' +
          offDiagMk A B M m' * offDiagMk A B M m = 0 := by ext <;> simp
      have h1 : (diagRight A B M b + offDiagMk A B M m) * offDiagMk A B M m' +
          offDiagMk A B M m' * (diagRight A B M b + offDiagMk A B M m) =
          diagRight A B M b * offDiagMk A B M m' + offDiagMk A B M m' * diagRight A B M b := by
        ext <;> simp
      rw [h1, h0, hτ.map_zero, add_zero]
    simpa [hfst] using congrArg offDiag hm'
  exact FormalTriangular.ext hfst hoff hsnd

private lemma tau_add_offDiagMk [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ)
    (m n : M) :
    τ (offDiagMk A B M m + offDiagMk A B M n) =
      τ (offDiagMk A B M m) + τ (offDiagMk A B M n) := by
  have h := genJordan_mul_offDiagMk_add hτ.isGenJordanMulMap 1 1 m n
    (tau_add_diagLeft_offDiagMk hτ 1 n) (tau_add_diagRight_offDiagMk hτ 1 m)
    (tau_add_diagLeft_offDiagMk hτ 1 n) (tau_add_diagRight_offDiagMk hτ 1 m)
  have hm : diagLeft A B M 1 * offDiagMk A B M m = offDiagMk A B M m := by ext <;> simp
  have hn : offDiagMk A B M n * diagRight A B M 1 = offDiagMk A B M n := by ext <;> simp
  rwa [hm, hn] at h

private lemma tau_add_diagLeft [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ)
    (a₁ a₂ : A) :
    τ (diagLeft A B M a₁ + diagLeft A B M a₂) =
      τ (diagLeft A B M a₁) + τ (diagLeft A B M a₂) := by
  rw [← sub_eq_zero, ← sub_sub]
  set D := τ (diagLeft A B M a₁ + diagLeft A B M a₂) -
    τ (diagLeft A B M a₁) - τ (diagLeft A B M a₂)
  have he₂ : D * diagRight A B M 1 + diagRight A B M 1 * D = 0 := by
    refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
    have h01 : diagLeft A B M a₁ * diagRight A B M 1 +
        diagRight A B M 1 * diagLeft A B M a₁ = 0 := by ext <;> simp
    have h02 : diagLeft A B M a₂ * diagRight A B M 1 +
        diagRight A B M 1 * diagLeft A B M a₂ = 0 := by ext <;> simp
    have h12 : (diagLeft A B M a₁ + diagLeft A B M a₂) * diagRight A B M 1 +
        diagRight A B M 1 * (diagLeft A B M a₁ + diagLeft A B M a₂) = 0 := by ext <;> simp
    rw [h12, h01, h02, hτ.map_zero, add_zero]
  obtain ⟨hoff, hsnd⟩ := offDiag_and_snd_eq_zero_of_anticommutator_diagRight_one he₂
  have hfst : D.fst = 0 := by
    refine IsTriangularBimodule.eq_zero_of_forall_left_smul (B := B) (M := M) fun m ↦ ?_
    have hm : D * offDiagMk A B M m + offDiagMk A B M m * D = 0 := by
      refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
      have h01 : diagLeft A B M a₁ * offDiagMk A B M m +
          offDiagMk A B M m * diagLeft A B M a₁ = offDiagMk A B M (a₁ • m) := by ext <;> simp
      have h02 : diagLeft A B M a₂ * offDiagMk A B M m +
          offDiagMk A B M m * diagLeft A B M a₂ = offDiagMk A B M (a₂ • m) := by ext <;> simp
      have h12 : (diagLeft A B M a₁ + diagLeft A B M a₂) * offDiagMk A B M m +
          offDiagMk A B M m * (diagLeft A B M a₁ + diagLeft A B M a₂) =
          offDiagMk A B M (a₁ • m) + offDiagMk A B M (a₂ • m) := by ext <;> simp [add_smul]
      rw [h12, h01, h02, tau_add_offDiagMk hτ (a₁ • m) (a₂ • m)]
    simpa [hsnd] using congrArg offDiag hm
  exact FormalTriangular.ext hfst hoff hsnd

private lemma tau_add_diagRight [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ)
    (b₁ b₂ : B) :
    τ (diagRight A B M b₁ + diagRight A B M b₂) =
      τ (diagRight A B M b₁) + τ (diagRight A B M b₂) := by
  rw [← sub_eq_zero, ← sub_sub]
  set D := τ (diagRight A B M b₁ + diagRight A B M b₂) -
    τ (diagRight A B M b₁) - τ (diagRight A B M b₂)
  have he₁ : D * diagLeft A B M 1 + diagLeft A B M 1 * D = 0 := by
    refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
    have h01 : diagRight A B M b₁ * diagLeft A B M 1 +
        diagLeft A B M 1 * diagRight A B M b₁ = 0 := by ext <;> simp
    have h02 : diagRight A B M b₂ * diagLeft A B M 1 +
        diagLeft A B M 1 * diagRight A B M b₂ = 0 := by ext <;> simp
    have h12 : (diagRight A B M b₁ + diagRight A B M b₂) * diagLeft A B M 1 +
        diagLeft A B M 1 * (diagRight A B M b₁ + diagRight A B M b₂) = 0 := by ext <;> simp
    rw [h12, h01, h02, hτ.map_zero, add_zero]
  obtain ⟨hfst, hoff⟩ := fst_and_offDiag_eq_zero_of_anticommutator_diagLeft_one he₁
  have hsnd : D.snd = 0 := by
    refine IsTriangularBimodule.eq_zero_of_forall_right_smul (A := A) (M := M) fun m ↦ ?_
    have hm : D * offDiagMk A B M m + offDiagMk A B M m * D = 0 := by
      refine anticommutator_sub_eq_zero_of_jordanMul hτ _ _ _ ?_
      have h01 : diagRight A B M b₁ * offDiagMk A B M m +
          offDiagMk A B M m * diagRight A B M b₁ = offDiagMk A B M (op b₁ • m) := by ext <;> simp
      have h02 : diagRight A B M b₂ * offDiagMk A B M m +
          offDiagMk A B M m * diagRight A B M b₂ = offDiagMk A B M (op b₂ • m) := by ext <;> simp
      have h12 : (diagRight A B M b₁ + diagRight A B M b₂) * offDiagMk A B M m +
          offDiagMk A B M m * (diagRight A B M b₁ + diagRight A B M b₂) =
          offDiagMk A B M (op b₁ • m) + offDiagMk A B M (op b₂ • m) := by ext <;> simp [add_smul]
      rw [h12, h01, h02, tau_add_offDiagMk hτ (op b₁ • m) (op b₂ • m)]
    simpa [hfst] using congrArg offDiag hm
  exact FormalTriangular.ext hfst hoff hsnd

private lemma tau_add_three [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ)
    (a : A) (m : M) (b : B) :
    τ (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
      τ (diagLeft A B M a) + τ (offDiagMk A B M m) + τ (diagRight A B M b) := by
  rw [← sub_eq_zero, ← sub_sub, ← sub_sub]
  set D := τ (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) -
    τ (diagLeft A B M a) - τ (offDiagMk A B M m) - τ (diagRight A B M b)
  have he₂ : D * diagRight A B M 1 + diagRight A B M 1 * D = 0 := by
    refine anticommutator_sub_three_eq_zero_of_jordanMul hτ _ _ _ _ ?_
    have h1 : diagLeft A B M a * diagRight A B M 1 +
        diagRight A B M 1 * diagLeft A B M a = 0 := by ext <;> simp
    have h2 : offDiagMk A B M m * diagRight A B M 1 +
        diagRight A B M 1 * offDiagMk A B M m = offDiagMk A B M m := by ext <;> simp
    have h3 : diagRight A B M b * diagRight A B M 1 +
        diagRight A B M 1 * diagRight A B M b = diagRight A B M (b + b) := by ext <;> simp
    have h123 : (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) * diagRight A B M 1 +
        diagRight A B M 1 * (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
        diagRight A B M (b + b) + offDiagMk A B M m := by ext <;> simp
    rw [h123, h1, h2, h3, hτ.map_zero, zero_add, add_comm (τ (offDiagMk A B M m)),
      tau_add_diagRight_offDiagMk hτ (b + b) m]
  have he₁ : D * diagLeft A B M 1 + diagLeft A B M 1 * D = 0 := by
    refine anticommutator_sub_three_eq_zero_of_jordanMul hτ _ _ _ _ ?_
    have h1 : diagLeft A B M a * diagLeft A B M 1 +
        diagLeft A B M 1 * diagLeft A B M a = diagLeft A B M (a + a) := by ext <;> simp
    have h2 : offDiagMk A B M m * diagLeft A B M 1 +
        diagLeft A B M 1 * offDiagMk A B M m = offDiagMk A B M m := by ext <;> simp
    have h3 : diagRight A B M b * diagLeft A B M 1 +
        diagLeft A B M 1 * diagRight A B M b = 0 := by ext <;> simp
    have h123 : (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) * diagLeft A B M 1 +
        diagLeft A B M 1 * (diagLeft A B M a + offDiagMk A B M m + diagRight A B M b) =
        diagLeft A B M (a + a) + offDiagMk A B M m := by ext <;> simp
    rw [h123, h1, h2, h3, hτ.map_zero, add_zero, tau_add_diagLeft_offDiagMk hτ (a + a) m]
  obtain ⟨hoff, hsnd⟩ := offDiag_and_snd_eq_zero_of_anticommutator_diagRight_one he₂
  obtain ⟨hfst, _⟩ := fst_and_offDiag_eq_zero_of_anticommutator_diagLeft_one he₁
  exact FormalTriangular.ext hfst hoff hsnd

/-- **Theorem 3.1 of Ferreira (2015)** (`main.tex` lines 181 and 452, `\cite{ferreira2015jordan}`):
on a `2`-torsion-free triangular ring with unital corners, every map `τ` satisfying
`IsJordanMulMap τ` is additive and a Jordan derivation. -/
theorem ferreira_2015_thm3_1 [IsTwoTorsionFree (FormalTriangular A B M)]
    {τ : FormalTriangular A B M → FormalTriangular A B M} (hτ : IsJordanMulMap τ) :
    IsAdditiveMap τ ∧ IsJordanDerivationMap τ := by
  have hadd : ∀ t u, τ (t + u) = τ t + τ u := by
    intro t u
    have htu : t + u =
        diagLeft A B M (t.fst + u.fst) + offDiagMk A B M (t.offDiag + u.offDiag) +
          diagRight A B M (t.snd + u.snd) := by ext <;> simp
    rw [htu, tau_add_three hτ, diagLeft_add, offDiagMk_add, diagRight_add,
      tau_add_diagLeft hτ, tau_add_offDiagMk hτ, tau_add_diagRight hτ]
    have ht := eq_diagLeft_add_offDiagMk_add_diagRight t
    have hu := eq_diagLeft_add_offDiagMk_add_diagRight u
    conv_rhs => rw [ht, hu, tau_add_three hτ, tau_add_three hτ]
    abel
  have hadd' : IsAdditiveMap τ := isAdditiveMap_iff.mpr hadd
  refine ⟨hadd', isJordanDerivationMap_iff.mpr ⟨hadd', fun t ↦ ?_⟩⟩
  apply eq_of_two_nsmul_eq
  have htt := hτ t t
  rw [hadd (t * t) (t * t), ← two_nsmul] at htt
  rw [htt, two_nsmul]
  abel

/-- **Theorem 2.1, first part (`\label{der1}`, `main.tex` lines 155–182 & 434–450)**: if `τ` is
additive and `δ` satisfies `IsGenJordanMulMap δ τ`, then `δ` is additive. -/
theorem der1_of_tau_additive {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ_add : IsAdditiveMap τ) :
    IsAdditiveMap δ := by
  rw [isAdditiveMap_iff]
  intro t u
  have htu : t + u =
      diagLeft A B M (t.fst + u.fst) + offDiagMk A B M (t.offDiag + u.offDiag) +
        diagRight A B M (t.snd + u.snd) := by ext <;> simp
  rw [htu, lem5 hδ hτ_add, diagLeft_add, offDiagMk_add, diagRight_add,
    lem4_left hδ hτ_add, lem3 hδ hτ_add, lem4_right hδ hτ_add]
  have ht := eq_diagLeft_add_offDiagMk_add_diagRight t
  have hu := eq_diagLeft_add_offDiagMk_add_diagRight u
  conv_rhs => rw [ht, hu, lem5 hδ hτ_add, lem5 hδ hτ_add]
  abel

/-- **Theorem 2.1 (`\label{der1}`, `main.tex` lines 155–179 & 434–462)**: on a `2`-torsion-free
triangular ring with unital corners, if `τ` satisfies `IsJordanMulMap τ` and `δ` satisfies
`IsGenJordanMulMap δ τ`, then `δ` is additive and a generalized Jordan derivation associated with
`τ`. -/
theorem der1 [IsTwoTorsionFree (FormalTriangular A B M)]
    {δ τ : FormalTriangular A B M → FormalTriangular A B M}
    (hδ : IsGenJordanMulMap δ τ) (hτ : IsJordanMulMap τ) :
    IsAdditiveMap δ ∧ IsGeneralizedJordanDerivationWith δ τ ∧
      IsGeneralizedJordanDerivation δ := by
  obtain ⟨hτ_add, hτ_jderiv⟩ := ferreira_2015_thm3_1 hτ
  have hδ_add : IsAdditiveMap δ := der1_of_tau_additive hδ hτ_add
  have hδ_gen : IsGeneralizedJordanDerivationWith δ τ := by
    rw [isGeneralizedJordanDerivationWith_iff]
    refine ⟨hδ_add, hτ_jderiv, fun t ↦ ?_⟩
    apply eq_of_two_nsmul_eq
    have htt := hδ t t
    rw [isAdditiveMap_iff.mp hδ_add (t * t) (t * t), ← two_nsmul] at htt
    rw [htt, two_nsmul]
    abel
  exact ⟨hδ_add, hδ_gen, isGeneralizedJordanDerivation_iff.mpr ⟨τ, hδ_gen⟩⟩

end FerreiraAndTheorem21

/-! ### 4. Characteristic-2 counterexample to Theorem 2.1 without `2`-torsion-freeness -/

/-- Over `ZMod 2`, the non-additive map `⟨a, m, b⟩ ↦ ⟨a * b, 0, a * b⟩` on
`FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)`. -/
def charTwoCounterexampleMap
    (x : FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) :
    FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2) :=
  ⟨x.fst * x.snd, 0, x.fst * x.snd⟩

/-- Definitional unfolding of `charTwoCounterexampleMap`. -/
theorem charTwoCounterexampleMap_def
    (x : FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) :
    charTwoCounterexampleMap x = ⟨x.fst * x.snd, 0, x.fst * x.snd⟩ := by rfl

@[simp, grind =]
theorem charTwoCounterexampleMap_fst
    (x : FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) :
    (charTwoCounterexampleMap x).fst = x.fst * x.snd := by rfl

@[simp, grind =]
theorem charTwoCounterexampleMap_offDiag
    (x : FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) :
    (charTwoCounterexampleMap x).offDiag = 0 := by rfl

@[simp, grind =]
theorem charTwoCounterexampleMap_snd
    (x : FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) :
    (charTwoCounterexampleMap x).snd = x.fst * x.snd := by rfl

/-- Counterexample showing that without `2`-torsion-freeness (or explicit additivity of `τ`), the
functional equations of Theorem 2.1 do not force additivity of `τ` or `δ`: on
`FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)` (which satisfies Definition 1.1 and Conditions
(i)–(iii) of Theorem 2.1), `δ = τ = charTwoCounterexampleMap` satisfies both `IsJordanMulMap` and
`IsGenJordanMulMap`, yet is not additive. -/
theorem der1_char_two_counterexample :
    IsTriangularBimodule (ZMod 2) (ZMod 2) (ZMod 2) ∧
      IsRightFaithfulRing (ZMod 2) ∧
      IsJordanMulMap charTwoCounterexampleMap ∧
      IsGenJordanMulMap charTwoCounterexampleMap charTwoCounterexampleMap ∧
      ¬ IsAdditiveMap charTwoCounterexampleMap := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
  have hJ : IsJordanMulMap charTwoCounterexampleMap := by
    intro x y
    ext
    · simp only [charTwoCounterexampleMap_fst, add_fst, mul_fst, add_snd, mul_snd]
      have hring :
          (x.fst * y.fst + y.fst * x.fst) * (x.snd * y.snd + y.snd * x.snd) -
            (x.fst * x.snd * y.fst + x.fst * (y.fst * y.snd) +
              y.fst * y.snd * x.fst + y.fst * (x.fst * x.snd)) =
          ((x.fst * y.fst + x.fst * y.fst) * (x.snd * y.snd + x.snd * y.snd)) -
            ((x.fst * y.fst * x.snd + x.fst * y.fst * x.snd) +
              (x.fst * y.fst * y.snd + x.fst * y.fst * y.snd)) := by ring
      rw [← sub_eq_zero, hring, h2, h2, h2, h2, mul_zero, add_zero, sub_self]
    · simp only [charTwoCounterexampleMap_offDiag, add_offDiag, mul_offDiag,
        charTwoCounterexampleMap_fst, charTwoCounterexampleMap_snd, smul_eq_mul,
        op_smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
      have hring :
          x.fst * x.snd * y.offDiag + x.offDiag * (y.fst * y.snd) +
            y.fst * y.snd * x.offDiag + y.offDiag * (x.fst * x.snd) =
          (x.fst * x.snd * y.offDiag + x.fst * x.snd * y.offDiag) +
            (y.fst * y.snd * x.offDiag + y.fst * y.snd * x.offDiag) := by ring
      rw [hring, h2, h2, add_zero]
    · simp only [charTwoCounterexampleMap_snd, add_fst, mul_fst, add_snd, mul_snd]
      have hring :
          (x.fst * y.fst + y.fst * x.fst) * (x.snd * y.snd + y.snd * x.snd) -
            (x.fst * x.snd * y.snd + x.snd * (y.fst * y.snd) +
              y.fst * y.snd * x.snd + y.snd * (x.fst * x.snd)) =
          ((x.fst * y.fst + x.fst * y.fst) * (x.snd * y.snd + x.snd * y.snd)) -
            ((x.fst * x.snd * y.snd + x.fst * x.snd * y.snd) +
              (y.fst * x.snd * y.snd + y.fst * x.snd * y.snd)) := by ring
      rw [← sub_eq_zero, hring, h2, h2, h2, h2, mul_zero, add_zero, sub_self]
  refine ⟨inferInstance, inferInstance, hJ, hJ, fun hadd ↦ ?_⟩
  have h1 := congrArg fst (isAdditiveMap_iff.mp hadd ⟨1, 0, 0⟩ ⟨0, 0, 1⟩)
  revert h1
  decide

/-- Non-vacuity witness for Theorem 2.1 (`der1`) on the `2`-torsion-free unital
triangular ring `FormalTriangular ℤ ℤ ℤ`: the nonzero off-diagonal projection
`x ↦ offDiagMk ℤ ℤ ℤ x.offDiag` satisfies all standing hypotheses and functional equations of
Theorem 2.1, hence is an additive generalized Jordan derivation. -/
theorem der1_nonvacuous_int :
    IsTriangularBimodule ℤ ℤ ℤ ∧
      IsRightFaithfulRing ℤ ∧
      IsTwoTorsionFree (FormalTriangular ℤ ℤ ℤ) ∧
      IsJordanMulMap (fun x : FormalTriangular ℤ ℤ ℤ ↦ offDiagMk ℤ ℤ ℤ x.offDiag) ∧
      IsGenJordanMulMap (fun x : FormalTriangular ℤ ℤ ℤ ↦ offDiagMk ℤ ℤ ℤ x.offDiag)
        (fun x : FormalTriangular ℤ ℤ ℤ ↦ offDiagMk ℤ ℤ ℤ x.offDiag) ∧
      (fun x : FormalTriangular ℤ ℤ ℤ ↦ offDiagMk ℤ ℤ ℤ x.offDiag)
        (offDiagMk ℤ ℤ ℤ 1) ≠ 0 ∧
      IsGeneralizedJordanDerivation
        (fun x : FormalTriangular ℤ ℤ ℤ ↦ offDiagMk ℤ ℤ ℤ x.offDiag) := by
  have hJ : IsJordanMulMap (fun x : FormalTriangular ℤ ℤ ℤ ↦ offDiagMk ℤ ℤ ℤ x.offDiag) := by
    intro x y
    ext
    · simp
    · simp only [offDiagMk_offDiag, add_offDiag, mul_offDiag, offDiagMk_fst, offDiagMk_snd,
        smul_eq_mul, op_smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
      ring
    · simp
  refine ⟨inferInstance, inferInstance, inferInstance, hJ, hJ, ?_,
    (der1 hJ.isGenJordanMulMap hJ).2.2⟩
  intro h
  exact one_ne_zero (congrArg offDiag h)

/-! ### 5. Example 2.7 and Conjecture 2.8 on non-unital triangular rings -/

/-- The map $\tau : \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z}) \to
\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ from Example 2.7 (`\label{ex1}`, `main.tex`
lines 473–479):
$\tau\begin{pmatrix} a & m \\ 0 & b \end{pmatrix} =
\begin{pmatrix} 0 & \alpha a + \beta m - \alpha b \\ 0 & 0 \end{pmatrix}$. -/
def ex1Tau (α β : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    FormalTriangular EvenInt ThreeInt ℤ :=
  ⟨0, α * x.fst.val + β * x.offDiag - α * x.snd.val, 0⟩

/-- Definitional unfolding of `ex1Tau`. -/
theorem ex1Tau_def (α β : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    ex1Tau α β x = ⟨0, α * x.fst.val + β * x.offDiag - α * x.snd.val, 0⟩ := by rfl

@[simp, grind =]
theorem ex1Tau_fst (α β : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    (ex1Tau α β x).fst = 0 := by rfl

@[simp, grind =]
theorem ex1Tau_offDiag (α β : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    (ex1Tau α β x).offDiag = α * x.fst.val + β * x.offDiag - α * x.snd.val := by rfl

@[simp, grind =]
theorem ex1Tau_snd (α β : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    (ex1Tau α β x).snd = 0 := by rfl

/-- The map $\delta : \mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z}) \to
\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ from Example 2.7 (`\label{ex1}`, `main.tex`
lines 481–487):
$\delta\begin{pmatrix} a & m \\ 0 & b \end{pmatrix} =
\begin{pmatrix} a\gamma & \alpha a + (\beta + \gamma)m + \mu b \\ 0 & wb \end{pmatrix}$. -/
def ex1Delta (α β γ μ w : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    FormalTriangular EvenInt ThreeInt ℤ :=
  ⟨⟨x.fst.val * γ, dvd_mul_of_dvd_left x.fst.dvd γ⟩,
    α * x.fst.val + (β + γ) * x.offDiag + μ * x.snd.val,
    ⟨w * x.snd.val, dvd_mul_of_dvd_right x.snd.dvd w⟩⟩

/-- Definitional unfolding of `ex1Delta`. -/
theorem ex1Delta_def (α β γ μ w : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    ex1Delta α β γ μ w x =
      ⟨⟨x.fst.val * γ, dvd_mul_of_dvd_left x.fst.dvd γ⟩,
        α * x.fst.val + (β + γ) * x.offDiag + μ * x.snd.val,
        ⟨w * x.snd.val, dvd_mul_of_dvd_right x.snd.dvd w⟩⟩ := by rfl

@[simp, grind =]
theorem ex1Delta_fst_val (α β γ μ w : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    (ex1Delta α β γ μ w x).fst.val = x.fst.val * γ := by rfl

@[simp, grind =]
theorem ex1Delta_offDiag (α β γ μ w : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    (ex1Delta α β γ μ w x).offDiag =
      α * x.fst.val + (β + γ) * x.offDiag + μ * x.snd.val := by rfl

@[simp, grind =]
theorem ex1Delta_snd_val (α β γ μ w : ℤ) (x : FormalTriangular EvenInt ThreeInt ℤ) :
    (ex1Delta α β γ μ w x).snd.val = w * x.snd.val := by rfl

/-- In Example 2.7 (`\label{ex1}`, `main.tex` lines 480–481), `ex1Tau α β` satisfies
`IsJordanMulMap`, is additive, and is a Jordan derivation on
$\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$. -/
theorem ex1Tau_properties (α β : ℤ) :
    IsJordanMulMap (ex1Tau α β) ∧ IsAdditiveMap (ex1Tau α β) ∧
      IsJordanDerivationMap (ex1Tau α β) := by
  have hJ : IsJordanMulMap (ex1Tau α β) := by
    intro x y
    ext
    · simp
    · simp only [ex1Tau_offDiag, add_fst, mul_fst, MultiplesInt.add_val, MultiplesInt.mul_val,
        add_offDiag, mul_offDiag, MultiplesInt.smul_int_apply, MultiplesInt.smul_op_int_apply,
        unop_op, add_snd, mul_snd, ex1Tau_fst, ex1Tau_snd, MultiplesInt.zero_val]
      ring
    · simp
  have hadd : IsAdditiveMap (ex1Tau α β) := by
    rw [isAdditiveMap_iff]
    intro x y
    ext
    · simp
    · simp only [ex1Tau_offDiag, add_fst, MultiplesInt.add_val, add_offDiag, add_snd]
      ring
    · simp
  refine ⟨hJ, hadd, isJordanDerivationMap_iff.mpr ⟨hadd, fun x ↦ ?_⟩⟩
  ext
  · simp
  · simp only [ex1Tau_offDiag, mul_fst, MultiplesInt.mul_val, mul_offDiag,
      MultiplesInt.smul_int_apply, MultiplesInt.smul_op_int_apply, unop_op, mul_snd, add_offDiag,
      ex1Tau_fst, ex1Tau_snd, MultiplesInt.zero_val]
    ring
  · simp

/-- The map `ex1Delta α β γ μ w` in Example 2.7 (`\label{ex1}`, `main.tex` lines 481–489) is
additive for all integer parameters $\alpha, \beta, \gamma, \mu, w \in \mathbb{Z}$. -/
theorem ex1Delta_isAdditiveMap (α β γ μ w : ℤ) :
    IsAdditiveMap (ex1Delta α β γ μ w) := by
  rw [isAdditiveMap_iff]
  intro x y
  ext
  · simp only [ex1Delta_fst_val, add_fst, MultiplesInt.add_val]; ring
  · simp only [ex1Delta_offDiag, add_fst, MultiplesInt.add_val, add_offDiag, add_snd]; ring
  · simp only [ex1Delta_snd_val, add_snd, MultiplesInt.add_val]; ring

/-- In Example 2.7 (`\label{ex1}`, `main.tex` lines 481–489), `ex1Delta α β γ μ w` satisfies
`IsGenJordanMulMap (ex1Delta α β γ μ w) (ex1Tau α β)` on
$\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ for all
$\alpha, \beta, \gamma, \mu, w \in \mathbb{Z}$. -/
theorem ex1Delta_isGenJordanMulMap (α β γ μ w : ℤ) :
    IsGenJordanMulMap (ex1Delta α β γ μ w) (ex1Tau α β) := by
  intro x y
  ext
  · simp only [ex1Delta_fst_val, add_fst, mul_fst, MultiplesInt.add_val, MultiplesInt.mul_val,
      ex1Tau_fst, MultiplesInt.zero_val]
    ring
  · simp only [ex1Delta_offDiag, add_fst, mul_fst, MultiplesInt.add_val, MultiplesInt.mul_val,
      add_offDiag, mul_offDiag, MultiplesInt.smul_int_apply, MultiplesInt.smul_op_int_apply,
      unop_op, add_snd, mul_snd, ex1Delta_fst_val, ex1Tau_offDiag, ex1Tau_snd,
      MultiplesInt.zero_val]
    ring
  · simp only [ex1Delta_snd_val, add_snd, mul_snd, MultiplesInt.add_val, MultiplesInt.mul_val,
      ex1Tau_snd, MultiplesInt.zero_val]
    ring

/-- In Example 2.7 (`\label{ex1}`, `main.tex` lines 481–489), `ex1Delta α β γ μ w` satisfies all
hypotheses of Theorem 2.1 except Condition (iii) and is an additive generalized Jordan derivation
associated with `ex1Tau α β` for all $\alpha, \beta, \gamma, \mu, w \in \mathbb{Z}$. -/
theorem ex1Delta_isGeneralizedJordanDerivationWith (α β γ μ w : ℤ) :
    IsGenJordanMulMap (ex1Delta α β γ μ w) (ex1Tau α β) ∧
      IsGeneralizedJordanDerivationWith (ex1Delta α β γ μ w) (ex1Tau α β) ∧
      IsGeneralizedJordanDerivation (ex1Delta α β γ μ w) := by
  have hgen := ex1Delta_isGenJordanMulMap α β γ μ w
  have hadd := ex1Delta_isAdditiveMap α β γ μ w
  have hτ := (ex1Tau_properties α β).2.2
  have hwith : IsGeneralizedJordanDerivationWith (ex1Delta α β γ μ w) (ex1Tau α β) := by
    rw [isGeneralizedJordanDerivationWith_iff]
    refine ⟨hadd, hτ, fun x ↦ ?_⟩
    apply eq_of_two_nsmul_eq
    have hxx := hgen x x
    rw [isAdditiveMap_iff.mp hadd (x * x) (x * x), ← two_nsmul] at hxx
    rw [hxx, two_nsmul]
    abel
  exact ⟨hgen, hwith, isGeneralizedJordanDerivation_iff.mpr ⟨ex1Tau α β, hwith⟩⟩

/-- **Conjecture 2.8 (`main.tex` lines 493–514)** for a given non-unital triangular ring
$\mathcal{T} = \mathrm{FormalTriangular}\ A\ B\ M$: if Condition (i) (`IsRightFaithfulRing A`) and
Condition (ii) (`IsRightFaithfulRing B`) hold (without assuming $A$ and $B$ have identity), then
every map $\delta : \mathcal{T} \to \mathcal{T}$ satisfying `IsGenJordanMulMap δ τ` for some
$\tau : \mathcal{T} \to \mathcal{T}$ satisfying `IsJordanMulMap τ` is additive, and is a
generalized Jordan derivation whenever $\mathcal{T}$ is `2`-torsion-free. -/
def NonUnitalGenJordanAdditivityConjectureFor (A B M : Type*) [NonUnitalRing A] [NonUnitalRing B]
    [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] : Prop :=
  IsTriangularBimodule A B M → IsRightFaithfulRing A → IsRightFaithfulRing B →
    ∀ δ τ : FormalTriangular A B M → FormalTriangular A B M,
      IsGenJordanMulMap δ τ → IsJordanMulMap τ →
        IsAdditiveMap δ ∧
          (IsTwoTorsionFree (FormalTriangular A B M) →
            IsGeneralizedJordanDerivationWith δ τ ∧ IsGeneralizedJordanDerivation δ)

/-- Definitional unfolding of `NonUnitalGenJordanAdditivityConjectureFor`. -/
theorem nonUnitalGenJordanAdditivityConjectureFor_def (A B M : Type*) [NonUnitalRing A]
    [NonUnitalRing B] [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M]
    [IsNonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    NonUnitalGenJordanAdditivityConjectureFor A B M =
      (IsTriangularBimodule A B M → IsRightFaithfulRing A → IsRightFaithfulRing B →
        ∀ δ τ : FormalTriangular A B M → FormalTriangular A B M,
          IsGenJordanMulMap δ τ → IsJordanMulMap τ →
            IsAdditiveMap δ ∧
              (IsTwoTorsionFree (FormalTriangular A B M) →
                IsGeneralizedJordanDerivationWith δ τ ∧ IsGeneralizedJordanDerivation δ)) := by
  rfl

@[simp, grind =]
theorem nonUnitalGenJordanAdditivityConjectureFor_iff (A B M : Type*) [NonUnitalRing A]
    [NonUnitalRing B] [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M]
    [IsNonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    NonUnitalGenJordanAdditivityConjectureFor A B M ↔
      (IsTriangularBimodule A B M → IsRightFaithfulRing A → IsRightFaithfulRing B →
        ∀ δ τ : FormalTriangular A B M → FormalTriangular A B M,
          IsGenJordanMulMap δ τ → IsJordanMulMap τ →
            IsAdditiveMap δ ∧
              (IsTwoTorsionFree (FormalTriangular A B M) →
                IsGeneralizedJordanDerivationWith δ τ ∧ IsGeneralizedJordanDerivation δ)) := by
  rfl

universe u

/-- Universal statement of **Conjecture 2.8 (`main.tex` lines 493–514)** in universe `u`. -/
def NonUnitalGenJordanAdditivityConjecture : Prop :=
  ∀ (A B M : Type u) [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
    [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M],
    NonUnitalGenJordanAdditivityConjectureFor A B M

/-- Definitional unfolding of `NonUnitalGenJordanAdditivityConjecture`. -/
theorem nonUnitalGenJordanAdditivityConjecture_def :
    NonUnitalGenJordanAdditivityConjecture.{u} =
      ∀ (A B M : Type u) [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
        [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
        [SMulCommClass A Bᵐᵒᵖ M],
        NonUnitalGenJordanAdditivityConjectureFor A B M := by rfl

@[simp, grind =]
theorem nonUnitalGenJordanAdditivityConjecture_iff :
    NonUnitalGenJordanAdditivityConjecture.{u} ↔
      ∀ (A B M : Type u) [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
        [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
        [SMulCommClass A Bᵐᵒᵖ M],
        NonUnitalGenJordanAdditivityConjectureFor A B M := by rfl

end Papers.arxiv_2301_08093
