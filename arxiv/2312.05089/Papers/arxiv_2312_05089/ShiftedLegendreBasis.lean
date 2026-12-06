module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.SupershiftSymmetry
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import PaperLib.Analysis.Approximation.LegendreProjection

import Mathlib.Topology.Algebra.Polynomial

/-!
# Shifted Legendre Basis and Bernstein–Taylor Polynomials

Formalizes the algebraic and $L^2([0, 1])$ orthonormal framework of Section 3
(`\label{sect3-eq1bis}`–`\label{sect3-eq8bis}`) of F. Colombo, I. Sabadini, D. C. Struppa, and
A. Yger, *Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Affine domain change and Bernstein–Taylor polynomials
   (`\label{sect3-eq1bis}`–`\label{sect3-eq2bis}`)**:
   the affine change of variable `upsilon`, the shifted supershift domain `posSupershiftDomain`,
   forward differences via Mathlib's `fwdDiff`, the Bernstein–Taylor polynomial
   `bernsteinTaylorPoly` (connected to Mathlib's `bernsteinPolynomial`), the numerical Taylor
   coefficients `numTaylorCoeff`, the monomial expansion identity, and the equivalence with
   `IsRegularSupershift` on $\mathbb{R}$ or $(-1, \infty)$.
2. **Shifted Legendre orthonormal basis (`\label{sect3-eq4bis}`–`\label{sect3-eq8bis}`)**:
   explicit shifted Legendre polynomials `shiftedLegendrePoly` via `Polynomial.shiftedLegendre`,
   the $L^2([0, 1])$ orthonormal basis `shiftedLegendreBasis` connected to
   `Polynomial.shiftedLegendreOrthonormal`, Legendre expansion coefficients `legendreCoeff`,
   Parseval's identity, and the monomial-to-Legendre inversion relation.

## Main declarations

* `upsilon`, `posSupershiftDomain`, `mem_posSupershiftDomain_upsilon_iff`,
  `fwdDiff_iter_eq_sum`, `bernsteinTaylorPoly`, `bernsteinTaylorPoly_eq_sum_bernsteinPolynomial`,
  `numTaylorCoeff`, `bernsteinTaylorPoly_eval_eq_sum_numTaylorCoeff`,
  `isRegularSupershift_iff_bernsteinTaylorPoly`: Section 3
  (`\label{sect3-eq1bis}`–`\label{sect3-eq2bis}`).
* `shiftedLegendrePoly`, `shiftedLegendreBasis`,
  `shiftedLegendreBasis_eq_neg_one_pow_mul_orthonormal`, `integral_shiftedLegendreBasis_mul`,
  `legendreCoeff`, `bernsteinTaylorPoly_eval_eq_sum_legendreCoeff`,
  `sum_norm_sq_legendreCoeff`, `numTaylorCoeff_mul_pow_eq_sum_legendreCoeff`: Section 3
  (`\label{sect3-eq4bis}`–`\label{sect3-eq8bis}`).

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 3, Eq. — `bernsteinTaylorPoly`,
  `bernsteinTaylorPoly_eq_sum_bernsteinPolynomial`, `bernsteinTaylorPoly_eval_comp_upsilon`,
  `isRegularSupershift_iff_bernsteinTaylorPoly`.
* Section 3, Eq. — `numTaylorCoeff`,
  `bernsteinTaylorPoly_eval_eq_sum_numTaylorCoeff`, `bernsteinTaylorPoly_eq_sum_monomial`.
* Section 3, Eqs.– — `shiftedLegendrePoly`,
  `shiftedLegendreBasis`, `integral_shiftedLegendreBasis_mul`, `legendreCoeff`,
  `bernsteinTaylorPoly_eval_eq_sum_legendreCoeff`, `sum_norm_sq_legendreCoeff`,
  `numTaylorCoeff_mul_pow_eq_sum_legendreCoeff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat Interval

namespace Papers.arxiv_2312_05089

/-! ### 1. Affine Domain Change and Bernstein–Taylor Polynomials -/

/-- Affine change of variable $\Upsilon(t) = 2t - 1$ mapping $[0, 1]$ onto $[-1, 1]$. -/
def upsilon (t : ℝ) : ℝ := 2 * t - 1

/-- Definitional unfolding of `upsilon`. -/
theorem upsilon_def : upsilon = fun t : ℝ ↦ 2 * t - 1 := by rfl

/-- Pointwise evaluation of `upsilon`. -/
@[simp, grind =] theorem upsilon_apply (t : ℝ) : upsilon t = 2 * t - 1 := by rfl

/-- Continuity of `upsilon`. -/
@[fun_prop] theorem continuous_upsilon : Continuous upsilon := by rw [upsilon_def]; fun_prop

/-- Preimage of $\mathbb{R}$ under `upsilon`. -/
@[simp] theorem upsilon_preimage_univ : upsilon ⁻¹' univ = univ := by rfl

/-- Preimage of $(-1, \infty)$ under `upsilon` is $(0, \infty)$. -/
@[simp] theorem upsilon_preimage_Ioi_neg_one : upsilon ⁻¹' Ioi (-1) = Ioi 0 := by
  ext t; simp only [mem_preimage, mem_Ioi, upsilon_apply]; constructor <;> intro h <;> linarith

/-- Shifted supershift domain $\mathbb{B}(B) = \{(b, b') \in \mathbb{R} \times B :
b' + [0, 1] \subseteq B,\, b + b' \in B\}$. -/
def posSupershiftDomain (B : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ B ∧ (∀ h ∈ Icc (0 : ℝ) 1, p.2 + h ∈ B) ∧ p.1 + p.2 ∈ B}

/-- Definitional membership characterization for `posSupershiftDomain`. -/
@[simp, grind =] theorem mem_posSupershiftDomain_iff {B : Set ℝ} {p : ℝ × ℝ} :
    p ∈ posSupershiftDomain B ↔
      p.2 ∈ B ∧ (∀ h ∈ Icc (0 : ℝ) 1, p.2 + h ∈ B) ∧ p.1 + p.2 ∈ B := by rfl

/-- Equivalence between `posSupershiftDomain (upsilon ⁻¹' A)` and `supershiftDomain A` under
$(b, b') \mapsto (\Upsilon(b), 2b')$. -/
theorem mem_posSupershiftDomain_upsilon_iff {A : Set ℝ} {p : ℝ × ℝ} :
    p ∈ posSupershiftDomain (upsilon ⁻¹' A) ↔
      (upsilon p.1, 2 * p.2) ∈ supershiftDomain A := by
  simp only [mem_posSupershiftDomain_iff, mem_supershiftDomain_iff, mem_preimage, upsilon_apply]
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨?_, fun u hu ↦ ?_,
      by rwa [show 2 * (p.1 + p.2) - 1 = 2 * p.1 - 1 + 2 * p.2 by ring] at h3⟩
    · have hhalf := h2 (1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [show 2 * (p.2 + 1 / 2) - 1 = 2 * p.2 by ring] at hhalf
    · have hmem := h2 ((u + 1) / 2) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [show 2 * (p.2 + (u + 1) / 2) - 1 = 2 * p.2 + u by ring] at hmem
  · rintro ⟨_, h2, h3⟩
    refine ⟨?_, fun h hh ↦ ?_,
      by rwa [show 2 * p.1 - 1 + 2 * p.2 = 2 * (p.1 + p.2) - 1 by ring] at h3⟩
    · have hm1 := h2 (-1) ⟨by norm_num, by norm_num⟩
      rwa [show 2 * p.2 + -1 = 2 * p.2 - 1 by ring] at hm1
    · have hmem := h2 (2 * h - 1) ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rwa [show 2 * p.2 + (2 * h - 1) = 2 * (p.2 + h) - 1 by ring] at hmem

/-- Binomial closed-form expansion for Mathlib's iterated forward difference
`(fwdDiff h)^[κ] f x` of a `ℂ`-valued function on `ℝ`. -/
theorem fwdDiff_iter_eq_sum (h : ℝ) (κ : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (fwdDiff h)^[κ] f x =
      ∑ j ∈ Finset.range (κ + 1),
        (-1 : ℂ) ^ (κ - j) * (Nat.choose κ j : ℂ) * f (x + (j : ℝ) * h) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

/-- The Bernstein–Taylor polynomial $\mathbb{T}_{n+1}^{\boldsymbol{\epsilon}}(\Psi)(X, b') \in
\mathbb{C}[X]$. -/
noncomputable def bernsteinTaylorPoly (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ) (b' : ℝ) :
    Polynomial ℂ :=
  ∑ ν ∈ Finset.range (n + 2),
    Polynomial.C ((Nat.choose (n + 1) ν : ℂ) *
      Ψ (b' + (ν : ℝ) * ((1 - ε n) / ((n + 1 : ℕ) : ℝ)))) *
    Polynomial.X ^ ν * (1 - Polynomial.X) ^ (n + 1 - ν)

/-- Definitional unfolding of `bernsteinTaylorPoly`. -/
theorem bernsteinTaylorPoly_def (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ) (b' : ℝ) :
    bernsteinTaylorPoly ε n Ψ b' =
      ∑ ν ∈ Finset.range (n + 2),
        Polynomial.C ((Nat.choose (n + 1) ν : ℂ) *
          Ψ (b' + (ν : ℝ) * ((1 - ε n) / ((n + 1 : ℕ) : ℝ)))) *
        Polynomial.X ^ ν * (1 - Polynomial.X) ^ (n + 1 - ν) := by
  rfl

/-- Representation of `bernsteinTaylorPoly` as a $\mathbb{C}$-linear combination of Mathlib's
Bernstein basis polynomials `bernsteinPolynomial ℂ (n + 1) ν`. -/
theorem bernsteinTaylorPoly_eq_sum_bernsteinPolynomial (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ)
    (b' : ℝ) :
    bernsteinTaylorPoly ε n Ψ b' =
      ∑ ν ∈ Finset.range (n + 2),
        Polynomial.C (Ψ (b' + (ν : ℝ) * ((1 - ε n) / ((n + 1 : ℕ) : ℝ)))) *
          ((bernsteinPolynomial ℤ (n + 1) ν).map (Int.castRingHom ℂ)) := by
  rw [bernsteinTaylorPoly_def]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [bernsteinPolynomial.map, bernsteinPolynomial]
  simp only [map_natCast, Polynomial.C_mul]
  ring

/-- Pointwise evaluation of `bernsteinTaylorPoly`. -/
@[simp, grind =] theorem bernsteinTaylorPoly_eval (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ)
    (b' : ℝ) (x : ℂ) :
    (bernsteinTaylorPoly ε n Ψ b').eval x =
      ∑ ν ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) ν : ℂ) * x ^ ν * (1 - x) ^ (n + 1 - ν) *
          Ψ (b' + (ν : ℝ) * ((1 - ε n) / ((n + 1 : ℕ) : ℝ))) := by
  rw [bernsteinTaylorPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  ring

/-- The numerical Taylor coefficient $a_{n+1, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b') =
\binom{n+1}{\kappa} (\Delta^+_{(1-\epsilon_n)/(n+1)})^\kappa[\Psi](b')$. -/
noncomputable def numTaylorCoeff (ε : ℕ → ℝ) (n κ : ℕ) (Ψ : ℝ → ℂ) (b' : ℝ) : ℂ :=
  (Nat.choose (n + 1) κ : ℂ) *
    (fwdDiff ((1 - ε n) / ((n + 1 : ℕ) : ℝ)))^[κ] Ψ b'

/-- Definitional unfolding of `numTaylorCoeff`. -/
theorem numTaylorCoeff_def (ε : ℕ → ℝ) (n κ : ℕ) (Ψ : ℝ → ℂ) (b' : ℝ) :
    numTaylorCoeff ε n κ Ψ b' =
      (Nat.choose (n + 1) κ : ℂ) *
        (fwdDiff ((1 - ε n) / ((n + 1 : ℕ) : ℝ)))^[κ] Ψ b' := by
  rfl

/-- The zero-order numerical Taylor coefficient equals $\Psi(b')$. -/
@[simp, grind =] theorem numTaylorCoeff_zero (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ) (b' : ℝ) :
    numTaylorCoeff ε n 0 Ψ b' = Ψ b' := by
  simp [numTaylorCoeff_def]

/-- Monomial expansion of `bernsteinTaylorPoly` in terms of `numTaylorCoeff`. -/
theorem bernsteinTaylorPoly_eval_eq_sum_numTaylorCoeff (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ)
    (b' : ℝ) (x : ℂ) :
    (bernsteinTaylorPoly ε n Ψ b').eval x =
      ∑ κ ∈ Finset.range (n + 2), numTaylorCoeff ε n κ Ψ b' * x ^ κ := by
  set h : ℝ := (1 - ε n) / ((n + 1 : ℕ) : ℝ)
  rw [bernsteinTaylorPoly_eval]
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (n + 2)).sigma (fun ν ↦ Finset.range (n + 2 - ν))
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 2)).sigma (fun κ ↦ Finset.range (κ + 1))
  have hexp :
      (∑ ν ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) ν : ℂ) * x ^ ν * (1 - x) ^ (n + 1 - ν) * Ψ (b' + (ν : ℝ) * h)) =
      ∑ p ∈ S,
        (Nat.choose (n + 1) p.1 : ℂ) * (Nat.choose (n + 1 - p.1) p.2 : ℂ) * (-1 : ℂ) ^ p.2 *
          Ψ (b' + (p.1 : ℝ) * h) * x ^ (p.1 + p.2) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_le : ν ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hν)
    have hbin : (1 - x) ^ (n + 1 - ν) =
        ∑ m ∈ Finset.range (n + 2 - ν),
          (Nat.choose (n + 1 - ν) m : ℂ) * (-1 : ℂ) ^ m * x ^ m := by
      rw [sub_eq_add_neg, add_comm, add_pow, show n + 1 - ν + 1 = n + 2 - ν by omega]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hbin, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_add]; ring
  have hbij :
      ∑ p ∈ S,
        (Nat.choose (n + 1) p.1 : ℂ) * (Nat.choose (n + 1 - p.1) p.2 : ℂ) * (-1 : ℂ) ^ p.2 *
          Ψ (b' + (p.1 : ℝ) * h) * x ^ (p.1 + p.2) =
      ∑ q ∈ T,
        (Nat.choose (n + 1) q.1 : ℂ) * ((-1 : ℂ) ^ (q.1 - q.2) * (Nat.choose q.1 q.2 : ℂ) *
          Ψ (b' + (q.2 : ℝ) * h)) * x ^ q.1 := by
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ ⟨p.1 + p.2, p.1⟩)
      (fun p hp ↦ by simp only [S, T, Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
      (fun p₁ _ p₂ _ h_eq ↦ by
        obtain ⟨hsum, hfst⟩ := Sigma.mk.inj_iff.mp h_eq
        have hfst' : p₁.1 = p₂.1 := eq_of_heq hfst
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp at hsum hfst'; congr; omega)
      (fun q hq ↦ by
        rcases q with ⟨a, b⟩; simp only [S, T, Finset.mem_sigma, Finset.mem_range] at hq ⊢
        refine ⟨⟨b, a - b⟩, ?_, by dsimp; congr; omega⟩; dsimp only; exact ⟨by omega, by omega⟩)
      (fun p hp ↦ by
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
        have hcho : Nat.choose (n + 1) (p.1 + p.2) * Nat.choose (p.1 + p.2) p.1 =
            Nat.choose (n + 1) p.1 * Nat.choose (n + 1 - p.1) p.2 := by
          simpa [Nat.add_sub_cancel_left] using
            Nat.choose_mul (n := n + 1) (k := p.1 + p.2) (s := p.1) (by omega)
        have hchoC : (Nat.choose (n + 1) (p.1 + p.2) : ℂ) * (Nat.choose (p.1 + p.2) p.1 : ℂ) =
            (Nat.choose (n + 1) p.1 : ℂ) * (Nat.choose (n + 1 - p.1) p.2 : ℂ) := by
          exact_mod_cast hcho
        rw [Nat.add_sub_cancel_left]
        linear_combination (-1 : ℂ) ^ p.2 * Ψ (b' + (p.1 : ℝ) * h) * x ^ (p.1 + p.2) * hchoC.symm)
  rw [hexp, hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [numTaylorCoeff_def, fwdDiff_iter_eq_sum, Finset.mul_sum, Finset.sum_mul]

/-- Polynomial identity form of `\label{sect3-eq2bis}`. -/
theorem bernsteinTaylorPoly_eq_sum_monomial (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ) (b' : ℝ) :
    bernsteinTaylorPoly ε n Ψ b' =
      ∑ κ ∈ Finset.range (n + 2),
        Polynomial.C (numTaylorCoeff ε n κ Ψ b') * Polynomial.X ^ κ := by
  apply Polynomial.funext; intro x
  rw [bernsteinTaylorPoly_eval_eq_sum_numTaylorCoeff, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Relating `bernsteinTaylorPoly` for $\Psi = \psi \circ \Upsilon$ to the regular
superoscillating sum with frequencies `regularFreq ε n`. -/
theorem bernsteinTaylorPoly_eval_comp_upsilon (ε : ℕ → ℝ) (n : ℕ) (ψ : ℝ → ℂ) (b b' : ℝ) :
    (bernsteinTaylorPoly ε n (ψ ∘ upsilon) b').eval (b : ℂ) =
      ∑ ν : Fin (n + 2), regularCoeff n ν (upsilon b) * ψ (2 * b' + regularFreq ε n ν) := by
  rw [bernsteinTaylorPoly_eval]
  refine Finset.sum_bij
    (fun (ν : ℕ) (hν : ν ∈ Finset.range (n + 2)) ↦
      (⟨n + 1 - ν, by have := Finset.mem_range.mp hν; omega⟩ : Fin (n + 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ν₁ h₁ ν₂ h₂ h ↦ by
      have hv := congrArg Fin.val h; have h1 := Finset.mem_range.mp h₁
      have h2 := Finset.mem_range.mp h₂; dsimp only at hv; omega)
    (fun μ _ ↦ ⟨n + 1 - μ.1, Finset.mem_range.mpr (by omega), by ext; dsimp only; omega⟩)
    (fun ν hν ↦ ?_)
  have hν_le : ν ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hν)
  have hsub_sub : n + 1 - (n + 1 - ν) = ν := Nat.sub_sub_self hν_le
  have hN_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [Function.comp_apply, upsilon_apply, regularCoeff_def, regularFreq_def]
  have hpsi :
      ψ (2 * (b' + (ν : ℝ) * ((1 - ε n) / ((n + 1 : ℕ) : ℝ))) - 1) =
      ψ (2 * b' + (1 - 2 * ((((n + 1 - ν : ℕ) : ℝ) +
        ε n * (((n + 1 - (n + 1 - ν) : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ)))) := by
    congr 1; rw [hsub_sub, Nat.cast_sub hν_le]; field_simp [hN_ne]; ring
  rw [hpsi, hsub_sub, Nat.choose_symm hν_le, Nat.cast_sub hν_le,
    show ((1 + (2 * b - 1)) / 2 : ℝ) = b by ring,
    show ((1 - (2 * b - 1)) / 2 : ℝ) = 1 - b by ring]
  push_cast; ring_nf

private noncomputable def upsilonProdHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (upsilon p.1, 2 * p.2)
  invFun q := ((q.1 + 1) / 2, q.2 / 2)
  left_inv p := by ext <;> simp [upsilon_apply]
  right_inv q := by
    ext
    · simp [upsilon_apply]; ring
    · ring
  continuous_toFun :=
    (continuous_upsilon.comp continuous_fst).prodMk (continuous_const.mul continuous_snd)
  continuous_invFun := by fun_prop

private lemma tendstoUniformlyOn_upsilonProd_iff {ι : Type*} {A : Set ℝ} {ψ : ℝ → ℂ}
    {ε : ι → ℕ → ℝ} :
    (∀ K ⊆ supershiftDomain A, IsCompact K →
      TendstoUniformlyOn
        (fun n (q : ι × ℝ × ℝ) ↦
          ∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 * ψ (q.2.2 + regularFreq (ε q.1) n ν))
        (fun q ↦ ψ (q.2.1 + q.2.2)) atTop (univ ×ˢ K)) ↔
    (∀ K ⊆ posSupershiftDomain (upsilon ⁻¹' A), IsCompact K →
      TendstoUniformlyOn
        (fun n (q : ι × ℝ × ℝ) ↦
          (bernsteinTaylorPoly (ε q.1) n (ψ ∘ upsilon) q.2.2).eval (q.2.1 : ℂ))
        (fun q ↦ (ψ ∘ upsilon) (q.2.1 + q.2.2)) atTop (univ ×ˢ K)) := by
  have hfst : ∀ q : ℝ × ℝ, upsilon (upsilonProdHomeomorph.symm q).1 = q.1 := fun q ↦ by
    simp [upsilonProdHomeomorph, upsilon_apply]; ring
  have hsnd : ∀ q : ℝ × ℝ, 2 * (upsilonProdHomeomorph.symm q).2 = q.2 := fun q ↦ by
    simp [upsilonProdHomeomorph]; ring
  constructor
  · intro h K hK hK_comp
    have hspec := h (upsilonProdHomeomorph '' K)
      (by rintro _ ⟨p, hp, rfl⟩; exact mem_posSupershiftDomain_upsilon_iff.mp (hK hp))
      (hK_comp.image upsilonProdHomeomorph.continuous)
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ; filter_upwards [hspec δ hδ] with n hn q hq
    have hpt := hn (q.1, upsilonProdHomeomorph q.2) ⟨mem_univ _, ⟨q.2, hq.2, rfl⟩⟩
    rwa [bernsteinTaylorPoly_eval_comp_upsilon,
      show (ψ ∘ upsilon) (q.2.1 + q.2.2) = ψ (upsilon q.2.1 + 2 * q.2.2) by
        simp only [Function.comp_apply, upsilon_apply]; congr 1; ring]
  · intro h K' hK' hK'_comp
    have hspec := h (upsilonProdHomeomorph.symm '' K')
      (by rintro _ ⟨q, hq, rfl⟩; rw [mem_posSupershiftDomain_upsilon_iff, hfst, hsnd]; exact hK' hq)
      (hK'_comp.image upsilonProdHomeomorph.symm.continuous)
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ; filter_upwards [hspec δ hδ] with n hn q hq
    have hpt := hn (q.1, upsilonProdHomeomorph.symm q.2) ⟨mem_univ _, ⟨q.2, hq.2, rfl⟩⟩
    have hsum :
        (ψ ∘ upsilon) ((upsilonProdHomeomorph.symm q.2).1 + (upsilonProdHomeomorph.symm q.2).2) =
          ψ (q.2.1 + q.2.2) := by
      simp only [Function.comp_apply]
      rw [show upsilon ((upsilonProdHomeomorph.symm q.2).1 + (upsilonProdHomeomorph.symm q.2).2) =
        upsilon (upsilonProdHomeomorph.symm q.2).1 + 2 * (upsilonProdHomeomorph.symm q.2).2 by
          simp only [upsilon_apply]; ring, hfst, hsnd]
    rwa [bernsteinTaylorPoly_eval_comp_upsilon, hfst, hsnd, hsum] at hpt

/-- Equivalence between `IsRegularSupershift A ψ` (for $A = \mathbb{R}$ or $A = (-1, \infty)$)
and continuity plus uniform convergence of `bernsteinTaylorPoly` on compact subsets of
$\mathbb{B}(\Upsilon^{-1}(A))$ for single null sequences and uniformly null families. -/
theorem isRegularSupershift_iff_bernsteinTaylorPoly.{u} {A : Set ℝ}
    (hA : A = univ ∨ A = Ioi (-1)) {ψ : ℝ → ℂ} :
    IsRegularSupershift.{u} A ψ ↔
      ContinuousOn (ψ ∘ upsilon) (upsilon ⁻¹' A) ∧
      (∀ {ε : ℕ → ℝ}, IsNullOffsetSeq ε →
        ∀ K ⊆ posSupershiftDomain (upsilon ⁻¹' A), IsCompact K →
          TendstoUniformlyOn
            (fun n (p : ℝ × ℝ) ↦ (bernsteinTaylorPoly ε n (ψ ∘ upsilon) p.2).eval (p.1 : ℂ))
            (fun p ↦ (ψ ∘ upsilon) (p.1 + p.2)) atTop K) ∧
      (∀ {ι : Type u} {ε : ι → ℕ → ℝ},
        (∀ i n, ε i n ∈ Ico (0 : ℝ) 1) →
        TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ →
        ∀ K ⊆ posSupershiftDomain (upsilon ⁻¹' A), IsCompact K →
          TendstoUniformlyOn
            (fun n (q : ι × ℝ × ℝ) ↦
              (bernsteinTaylorPoly (ε q.1) n (ψ ∘ upsilon) q.2.2).eval (q.2.1 : ℂ))
            (fun q ↦ (ψ ∘ upsilon) (q.2.1 + q.2.2)) atTop (univ ×ˢ K)) := by
  have hcont_iff : ContinuousOn ψ A ↔ ContinuousOn (ψ ∘ upsilon) (upsilon ⁻¹' A) := by
    refine ⟨fun h ↦ h.comp continuous_upsilon.continuousOn (mapsTo_preimage upsilon A), fun h ↦ ?_⟩
    have hcomp := h.comp (by fun_prop : Continuous fun a : ℝ ↦ (a + 1) / 2).continuousOn (s := A)
      (fun a ha ↦ by simpa [upsilon_apply, show 2 * ((a + 1) / 2) - 1 = a by ring] using ha)
    exact hcomp.congr fun a _ ↦ by simp [upsilon_apply, show 2 * ((a + 1) / 2) - 1 = a by ring]
  have hpunit : ∀ {S : Set (ℝ × ℝ)} {F : ℕ → ℝ × ℝ → ℂ} {G : ℝ × ℝ → ℂ},
      TendstoUniformlyOn F G atTop S ↔
        TendstoUniformlyOn (fun n (q : PUnit.{1} × ℝ × ℝ) ↦ F n q.2) (fun q ↦ G q.2) atTop
          ((univ : Set PUnit.{1}) ×ˢ S) := by
    intro S F G; simp only [Metric.tendstoUniformlyOn_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun h δ hδ ↦ by filter_upwards [h δ hδ] with n hn q hq using hn q.2 hq,
      fun h δ hδ ↦ by filter_upwards [h δ hδ] with n hn p hp using hn (PUnit.unit, p) hp⟩
  have hsingle_iff :
      (∀ {ε : ℕ → ℝ}, IsNullOffsetSeq ε →
        ∀ K ⊆ supershiftDomain A, IsCompact K →
          TendstoUniformlyOn
            (fun n (p : ℝ × ℝ) ↦
              ∑ ν : Fin (n + 2), regularCoeff n ν p.1 * ψ (p.2 + regularFreq ε n ν))
            (fun p ↦ ψ (p.1 + p.2)) atTop K) ↔
      (∀ {ε : ℕ → ℝ}, IsNullOffsetSeq ε →
        ∀ K ⊆ posSupershiftDomain (upsilon ⁻¹' A), IsCompact K →
          TendstoUniformlyOn
            (fun n (p : ℝ × ℝ) ↦ (bernsteinTaylorPoly ε n (ψ ∘ upsilon) p.2).eval (p.1 : ℂ))
            (fun p ↦ (ψ ∘ upsilon) (p.1 + p.2)) atTop K) :=
    ⟨fun h ε hε K hK hKc ↦ hpunit.mpr ((tendstoUniformlyOn_upsilonProd_iff
        (ε := fun (_ : PUnit.{1}) ↦ ε)).mp (fun K' hK' hKc' ↦ hpunit.mp (h hε K' hK' hKc'))
        K hK hKc),
      fun h ε hε K hK hKc ↦ hpunit.mpr ((tendstoUniformlyOn_upsilonProd_iff
        (ε := fun (_ : PUnit.{1}) ↦ ε)).mpr (fun K' hK' hKc' ↦ hpunit.mp (h hε K' hK' hKc'))
        K hK hKc)⟩
  refine ⟨fun h ↦ ⟨hcont_iff.mp h.continuousOn_ψ, hsingle_iff.mp h.tcsp_single,
      fun hm hu ↦ tendstoUniformlyOn_upsilonProd_iff.mp (h.tcsp_uniform hm hu)⟩,
    fun ⟨hc, hs, hu⟩ ↦ ⟨?_, ?_, ?_, hcont_iff.mpr hc, hsingle_iff.mpr hs,
      fun hm hu' ↦ tendstoUniformlyOn_upsilonProd_iff.mpr (hu hm hu')⟩⟩
  · rcases hA with rfl | rfl <;> simp [isOpen_Ioi]
  · rcases hA with rfl | rfl; exacts [ordConnected_univ, ordConnected_Ioi]
  · rcases hA with rfl | rfl
    · exact ⟨0, mem_univ _, 3, mem_univ _, by norm_num⟩
    · exact ⟨0, by norm_num, 3, by norm_num, by norm_num⟩

/-! ### 2. Shifted Legendre Orthonormal Basis and Coefficient Inversion -/

/-- The shifted Legendre polynomial $L_\nu(1 - 2X) = \sum_{\kappa = 0}^\nu (-1)^\kappa
\binom{\nu}{\kappa} \binom{\nu + \kappa}{\kappa} X^\kappa \in \mathbb{R}[X]$. -/
noncomputable def shiftedLegendrePoly (ν : ℕ) : Polynomial ℝ :=
  ∑ κ ∈ Finset.range (ν + 1),
    Polynomial.C ((-1 : ℝ) ^ κ * (Nat.choose ν κ : ℝ) * (Nat.choose (ν + κ) κ : ℝ)) *
      Polynomial.X ^ κ

/-- Definitional unfolding of `shiftedLegendrePoly`. -/
theorem shiftedLegendrePoly_def (ν : ℕ) :
    shiftedLegendrePoly ν =
      ∑ κ ∈ Finset.range (ν + 1),
        Polynomial.C ((-1 : ℝ) ^ κ * (Nat.choose ν κ : ℝ) * (Nat.choose (ν + κ) κ : ℝ)) *
          Polynomial.X ^ κ := by
  rfl

/-- Identification of `shiftedLegendrePoly ν` with `Polynomial.shiftedLegendre ν` mapped into
$\mathbb{R}[X]$. -/
theorem shiftedLegendrePoly_eq_map_shiftedLegendre (ν : ℕ) :
    shiftedLegendrePoly ν = (Polynomial.shiftedLegendre ν).map (algebraMap ℤ ℝ) := by
  ext κ
  rw [Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre, shiftedLegendrePoly_def,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]; rw [Nat.choose_symm_add]
  by_cases hκ : κ < ν + 1
  · simp [hκ]
  · simp [hκ, Nat.choose_eq_zero_of_lt (by omega : ν < κ)]

/-- Explicit monomial coefficients of `shiftedLegendrePoly ν`. -/
theorem coeff_shiftedLegendrePoly (ν κ : ℕ) :
    (shiftedLegendrePoly ν).coeff κ =
      (-1 : ℝ) ^ κ * (Nat.choose ν κ : ℝ) * (Nat.choose (ν + κ) κ : ℝ) := by
  rw [shiftedLegendrePoly_eq_map_shiftedLegendre, Polynomial.coeff_map,
    Polynomial.coeff_shiftedLegendre, Nat.choose_symm_add]; simp

/-- Natural degree of `shiftedLegendrePoly ν` is $\nu$. -/
@[simp] theorem natDegree_shiftedLegendrePoly (ν : ℕ) :
    (shiftedLegendrePoly ν).natDegree = ν := by
  rw [shiftedLegendrePoly_eq_map_shiftedLegendre,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
    Polynomial.natDegree_shiftedLegendre]

/-- The $L^2([0, 1])$-normalized shifted Legendre basis function
$\ell_\nu(\xi) = \sqrt{2\nu + 1} \, L_\nu(1 - 2\xi)$. -/
noncomputable def shiftedLegendreBasis (ν : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * ν + 1) * (shiftedLegendrePoly ν).eval ξ

/-- Definitional unfolding of `shiftedLegendreBasis`. -/
theorem shiftedLegendreBasis_def (ν : ℕ) :
    shiftedLegendreBasis ν = fun ξ ↦ Real.sqrt (2 * ν + 1) * (shiftedLegendrePoly ν).eval ξ := by
  rfl

/-- Pointwise evaluation of `shiftedLegendreBasis`. -/
theorem shiftedLegendreBasis_apply (ν : ℕ) (ξ : ℝ) :
    shiftedLegendreBasis ν ξ = Real.sqrt (2 * ν + 1) * (shiftedLegendrePoly ν).eval ξ := by
  rfl

/-- Connection between `shiftedLegendreBasis` and PaperLib's
`Polynomial.shiftedLegendreOrthonormal`:
$\ell_\nu(\xi) = (-1)^\nu \varphi_\nu(\xi)$. -/
theorem shiftedLegendreBasis_eq_neg_one_pow_mul_orthonormal (ν : ℕ) (ξ : ℝ) :
    shiftedLegendreBasis ν ξ = (-1 : ℝ) ^ ν * Polynomial.shiftedLegendreOrthonormal ν ξ := by
  have hleg := Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two ν (2 * ξ - 1)
  rw [show (2 * ξ - 1 + 1) / 2 = ξ by ring, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, ← shiftedLegendrePoly_eq_map_shiftedLegendre] at hleg
  rw [shiftedLegendreBasis_apply, Polynomial.shiftedLegendreOrthonormal_apply, hleg]
  have hsign : (-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν = 1 := by
    rw [← pow_add, ← two_mul]; exact Even.neg_one_pow (even_two_mul ν)
  calc
    Real.sqrt (2 * ν + 1) * (shiftedLegendrePoly ν).eval ξ
        = ((-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν) *
            (Real.sqrt (2 * ν + 1) * (shiftedLegendrePoly ν).eval ξ) := by
          rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ ν * (Real.sqrt (2 * ν + 1) * ((-1 : ℝ) ^ ν * (shiftedLegendrePoly ν).eval ξ)) :=
          by ring

/-- Continuity of `shiftedLegendreBasis ν`. -/
@[fun_prop] theorem continuous_shiftedLegendreBasis (ν : ℕ) :
    Continuous (shiftedLegendreBasis ν) := by
  rw [shiftedLegendreBasis_def]
  exact continuous_const.mul (shiftedLegendrePoly ν).continuous

/-- $L^2([0, 1])$ orthonormality of the shifted Legendre basis `shiftedLegendreBasis`, derived
from `Polynomial.integral_shiftedLegendreOrthonormal_mul`. -/
theorem integral_shiftedLegendreBasis_mul (ν μ : ℕ) :
    ∫ ξ in (0 : ℝ)..1, shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ =
      if ν = μ then 1 else 0 := by
  have hfun :
      (fun ξ : ℝ ↦ shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ) =
      fun ξ : ℝ ↦ ((-1 : ℝ) ^ ν * (-1 : ℝ) ^ μ) *
        (Polynomial.shiftedLegendreOrthonormal ν ξ *
          Polynomial.shiftedLegendreOrthonormal μ ξ) := by
    ext ξ
    simp only [shiftedLegendreBasis_eq_neg_one_pow_mul_orthonormal]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul]
  split_ifs with h
  · subst h; rw [mul_one, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul ν)]
  · rw [mul_zero]

private lemma integral_shiftedLegendreBasis_mul_complex (ν μ : ℕ) :
    ∫ ξ in (0 : ℝ)..1,
      (shiftedLegendreBasis ν ξ : ℂ) * (shiftedLegendreBasis μ ξ : ℂ) =
      if ν = μ then 1 else 0 := by
  have hofReal := intervalIntegral.integral_ofReal (μ := volume)
    (f := fun ξ : ℝ ↦ shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ) (a := 0) (b := 1)
  rw [integral_shiftedLegendreBasis_mul, apply_ite (Complex.ofReal : ℝ → ℂ),
    Complex.ofReal_one, Complex.ofReal_zero] at hofReal
  simpa [Complex.ofReal_mul] using hofReal

private lemma intervalIntegral_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simp_rw [← Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    simp_rw [Finset.sum_apply]
    rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Shifted Legendre expansion coefficient $\gamma_{n+1, \nu}^{\boldsymbol{\epsilon}}(\Psi)(R, b')
= \int_0^1 \mathbb{T}_{n+1}^{\boldsymbol{\epsilon}}(\Psi)(R\xi, b')\, \ell_\nu(\xi)\, d\xi$. -/
noncomputable def legendreCoeff (ε : ℕ → ℝ) (n ν : ℕ) (Ψ : ℝ → ℂ) (R b' : ℝ) : ℂ :=
  ∫ ξ in (0 : ℝ)..1,
    (bernsteinTaylorPoly ε n Ψ b').eval ((R * ξ : ℝ) : ℂ) * (shiftedLegendreBasis ν ξ : ℂ)

/-- Definitional unfolding of `legendreCoeff`. -/
theorem legendreCoeff_def (ε : ℕ → ℝ) (n ν : ℕ) (Ψ : ℝ → ℂ) (R b' : ℝ) :
    legendreCoeff ε n ν Ψ R b' =
      ∫ ξ in (0 : ℝ)..1,
        (bernsteinTaylorPoly ε n Ψ b').eval ((R * ξ : ℝ) : ℂ) * (shiftedLegendreBasis ν ξ : ℂ) := by
  rfl

private lemma exists_shiftedLegendreBasis_expansion (P : Polynomial ℂ) :
    ∃ c : ℕ → ℂ, ∀ ξ : ℝ, P.eval (ξ : ℂ) =
      ∑ ν ∈ Finset.range (P.natDegree + 1), c ν * (shiftedLegendreBasis ν ξ : ℂ) := by
  set d : ℕ := P.natDegree
  let P_re : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k).re * Polynomial.X ^ k
  let P_im : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k).im * Polynomial.X ^ k
  have hdeg_le : ∀ (f : ℕ → ℝ),
      (∑ k ∈ Finset.range (d + 1), Polynomial.C (f k) * Polynomial.X ^ k).degree <
        ((d + 1 : ℕ) : WithBot ℕ) := fun f ↦ by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    refine Nat.lt_succ_of_le ((Polynomial.natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun k hk ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))⟩
  obtain ⟨c_re, hc_re⟩ :=
    Polynomial.exists_eq_sum_shiftedLegendreOrthonormal (hdeg_le fun k ↦ (P.coeff k).re)
  obtain ⟨c_im, hc_im⟩ :=
    Polynomial.exists_eq_sum_shiftedLegendreOrthonormal (hdeg_le fun k ↦ (P.coeff k).im)
  refine ⟨fun ν ↦ (-1 : ℂ) ^ ν * ((c_re ν : ℂ) + Complex.I * (c_im ν : ℂ)), fun ξ ↦ ?_⟩
  have heval_split : P.eval (ξ : ℂ) =
      Complex.ofReal (P_re.eval ξ) + Complex.I * Complex.ofReal (P_im.eval ξ) := by
    rw [P.eval_eq_sum_range, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    nth_rw 1 [← Complex.re_add_im (P.coeff k)]
    push_cast
    ring
  rw [heval_split, hc_re ξ, hc_im ξ]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [shiftedLegendreBasis_eq_neg_one_pow_mul_orthonormal]
  push_cast
  have hsign : (-1 : ℂ) ^ ν * (-1 : ℂ) ^ ν = 1 := by
    rw [← pow_add, ← two_mul]; exact Even.neg_one_pow (even_two_mul ν)
  linear_combination (-((c_re ν : ℂ) + Complex.I * (c_im ν : ℂ)) *
    (Polynomial.shiftedLegendreOrthonormal ν ξ : ℂ)) * hsign

/-- Orthonormal shifted Legendre expansion of `bernsteinTaylorPoly`. -/
theorem bernsteinTaylorPoly_eval_eq_sum_legendreCoeff (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ)
    (R b' ξ : ℝ) :
    (bernsteinTaylorPoly ε n Ψ b').eval ((R * ξ : ℝ) : ℂ) =
      ∑ ν ∈ Finset.range (n + 2),
        legendreCoeff ε n ν Ψ R b' * (shiftedLegendreBasis ν ξ : ℂ) := by
  let P : Polynomial ℂ :=
    (bernsteinTaylorPoly ε n Ψ b').comp (Polynomial.C (R : ℂ) * Polynomial.X)
  have hP_eval : ∀ t : ℝ,
      P.eval (t : ℂ) = (bernsteinTaylorPoly ε n Ψ b').eval ((R * t : ℝ) : ℂ) := fun t ↦ by
    simp [P, Polynomial.eval_comp]
  have hP_deg : P.natDegree ≤ n + 1 := by
    dsimp [P]; rw [bernsteinTaylorPoly_eq_sum_monomial]
    refine Polynomial.natDegree_comp_le.trans ?_
    refine (Nat.mul_le_mul ((Polynomial.natDegree_sum_le _ _).trans ?_)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))).trans_eq (mul_one _)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun κ hκ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hκ))⟩
  obtain ⟨c, hc⟩ := exists_shiftedLegendreBasis_expansion P
  let c' : ℕ → ℂ := fun ν ↦ if ν ≤ P.natDegree then c ν else 0
  have hP_sum : ∀ t : ℝ,
      (bernsteinTaylorPoly ε n Ψ b').eval ((R * t : ℝ) : ℂ) =
      ∑ ν ∈ Finset.range (n + 2), c' ν * (shiftedLegendreBasis ν t : ℂ) := by
    intro t
    rw [← hP_eval t, hc t,
      ← Finset.sum_subset (Finset.range_mono (by omega : P.natDegree + 1 ≤ n + 2))]
    · exact Finset.sum_congr rfl fun ν hν ↦ by
        simp [c', Nat.le_of_lt_succ (Finset.mem_range.mp hν)]
    · intro ν _ hnot; rw [Finset.mem_range] at hnot
      simp [c', not_le.mpr (by omega : P.natDegree < ν)]
  have hcoeff_eq : ∀ μ ∈ Finset.range (n + 2), legendreCoeff ε n μ Ψ R b' = c' μ := by
    intro μ hμ; rw [legendreCoeff_def]
    have hfun :
        (fun t : ℝ ↦ (bernsteinTaylorPoly ε n Ψ b').eval ((R * t : ℝ) : ℂ) *
          (shiftedLegendreBasis μ t : ℂ)) =
        fun t : ℝ ↦ ∑ ν ∈ Finset.range (n + 2),
          c' ν * ((shiftedLegendreBasis ν t : ℂ) * (shiftedLegendreBasis μ t : ℂ)) := by
      ext t; rw [hP_sum t, Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hfun, intervalIntegral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreBasis_mul_complex]
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hne; simp [hne]
      · intro hnot; exact absurd hμ hnot
    · intro ν _
      exact (by fun_prop : Continuous fun t : ℝ ↦
        c' ν * ((shiftedLegendreBasis ν t : ℂ) * (shiftedLegendreBasis μ t : ℂ))).intervalIntegrable
        0 1
  rw [hP_sum ξ]; exact Finset.sum_congr rfl fun ν hν ↦ by rw [hcoeff_eq ν hν]

/-- Parseval's identity for the shifted Legendre coefficients of `bernsteinTaylorPoly`. -/
theorem sum_norm_sq_legendreCoeff (ε : ℕ → ℝ) (n : ℕ) (Ψ : ℝ → ℂ) (R b' : ℝ) :
    ∑ ν ∈ Finset.range (n + 2), ‖legendreCoeff ε n ν Ψ R b'‖ ^ 2 =
      ∫ ξ in (0 : ℝ)..1, ‖(bernsteinTaylorPoly ε n Ψ b').eval ((R * ξ : ℝ) : ℂ)‖ ^ 2 := by
  have hint_term : ∀ ν μ : ℕ, IntervalIntegrable
      (fun ξ : ℝ ↦ (legendreCoeff ε n ν Ψ R b' * star (legendreCoeff ε n μ Ψ R b')).re *
        (shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ)) volume 0 1 := fun ν μ ↦
    (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable 0 1
  have hfun :
      (fun ξ : ℝ ↦ ‖(bernsteinTaylorPoly ε n Ψ b').eval ((R * ξ : ℝ) : ℂ)‖ ^ 2) =
      fun ξ : ℝ ↦ ∑ ν ∈ Finset.range (n + 2), ∑ μ ∈ Finset.range (n + 2),
        ((legendreCoeff ε n ν Ψ R b' * star (legendreCoeff ε n μ Ψ R b')).re *
          (shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ)) := by
    ext ξ
    rw [bernsteinTaylorPoly_eval_eq_sum_legendreCoeff, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hfun, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [intervalIntegral_finset_sum (fun μ _ ↦ hint_term ν μ), Finset.sum_eq_single ν]
    · rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreBasis_mul]
      simp only [↓reduceIte, mul_one, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    · intro μ _ hne
      rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreBasis_mul,
        ite_eq_right (Ne.symm hne), mul_zero]
    · intro hnot; exact absurd hν hnot
  · intro ν _
    rw [show (fun ξ : ℝ ↦ ∑ μ ∈ Finset.range (n + 2),
          (legendreCoeff ε n ν Ψ R b' * star (legendreCoeff ε n μ Ψ R b')).re *
            (shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ)) =
        ∑ μ ∈ Finset.range (n + 2), fun ξ : ℝ ↦
          (legendreCoeff ε n ν Ψ R b' * star (legendreCoeff ε n μ Ψ R b')).re *
            (shiftedLegendreBasis ν ξ * shiftedLegendreBasis μ ξ) from
        funext fun ξ ↦ by simp]
    exact IntervalIntegrable.sum (Finset.range (n + 2)) (fun μ _ ↦ hint_term ν μ)

/-- Monomial-to-Legendre coefficient inversion relation. -/
theorem numTaylorCoeff_mul_pow_eq_sum_legendreCoeff (ε : ℕ → ℝ) (n κ : ℕ) (hκ : κ ≤ n + 1)
    (Ψ : ℝ → ℂ) (R b' : ℝ) :
    numTaylorCoeff ε n κ Ψ b' * (R : ℂ) ^ κ =
      (-1 : ℂ) ^ κ * (Nat.choose (2 * κ) κ : ℂ) *
        ∑ ν ∈ Finset.Ico κ (n + 2),
          (Real.sqrt (2 * ν + 1) : ℂ) * (Nat.choose (ν + κ) (ν - κ) : ℂ) *
            legendreCoeff ε n ν Ψ R b' := by
  let P_lhs : Polynomial ℂ :=
    ∑ m ∈ Finset.range (n + 2),
      Polynomial.C (numTaylorCoeff ε n m Ψ b' * (R : ℂ) ^ m) * Polynomial.X ^ m
  let P_rhs : Polynomial ℂ :=
    ∑ m ∈ Finset.range (n + 2),
      Polynomial.C ((-1 : ℂ) ^ m * (Nat.choose (2 * m) m : ℂ) *
        ∑ ν ∈ Finset.Ico m (n + 2),
          (Real.sqrt (2 * ν + 1) : ℂ) * (Nat.choose (ν + m) (ν - m) : ℂ) *
            legendreCoeff ε n ν Ψ R b') * Polynomial.X ^ m
  have heval_eq : ∀ ξ : ℝ, P_lhs.eval (ξ : ℂ) = P_rhs.eval (ξ : ℂ) := by
    intro ξ
    have hl : P_lhs.eval (ξ : ℂ) = (bernsteinTaylorPoly ε n Ψ b').eval ((R * ξ : ℝ) : ℂ) := by
      rw [bernsteinTaylorPoly_eval_eq_sum_numTaylorCoeff]; dsimp [P_lhs]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Complex.ofReal_mul, mul_pow]; ring
    rw [hl, bernsteinTaylorPoly_eval_eq_sum_legendreCoeff]; dsimp [P_rhs]
    rw [Polynomial.eval_finsetSum]
    let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 2)).sigma (fun ν ↦ Finset.range (ν + 1))
    let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 2)).sigma (fun m ↦ Finset.Ico m (n + 2))
    have hexp1 :
        (∑ ν ∈ Finset.range (n + 2),
          legendreCoeff ε n ν Ψ R b' * (shiftedLegendreBasis ν ξ : ℂ)) =
        ∑ p ∈ S, legendreCoeff ε n p.1 Ψ R b' * (Real.sqrt (2 * p.1 + 1) : ℂ) *
          (-1 : ℂ) ^ p.2 * (Nat.choose p.1 p.2 : ℂ) * (Nat.choose (p.1 + p.2) p.2 : ℂ) *
          (ξ : ℂ) ^ p.2 := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [shiftedLegendreBasis_apply, shiftedLegendrePoly_def, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_natCast]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hexp2 :
        (∑ m ∈ Finset.range (n + 2),
          (Polynomial.C ((-1 : ℂ) ^ m * (Nat.choose (2 * m) m : ℂ) *
            ∑ ν ∈ Finset.Ico m (n + 2),
              (Real.sqrt (2 * ν + 1) : ℂ) * (Nat.choose (ν + m) (ν - m) : ℂ) *
                legendreCoeff ε n ν Ψ R b') * Polynomial.X ^ m).eval (ξ : ℂ)) =
        ∑ q ∈ T, (-1 : ℂ) ^ q.1 * (Nat.choose (2 * q.1) q.1 : ℂ) *
          (Real.sqrt (2 * q.2 + 1) : ℂ) * (Nat.choose (q.2 + q.1) (q.2 - q.1) : ℂ) *
          legendreCoeff ε n q.2 Ψ R b' * (ξ : ℂ) ^ q.1 := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hexp1, hexp2]
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        simp only [S, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
      (fun p₁ _ p₂ _ h_eq ↦ by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h_eq; have h2' : p₁.1 = p₂.1 := eq_of_heq h2
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp at h1 h2'; subst h1; subst h2'; rfl)
      (fun q hq ↦ by
        rcases q with ⟨a, b⟩
        simp only [S, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢
        refine ⟨⟨b, a⟩, ?_, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩)
      (fun p hp ↦ by
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
        have hcho : Nat.choose p.1 p.2 * Nat.choose (p.1 + p.2) p.2 =
            Nat.choose (2 * p.2) p.2 * Nat.choose (p.1 + p.2) (p.1 - p.2) := by
          have h1 := Nat.choose_mul (n := p.1 + p.2) (k := 2 * p.2) (s := p.2) (by omega)
          rw [show p.1 + p.2 - p.2 = p.1 by omega, show 2 * p.2 - p.2 = p.2 by omega,
            ← Nat.choose_symm (by omega : 2 * p.2 ≤ p.1 + p.2),
            show p.1 + p.2 - 2 * p.2 = p.1 - p.2 by omega] at h1
          linarith
        have hchoC : (Nat.choose p.1 p.2 : ℂ) * (Nat.choose (p.1 + p.2) p.2 : ℂ) =
            (Nat.choose (2 * p.2) p.2 : ℂ) * (Nat.choose (p.1 + p.2) (p.1 - p.2) : ℂ) := by
          exact_mod_cast hcho
        linear_combination legendreCoeff ε n p.1 Ψ R b' * (Real.sqrt (2 * p.1 + 1) : ℂ) *
          (-1 : ℂ) ^ p.2 * (ξ : ℂ) ^ p.2 * hchoC)
  have hpoly_eq : P_lhs = P_rhs := Polynomial.eq_of_infinite_eval_eq P_lhs P_rhs
    ((Set.infinite_range_of_injective Complex.ofReal_injective).mono
      (by rintro _ ⟨ξ, rfl⟩; exact heval_eq ξ))
  have hcoeff := congr_arg (fun P : Polynomial ℂ ↦ P.coeff κ) hpoly_eq
  have hκ_mem : κ ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  simp only [P_lhs, P_rhs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single κ, Finset.sum_eq_single κ] at hcoeff
  · simpa using hcoeff
  · intro m _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd hκ_mem hnot
  · intro m _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd hκ_mem hnot

end Papers.arxiv_2312_05089
