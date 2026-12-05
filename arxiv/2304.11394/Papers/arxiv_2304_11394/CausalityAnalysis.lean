module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2304_11394.Spacetime

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Polynomial.Order

/-!
# Mass-Shell Polynomial Reduction and Equal-Time Causality Analysis

This module formalizes the polynomial mass-shell decomposition and tempered-distribution
causality analysis from Section 3 of Zixuan Feng, *Spin Statistics and Field Equations for any
Spin* (`arXiv:2304.11394v1`).

Given a four-momentum polynomial `P ∈ ℂ[p⁰, p¹, p², p³]`, substituting `(p⁰)² = p² + m²` yields
three-momentum polynomials `P₀, Q₀ ∈ ℂ[p¹, p², p³]` such that
`P(E_m(p), p) = P₀(p) + 2 E_m(p) Q₀(p)` on the positive-energy mass shell, preserving definite
parity on `P₀` and reversing it on `Q₀`. In momentum space, the equal-time free-field
(anti)commutator distribution takes the form
`φ ↦ ∫ p, (α (2 E_m(p))⁻¹ P₀(p) + β Q₀(p)) (𝓕 φ)(p)`. The polynomial part `β Q₀(p)` produces
derivatives of `δ³` and hence vanishes on every Schwartz test function supported away from `0`.
Conversely, for `m > 0`, vanishing of the full distribution away from `0` forces `α • P₀ = 0`:
cutting off by a smooth bump near `0` expresses `u(p) = α P₀(p) / (2 E_m(p))` as a convolution
with the Fourier transform of a compactly supported smooth bump, yielding an entire continuation
along any complex line `w ↦ (w, a, b)` whose square satisfies
`4 (w² + a² + b² + m²) U(w)² = (α P₀(w, a, b))²`, contradicting parity of analytic vanishing
order at `w₀ = i √(a² + b² + m²)` unless `α • P₀ = 0`.

## Main declarations

* `massShellSpatialQuad`, `massShellPolyEven`, `massShellPolyOdd`: three-momentum polynomials
  `P₀, Q₀` extracted from a four-momentum polynomial `P` by reducing `(p⁰)² = p² + m²`.
* `eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd`: on-shell identity
  `P(E_m(p), p) = P₀(p) + 2 E_m(p) Q₀(p)`.
* `parity_massShellPolyEven`, `parity_massShellPolyOdd`: definite-parity preservation for `P₀`
  and sign reversal for `Q₀`.
* `eval_massShellPolyEven_eq`, `two_mul_energy_mul_eval_massShellPolyOdd_eq`: closed formulas
  recovering `P₀(p)` and `2 E_m(p) Q₀(p)` from `P(E_m(p), ±p)` under definite parity, plus
  rest-frame and odd-parity non-vanishing corollaries.
* `deltaPlusSymbol`, `equalTimeCommutatorDist`: the equal-time momentum-space kernel and
  tempered distribution on `𝓢(EuclideanSpace ℝ (Fin 3), ℂ)`.
* `equalTimeCommutatorDist_poly_part_eq_zero_of_zero_not_mem_tsupport`: the `Q₀` contribution
  vanishes for test functions supported away from `0`.
* `equalTimeCommutatorDist_eq_zero_of_alpha_eq_zero`,
  `alpha_mul_polyEven_eq_zero_of_equalTimeCommutatorDist_eq_zero`,
  `equalTimeCommutatorDist_iff`: exact characterization of microscopic causality off the origin
  for `m > 0`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 3 (`L623–L633`): mass-shell reduction `π(p) = P(p) + 2 √(p² + m²) Q(p)` and parity
    relations `P(-p) = (-1)^{2A+2D} P(p)`, `Q(-p) = -(-1)^{2A+2D} Q(p)`.
  * Section 3 (`L634–L648`): equal-time commutator distribution in terms of
    `P(-i∇) Δ₊(x - y, 0)` and `Q(-i∇) δ³(x - y)`, and vanishing off `x = y` forcing `α = 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap LineDeriv ContDiff RealInnerProductSpace

namespace Papers.arxiv_2304_11394

/-! ### 1. Mass-Shell Polynomial Reduction -/

/-- The spatial mass-shell quadratic polynomial `p₁² + p₂² + p₃² + m² ∈ ℂ[p₁, p₂, p₃]`. -/
def massShellSpatialQuad (m : ℝ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C ((m : ℂ) ^ 2)

/-- Definitional unfolding of `massShellSpatialQuad`. -/
theorem massShellSpatialQuad_def (m : ℝ) :
    massShellSpatialQuad m =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
        MvPolynomial.C ((m : ℂ) ^ 2) := by
  rfl

@[simp]
theorem eval_massShellSpatialQuad (m : ℝ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellSpatialQuad m) =
      (massShellEnergy m p : ℂ) ^ 2 := by
  rw [massShellSpatialQuad_def]
  have hsq : (massShellEnergy m p) ^ 2 = p ⬝ᵥ p + m ^ 2 := massShellEnergy_sq m p
  have hdot : p ⬝ᵥ p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hcast : ((massShellEnergy m p : ℂ) ^ 2) =
      ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + (m : ℂ) ^ 2) := by
    exact_mod_cast (hsq.trans (by rw [hdot]))
  simp [hcast]

/-- The mass-shell spatial quadratic polynomial is invariant under `p ↦ -p`. -/
theorem aeval_neg_massShellSpatialQuad (m : ℝ) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
        (massShellSpatialQuad m) =
      massShellSpatialQuad m := by
  simp [massShellSpatialQuad_def]

/-- Even `p⁰`-power part `P₀ ∈ ℂ[p¹, p², p³]` obtained by replacing `(p⁰)² ↦ p² + m²` in
`P ∈ ℂ[p⁰, p¹, p², p³]`. -/
def massShellPolyEven (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 3) ℂ :=
  let q := MvPolynomial.finSuccEquiv ℂ 3 P
  ∑ k ∈ q.support, if Even k then q.coeff k * massShellSpatialQuad m ^ (k / 2) else 0

/-- Odd `p⁰`-power part `Q₀ ∈ ℂ[p¹, p², p³]` obtained by replacing `(p⁰)² ↦ p² + m²` in
`P ∈ ℂ[p⁰, p¹, p², p³]`, normalized so that `P(E_m(p), p) = P₀(p) + 2 E_m(p) Q₀(p)`. -/
def massShellPolyOdd (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 3) ℂ :=
  let q := MvPolynomial.finSuccEquiv ℂ 3 P
  MvPolynomial.C ((2 : ℂ)⁻¹) *
    ∑ k ∈ q.support, if ¬ Even k then q.coeff k * massShellSpatialQuad m ^ (k / 2) else 0

/-- Definitional unfolding of `massShellPolyEven`. -/
theorem massShellPolyEven_def (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) :
    massShellPolyEven m P =
      ∑ k ∈ (MvPolynomial.finSuccEquiv ℂ 3 P).support,
        if Even k then (MvPolynomial.finSuccEquiv ℂ 3 P).coeff k *
          massShellSpatialQuad m ^ (k / 2) else 0 := by
  rfl

/-- Definitional unfolding of `massShellPolyOdd`. -/
theorem massShellPolyOdd_def (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) :
    massShellPolyOdd m P =
      MvPolynomial.C ((2 : ℂ)⁻¹) *
        ∑ k ∈ (MvPolynomial.finSuccEquiv ℂ 3 P).support,
          if ¬ Even k then (MvPolynomial.finSuccEquiv ℂ 3 P).coeff k *
            massShellSpatialQuad m ^ (k / 2) else 0 := by
  rfl

private theorem fin_cons_massShellVec (m : ℝ) (p : Fin 3 → ℝ) :
    (fun μ : Fin 4 ↦ (massShellVec m p μ : ℂ)) =
      Fin.cons (massShellEnergy m p : ℂ) (fun i : Fin 3 ↦ (p i : ℂ)) := by
  funext μ
  fin_cases μ
  · simp [massShellVec_zero_coord]
  · change (massShellVec m p 1 : ℂ) = (p 0 : ℂ)
    simpa using congr_arg ((↑) : ℝ → ℂ) (congr_fun (spatialPart_massShellVec m p) 0)
  · change (massShellVec m p 2 : ℂ) = (p 1 : ℂ)
    simpa using congr_arg ((↑) : ℝ → ℂ) (congr_fun (spatialPart_massShellVec m p) 1)
  · change (massShellVec m p 3 : ℂ) = (p 2 : ℂ)
    simpa using congr_arg ((↑) : ℝ → ℂ) (congr_fun (spatialPart_massShellVec m p) 2)

/-- On the positive-energy mass shell, any four-momentum polynomial `P` decomposes as
`P(E_m(p), p) = P₀(p) + 2 E_m(p) Q₀(p)`. -/
theorem eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd (m : ℝ)
    (P : MvPolynomial (Fin 4) ℂ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P =
      MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyEven m P) +
        (2 * massShellEnergy m p : ℂ) *
          MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyOdd m P) := by
  set E : ℂ := (massShellEnergy m p : ℂ)
  set ev : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval (fun i ↦ (p i : ℂ))
  set q : Polynomial (MvPolynomial (Fin 3) ℂ) := MvPolynomial.finSuccEquiv ℂ 3 P
  rw [fin_cons_massShellVec, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_eq_sum,
    massShellPolyEven_def, massShellPolyOdd_def]
  change (q.map ev).sum (fun e a ↦ a * E ^ e) =
    ev (∑ k ∈ q.support, if Even k then q.coeff k * massShellSpatialQuad m ^ (k / 2) else 0) +
      (2 * E) * ev (MvPolynomial.C (2 : ℂ)⁻¹ *
        ∑ k ∈ q.support, if ¬ Even k then q.coeff k * massShellSpatialQuad m ^ (k / 2) else 0)
  simp only [map_mul, map_sum]
  rw [show ev (MvPolynomial.C (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ from MvPolynomial.eval_C _]
  have htwo : (2 * E) * ((2 : ℂ)⁻¹ * ∑ k ∈ q.support,
      ev (if ¬ Even k then q.coeff k * massShellSpatialQuad m ^ (k / 2) else 0)) =
      ∑ k ∈ q.support,
        E * ev (if ¬ Even k then q.coeff k * massShellSpatialQuad m ^ (k / 2) else 0) := by
    rw [← mul_assoc, show (2 * E) * (2 : ℂ)⁻¹ = E by ring, Finset.mul_sum]
  rw [htwo, ← Finset.sum_add_distrib, Polynomial.sum_def]
  rw [Finset.sum_subset (Polynomial.support_map_subset _ _)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_map]
    by_cases hk : Even k
    · rcases hk with ⟨r, rfl⟩
      have hev : Even (r + r) := ⟨r, rfl⟩
      have hdiv : (r + r) / 2 = r := by omega
      simp only [hev, ↓reduceIte, not_true_eq_false, map_zero, mul_zero, add_zero,
        map_mul, map_pow, hdiv]
      change ev (q.coeff (r + r)) * E ^ (r + r) =
        ev (q.coeff (r + r)) * (ev (massShellSpatialQuad m)) ^ r
      rw [show ev (massShellSpatialQuad m) = E ^ 2 from eval_massShellSpatialQuad m p,
        ← pow_mul, two_mul]
    · rcases Nat.not_even_iff_odd.mp hk with ⟨r, rfl⟩
      have hdiv : (2 * r + 1) / 2 = r := by omega
      simp only [hk, ↓reduceIte, not_false_eq_true, map_zero, zero_add, map_mul, map_pow, hdiv]
      change ev (q.coeff (2 * r + 1)) * E ^ (2 * r + 1) =
        E * (ev (q.coeff (2 * r + 1)) * (ev (massShellSpatialQuad m)) ^ r)
      rw [show ev (massShellSpatialQuad m) = E ^ 2 from eval_massShellSpatialQuad m p,
        ← pow_mul, pow_succ]
      ring
  · intro k _ hk
    rw [Polynomial.mem_support_iff, not_not] at hk
    simp [hk]

private theorem aeval_neg_monomial {n : ℕ} (s : Fin n →₀ ℕ) (a : ℂ) :
    MvPolynomial.aeval (fun i : Fin n ↦ (-MvPolynomial.X i : MvPolynomial (Fin n) ℂ))
        (MvPolynomial.monomial s a) =
      ((-1 : ℂ) ^ (∑ i : Fin n, s i)) • MvPolynomial.monomial s a := by
  rw [MvPolynomial.aeval_monomial]
  have h1 : ∀ i : Fin n, (-MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ (s i) =
      MvPolynomial.C ((-1 : ℂ) ^ (s i)) * MvPolynomial.X i ^ (s i) := fun i ↦ by
    rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  simp_rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp),
    Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.smul_eq_C_mul]
  ring

private theorem coeff_finSuccEquiv_aeval_neg (P : MvPolynomial (Fin 4) ℂ) (k : ℕ) :
    (MvPolynomial.finSuccEquiv ℂ 3
        (MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P)).coeff
          k =
      ((-1 : ℂ) ^ k) •
        MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
          ((MvPolynomial.finSuccEquiv ℂ 3 P).coeff k) := by
  induction P using MvPolynomial.induction_on' generalizing k with
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]
  | monomial s a =>
    have hcoeff_q : (MvPolynomial.finSuccEquiv ℂ 3 (MvPolynomial.monomial s a)).coeff k =
        if k = s 0 then MvPolynomial.monomial s.tail a else 0 := by
      ext m'
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_monomial]
      by_cases hks : k = s 0
      · subst hks
        simp only [↓reduceIte, MvPolynomial.coeff_monomial]
        have hiff : s = m'.cons (s 0) ↔ s.tail = m' :=
          ⟨fun h ↦ by rw [h, Finsupp.tail_cons], fun h ↦ by rw [← h, Finsupp.cons_tail]⟩
        by_cases hm : s.tail = m'
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hm) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
      · have hne : s ≠ m'.cons k := fun h ↦ hks (by rw [h, Finsupp.cons_zero])
        simp [hks, hne]
    rw [aeval_neg_monomial, map_smul, AddMonoidAlgebra.coeff_smul_apply, hcoeff_q]
    by_cases hks : k = s 0
    · subst hks
      simp only [↓reduceIte, aeval_neg_monomial, smul_smul]
      congr 1
      have hsum : ∑ μ : Fin 4, s μ = s 0 + ∑ i : Fin 3, s.tail i := by
        rw [Fin.sum_univ_succ]; rfl
      rw [hsum, pow_add]
    · simp [hks]

/-- If `P` has definite parity `ε` under `p ↦ -p`, then `massShellPolyEven m P` has the same
parity `ε`. -/
theorem parity_massShellPolyEven (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) (ε : ℂ)
    (hP : MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P =
      ε • P) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
        (massShellPolyEven m P) =
      ε • massShellPolyEven m P := by
  let φ3 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
  set q := MvPolynomial.finSuccEquiv ℂ 3 P
  rw [massShellPolyEven_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, map_mul, map_pow]
    change φ3 (q.coeff k) * φ3 (massShellSpatialQuad m) ^ (k / 2) =
      ε • (q.coeff k * massShellSpatialQuad m ^ (k / 2))
    rw [aeval_neg_massShellSpatialQuad m]
    have hc := coeff_finSuccEquiv_aeval_neg P k
    rw [hP, map_smul, AddMonoidAlgebra.coeff_smul_apply, hk.neg_one_pow, one_smul] at hc
    change ε • q.coeff k = φ3 (q.coeff k) at hc
    rw [← hc, smul_mul_assoc]
  · simp [hk]

/-- If `P` has definite parity `ε` under `p ↦ -p`, then `massShellPolyOdd m P` has the opposite
parity `-ε`. -/
theorem parity_massShellPolyOdd (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) (ε : ℂ)
    (hP : MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P =
      ε • P) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
        (massShellPolyOdd m P) =
      (-ε) • massShellPolyOdd m P := by
  let φ3 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
  set q := MvPolynomial.finSuccEquiv ℂ 3 P
  rw [massShellPolyOdd_def, map_mul, MvPolynomial.aeval_C,
    show (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) (2 : ℂ)⁻¹ = MvPolynomial.C (2 : ℂ)⁻¹ from rfl,
    map_sum, ← mul_smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : Even k
  · simp [hk]
  · simp only [hk, not_false_eq_true, ↓reduceIte, map_mul, map_pow]
    change φ3 (q.coeff k) * φ3 (massShellSpatialQuad m) ^ (k / 2) =
      (-ε) • (q.coeff k * massShellSpatialQuad m ^ (k / 2))
    rw [aeval_neg_massShellSpatialQuad m]
    have hc := coeff_finSuccEquiv_aeval_neg P k
    rw [hP, map_smul, AddMonoidAlgebra.coeff_smul_apply, (Nat.not_even_iff_odd.mp hk).neg_one_pow,
      neg_one_smul] at hc
    have hneg : φ3 (q.coeff k) = (-ε) • q.coeff k := by
      simpa [neg_smul] using (congr_arg (fun x ↦ -x) hc).symm
    rw [hneg, smul_mul_assoc]

private theorem eval_aeval_neg_fin3 (R : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun i ↦ ((-p) i : ℂ)) R =
      MvPolynomial.eval (fun i ↦ (p i : ℂ))
        (MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ)) R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, map_neg, MvPolynomial.eval_X,
      MvPolynomial.eval_X, Pi.neg_apply, Complex.ofReal_neg]

private theorem eval_smul_mvPoly {σ : Type*} (x : σ → ℂ) (c : ℂ) (R : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (c • R) = c * MvPolynomial.eval x R := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- On-shell energy is even under spatial momentum reflection `p ↦ -p`. -/
@[simp]
theorem massShellEnergy_neg (m : ℝ) (p : Fin 3 → ℝ) :
    massShellEnergy m (-p) = massShellEnergy m p := by
  simp [massShellEnergy_def, dotProduct, Fin.sum_univ_three]

/-- Under definite parity `ε` with `ε² = 1`, `P₀(p)` equals
`(P(E_m(p), p) + ε P(E_m(p), -p)) / 2`. -/
theorem eval_massShellPolyEven_eq (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) (ε : ℂ)
    (hε : ε ^ 2 = 1)
    (hP : MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P =
      ε • P)
    (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyEven m P) =
      (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P +
        ε * MvPolynomial.eval (fun μ ↦ (massShellVec m (-p) μ : ℂ)) P) / 2 := by
  have h1 := eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd m P p
  have h2 := eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd m P (-p)
  rw [massShellEnergy_neg] at h2
  have hp0 : MvPolynomial.eval (fun i ↦ ((-p) i : ℂ)) (massShellPolyEven m P) =
      ε * MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyEven m P) := by
    rw [eval_aeval_neg_fin3, parity_massShellPolyEven m P ε hP, eval_smul_mvPoly]
  have hq0 : MvPolynomial.eval (fun i ↦ ((-p) i : ℂ)) (massShellPolyOdd m P) =
      (-ε) * MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyOdd m P) := by
    rw [eval_aeval_neg_fin3, parity_massShellPolyOdd m P ε hP, eval_smul_mvPoly]
  rw [hp0, hq0] at h2
  rw [h1, h2]
  have hε2 : ε * ε = 1 := by linear_combination hε
  linear_combination -(MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyEven m P) / 2) * hε2 +
    (massShellEnergy m p : ℂ) * MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyOdd m P) * hε2

/-- Under definite parity `ε` with `ε² = 1`, `2 E_m(p) Q₀(p)` equals
`(P(E_m(p), p) - ε P(E_m(p), -p)) / 2`. -/
theorem two_mul_energy_mul_eval_massShellPolyOdd_eq (m : ℝ) (P : MvPolynomial (Fin 4) ℂ) (ε : ℂ)
    (hε : ε ^ 2 = 1)
    (hP : MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P =
      ε • P)
    (p : Fin 3 → ℝ) :
    (2 * massShellEnergy m p : ℂ) * MvPolynomial.eval (fun i ↦ (p i : ℂ)) (massShellPolyOdd m P) =
      (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P -
        ε * MvPolynomial.eval (fun μ ↦ (massShellVec m (-p) μ : ℂ)) P) / 2 := by
  have h1 := eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd m P p
  have h2 := eval_massShellPolyEven_eq m P ε hε hP p
  linear_combination -h1 - h2

/-- For an even-parity four-momentum polynomial `P` nonzero at the rest momentum `(m, 0, 0, 0)`,
the even mass-shell polynomial `massShellPolyEven m P` is nonzero. -/
theorem massShellPolyEven_ne_zero_of_even_rest_ne_zero {m : ℝ} (hm : 0 ≤ m)
    (P : MvPolynomial (Fin 4) ℂ)
    (hP : MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P =
      (1 : ℂ) • P)
    (hrest : MvPolynomial.eval (fun μ ↦ (restMomentum m μ : ℂ)) P ≠ 0) :
    massShellPolyEven m P ≠ 0 := by
  intro h0
  have hev := eval_massShellPolyEven_eq m P 1 (by norm_num) hP 0
  rw [h0, map_zero, neg_zero, massShellVec_zero hm] at hev
  apply hrest
  linear_combination -hev

/-- For an odd-parity four-momentum polynomial `P`, `massShellPolyEven m P` is nonzero whenever
`P(E_m(p), p) ≠ P(E_m(p), -p)` for some `p : Fin 3 → ℝ`. -/
theorem massShellPolyEven_ne_zero_of_odd_exists_ne (m : ℝ) (P : MvPolynomial (Fin 4) ℂ)
    (hP : MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P =
      (-1 : ℂ) • P)
    (p : Fin 3 → ℝ)
    (hne : MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P ≠
      MvPolynomial.eval (fun μ ↦ (massShellVec m (-p) μ : ℂ)) P) :
    massShellPolyEven m P ≠ 0 := by
  intro h0
  have hev := eval_massShellPolyEven_eq m P (-1) (by norm_num) hP p
  rw [h0, map_zero] at hev
  apply hne
  linear_combination -2 * hev

/-! ### 2. Equal-Time Commutator Distribution and Polynomial-Part Vanishing -/

/-- The positive-frequency equal-time momentum-space kernel `(2 E_m(p))⁻¹`. -/
def deltaPlusSymbol (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((2 * massShellEnergy m p)⁻¹ : ℝ)

/-- Definitional unfolding of `deltaPlusSymbol`. -/
theorem deltaPlusSymbol_def (m : ℝ) :
    deltaPlusSymbol m =
      fun p : EuclideanSpace ℝ (Fin 3) ↦ (((2 * massShellEnergy m p)⁻¹ : ℝ) : ℂ) := by
  rfl

@[simp]
theorem deltaPlusSymbol_apply (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    deltaPlusSymbol m p = (((2 * massShellEnergy m p)⁻¹ : ℝ) : ℂ) := by
  rfl

/-- The equal-time free-field (anti)commutator functional on Schwartz test functions
`φ ∈ 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)`:
`φ ↦ ∫ p, (α (2 E_m(p))⁻¹ P₀(p) + β Q₀(p)) (𝓕 φ)(p)`. -/
def equalTimeCommutatorDist (m : ℝ) (P₀ Q₀ : MvPolynomial (Fin 3) ℂ) (α β : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin 3),
    (α * deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ +
      β * MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀) * (𝓕 φ p)

/-- Definitional unfolding of `equalTimeCommutatorDist`. -/
theorem equalTimeCommutatorDist_def (m : ℝ) (P₀ Q₀ : MvPolynomial (Fin 3) ℂ) (α β : ℂ) :
    equalTimeCommutatorDist m P₀ Q₀ α β = fun φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ↦
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (α * deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ +
          β * MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀) * (𝓕 φ p) := by
  rfl

@[simp]
theorem equalTimeCommutatorDist_apply (m : ℝ) (P₀ Q₀ : MvPolynomial (Fin 3) ℂ) (α β : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    equalTimeCommutatorDist m P₀ Q₀ α β φ =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (α * deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ +
          β * MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀) * (𝓕 φ p) := by
  rfl

private theorem norm_coord_le (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ‖(p i : ℂ)‖ ≤ ‖p‖ := by
  rw [Complex.norm_real]
  exact PiLp.norm_apply_le p i

private theorem exists_bound_eval_mvPoly (Q : MvPolynomial (Fin 3) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q‖ ≤ C * (1 + ‖p‖) ^ Q.totalDegree := by
  refine ⟨∑ s ∈ Q.support, ‖Q.coeff s‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun p ↦ ?_⟩
  rw [MvPolynomial.eval_eq']
  calc ‖∑ s ∈ Q.support, Q.coeff s * ∏ i : Fin 3, (p i : ℂ) ^ s i‖
      ≤ ∑ s ∈ Q.support, ‖Q.coeff s * ∏ i : Fin 3, (p i : ℂ) ^ s i‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ Q.support, ‖Q.coeff s‖ * (1 + ‖p‖) ^ Q.totalDegree := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i : Fin 3, ‖(p i : ℂ) ^ s i‖
            = ∏ i : Fin 3, ‖(p i : ℂ)‖ ^ s i := by simp
          _ ≤ ∏ i : Fin 3, (1 + ‖p‖) ^ s i := by
              gcongr with i _
              linarith [norm_coord_le p i]
          _ = (1 + ‖p‖) ^ (∑ i : Fin 3, s i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ (1 + ‖p‖) ^ Q.totalDegree := by
              apply pow_le_pow_right₀ (by linarith [norm_nonneg p])
              have hle := MvPolynomial.le_totalDegree hs
              rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
    _ = (∑ s ∈ Q.support, ‖Q.coeff s‖) * (1 + ‖p‖) ^ Q.totalDegree := by rw [Finset.sum_mul]

private theorem continuous_eval_mvPoly (Q : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add f g hf hg =>
    have hadd : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (fun j ↦ (p j : ℂ)) f +
          MvPolynomial.eval (fun j ↦ (p j : ℂ)) g) := hf.add hg
    simpa [map_add] using hadd
  | mul_X f i hf =>
    have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p i : ℂ)) :=
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
    have hmul : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (fun j ↦ (p j : ℂ)) f * (p i : ℂ)) := hf.mul hcoord
    simpa [map_mul, MvPolynomial.eval_X] using hmul

private theorem integrable_one_add_norm_pow_mul_schwartz (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (d : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖p‖) ^ d * ‖g p‖) := by
  have h := SchwartzMap.integrable_pow_mul (volume : Measure (EuclideanSpace ℝ (Fin 3))) g
  have hsum : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (‖p‖ ^ k * ‖g p‖)) :=
    integrable_finsetSum _ fun k _ ↦ (h k).const_mul _
  refine hsum.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hbin : (1 + ‖p‖) ^ d = ∑ k ∈ Finset.range (d + 1), ‖p‖ ^ k * 1 ^ (d - k) * (d.choose k) := by
    rw [add_comm, add_pow]
  rw [hbin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem continuous_deltaPlusSymbol {m : ℝ} (hm : 0 < m) :
    Continuous (deltaPlusSymbol m) := by
  have hE : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ massShellEnergy m p) := by
    have hdot : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p : Fin 3 → ℝ) ⬝ᵥ p + m ^ 2) := by
      have : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p : Fin 3 → ℝ) ⬝ᵥ p + m ^ 2) =
          fun p ↦ (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2 := by
        funext p; simp [dotProduct, Fin.sum_univ_three, sq]
      rw [this]; fun_prop
    simpa [massShellEnergy_def] using hdot.sqrt
  have hne : ∀ p : EuclideanSpace ℝ (Fin 3), (2 * massShellEnergy m p) ≠ 0 := fun p ↦
    ne_of_gt (mul_pos two_pos (massShellEnergy_pos hm p))
  exact Complex.continuous_ofReal.comp ((continuous_const.mul hE).inv₀ hne)

private theorem norm_deltaPlusSymbol_le {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖deltaPlusSymbol m p‖ ≤ (2 * m)⁻¹ := by
  rw [deltaPlusSymbol_apply, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr (by positivity [massShellEnergy_pos hm p]))]
  exact inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_massShellEnergy hm.le p) two_pos.le)

private theorem integrable_deltaPlus_mul_mvPoly_mul_schwartz {m : ℝ} (hm : 0 < m)
    (P₀ : MvPolynomial (Fin 3) ℂ) (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ * g p) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_eval_mvPoly P₀
  refine ((integrable_one_add_norm_pow_mul_schwartz g P₀.totalDegree).const_mul
    ((2 * m)⁻¹ * C)).mono'
    (((continuous_deltaPlusSymbol hm).mul (continuous_eval_mvPoly P₀)).mul
      g.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, mul_assoc]
  calc ‖deltaPlusSymbol m p‖ * (‖MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀‖ * ‖g p‖)
      ≤ (2 * m)⁻¹ * (C * (1 + ‖p‖) ^ P₀.totalDegree * ‖g p‖) := by
        gcongr
        · exact norm_deltaPlusSymbol_le hm p
        · exact hbound p
    _ = (2 * m)⁻¹ * C * ((1 + ‖p‖) ^ P₀.totalDegree * ‖g p‖) := by ring

private theorem coord_mul_fourier_eq (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (i : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (p i : ℂ) * 𝓕 φ p =
      (2 * ↑π * I)⁻¹ * 𝓕 (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} φ) p := by
  have h := SchwartzMap.fourier_lineDerivOp_apply φ (EuclideanSpace.basisFun (Fin 3) ℝ i) p
  have hinner : ⟪p, EuclideanSpace.basisFun (Fin 3) ℝ i⟫ = p i := by
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
  rw [hinner, smul_eq_mul] at h
  have h2pi : (2 * ↑π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [h]; field_simp [h2pi]

private theorem exists_schwartz_monomial_mul_fourier (s : Fin 3 →₀ ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ⊆ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3),
        (∏ i : Fin 3, (p i : ℂ) ^ s i) * 𝓕 φ p = 𝓕 ψ p := by
  suffices hstep : ∀ (i : Fin 3) (n : ℕ) (ψ₀ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
      ∃ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        tsupport (ψ₁ : EuclideanSpace ℝ (Fin 3) → ℂ) ⊆
          tsupport (ψ₀ : EuclideanSpace ℝ (Fin 3) → ℂ) ∧
        ∀ p : EuclideanSpace ℝ (Fin 3), (p i : ℂ) ^ n * 𝓕 ψ₀ p = 𝓕 ψ₁ p by
    obtain ⟨ψ₁, hsub₁, heq₁⟩ := hstep 0 (s 0) φ
    obtain ⟨ψ₂, hsub₂, heq₂⟩ := hstep 1 (s 1) ψ₁
    obtain ⟨ψ₃, hsub₃, heq₃⟩ := hstep 2 (s 2) ψ₂
    refine ⟨ψ₃, hsub₃.trans (hsub₂.trans hsub₁), fun p ↦ ?_⟩
    rw [Fin.prod_univ_three]
    calc (p 0 : ℂ) ^ s 0 * (p 1 : ℂ) ^ s 1 * (p 2 : ℂ) ^ s 2 * 𝓕 φ p
        = (p 2 : ℂ) ^ s 2 * ((p 1 : ℂ) ^ s 1 * ((p 0 : ℂ) ^ s 0 * 𝓕 φ p)) := by ring
      _ = 𝓕 ψ₃ p := by rw [heq₁, heq₂, heq₃]
  intro i n
  induction n with
  | zero => exact fun ψ₀ ↦ ⟨ψ₀, subset_rfl, fun p ↦ by simp⟩
  | succ n ih =>
    intro ψ₀
    obtain ⟨ψ₁, hsub₁, heq₁⟩ := ih ψ₀
    let c : ℂ := (2 * ↑π * I)⁻¹
    let dψ₁ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} ψ₁
    let ψ₂ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := c • dψ₁
    refine ⟨ψ₂, ?_, fun p ↦ ?_⟩
    · change tsupport (fun x ↦ c • dψ₁ x) ⊆ _
      exact (tsupport_smul_subset_right (fun _ ↦ c) (dψ₁ : EuclideanSpace ℝ (Fin 3) → ℂ)).trans
        ((SchwartzMap.tsupport_lineDerivOp_subset _ ψ₁).trans hsub₁)
    · rw [pow_succ, mul_comm ((p i : ℂ) ^ n), mul_assoc, heq₁, coord_mul_fourier_eq]
      change c * 𝓕 dψ₁ p = (𝓕 (c • dψ₁ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))) p
      rw [FourierTransform.fourier_smul]; rfl

/-- The polynomial-multiplier term `Q₀(p)` produces derivatives of the Dirac delta supported at
the origin, and hence vanishes on every Schwartz test function with `0 ∉ tsupport φ`. -/
theorem equalTimeCommutatorDist_poly_part_eq_zero_of_zero_not_mem_tsupport
    (Q₀ : MvPolynomial (Fin 3) ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hφ : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3),
      MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ * (𝓕 φ p) = 0 := by
  have hexpand : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ * (𝓕 φ p)) =
      fun p ↦ ∑ s ∈ Q₀.support, Q₀.coeff s * ((∏ i : Fin 3, (p i : ℂ) ^ s i) * 𝓕 φ p) := by
    funext p
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexpand, integral_finsetSum]
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    obtain ⟨ψ, hsub, heq⟩ := exists_schwartz_monomial_mul_fourier s φ
    simp_rw [heq]
    rw [integral_const_mul]
    have hzero : ∫ p : EuclideanSpace ℝ (Fin 3), 𝓕 ψ p = 0 := by
      have hinv : 𝓕⁻ (𝓕 ψ) (0 : EuclideanSpace ℝ (Fin 3)) = ψ 0 := by
        rw [FourierTransform.fourierInv_fourier_eq]
      have h0 : 𝓕⁻ (𝓕 ψ) (0 : EuclideanSpace ℝ (Fin 3)) =
          ∫ p : EuclideanSpace ℝ (Fin 3), 𝓕 ψ p := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp
      rw [← h0, hinv]
      exact image_eq_zero_of_notMem_tsupport (fun hmem ↦ hφ (hsub hmem))
    rw [hzero, mul_zero]
  · intro s _
    obtain ⟨ψ, _, heq⟩ := exists_schwartz_monomial_mul_fourier s φ
    simp_rw [heq]
    exact (𝓕 ψ).integrable.const_mul _

/-- When `α = 0`, the equal-time commutator distribution vanishes on every Schwartz test function
whose support is disjoint from `{0}`. -/
theorem equalTimeCommutatorDist_eq_zero_of_alpha_eq_zero (m : ℝ)
    (P₀ Q₀ : MvPolynomial (Fin 3) ℂ) (β : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hφ : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ)) :
    equalTimeCommutatorDist m P₀ Q₀ 0 β φ = 0 := by
  rw [equalTimeCommutatorDist_apply]
  have : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (0 * deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ +
        β * MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀) * 𝓕 φ p) =
      fun p ↦ β * (MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ * 𝓕 φ p) := by
    funext p; ring
  rw [this, integral_const_mul,
    equalTimeCommutatorDist_poly_part_eq_zero_of_zero_not_mem_tsupport Q₀ φ hφ, mul_zero]

/-! ### 3. Converse via Paley–Wiener Analytic Continuation -/

private def originBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private def originBumpSchwartz : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (HasCompactSupport.comp_left originBump.hasCompactSupport Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp originBump.contDiff)

private def bumpMulSchwartz (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) originBumpSchwartz ψ

private theorem zero_notMem_tsupport_sub_bumpMul (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉
      tsupport ((ψ - bumpMulSchwartz ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
        EuclideanSpace ℝ (Fin 3) → ℂ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [originBump.eventuallyEq_one] with x hx
  have hx' : originBump x = 1 := hx
  change ψ x - (originBump x : ℂ) * ψ x = 0
  rw [hx', Complex.ofReal_one, one_mul, sub_self]

private theorem fourier_pairing_mul_eq_integral (f g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (p : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) p =
      ∫ q : EuclideanSpace ℝ (Fin 3), 𝓕 f (p - q) * 𝓕 g q := by
  have h1 : 𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g) := by
    have hinv : 𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g)) =
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g := by
      ext x
      rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourier_convolution,
        SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
        SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
      have hf : 𝓕 (𝓕 f) (-x) = f x := by
        rw [← SchwartzMap.fourierInv_apply_eq_fourier_neg, FourierTransform.fourierInv_fourier_eq]
      have hg : 𝓕 (𝓕 g) (-x) = g x := by
        rw [← SchwartzMap.fourierInv_apply_eq_fourier_neg, FourierTransform.fourierInv_fourier_eq]
      rw [hf, hg]
    rw [← hinv, FourierTransform.fourier_fourierInv_eq]
  rw [h1, SchwartzMap.convolution_apply]
  change ∫ q : EuclideanSpace ℝ (Fin 3), (𝓕 f) q * (𝓕 g) (p - q) = _
  have hflip := MeasureTheory.integral_sub_left_eq_self
    (fun q : EuclideanSpace ℝ (Fin 3) ↦ (𝓕 f) (p - q) * (𝓕 g) q) volume p
  refine Eq.trans ?_ hflip
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp [sub_sub_cancel]

private theorem integrable_one_add_norm_neg_four :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖p‖) ^ (-(4 : ℝ))) := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  exact integrable_one_add_norm hdim

private theorem deltaPlus_mul_eq_conv_fourier_bump {m : ℝ} (hm : 0 < m)
    (R : MvPolynomial (Fin 3) ℂ)
    (hvan : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      ∫ p : EuclideanSpace ℝ (Fin 3),
        deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R * 𝓕 φ p = 0)
    (q : EuclideanSpace ℝ (Fin 3)) :
    deltaPlusSymbol m q * MvPolynomial.eval (fun i ↦ (q i : ℂ)) R =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R) *
          𝓕 originBumpSchwartz (p - q) := by
  set u : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦
    deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R
  set v : EuclideanSpace ℝ (Fin 3) → ℂ := fun q' ↦
    ∫ p : EuclideanSpace ℝ (Fin 3), u p * 𝓕 originBumpSchwartz (p - q')
  have hu_cont : Continuous u := (continuous_deltaPlusSymbol hm).mul (continuous_eval_mvPoly R)
  obtain ⟨C, _, hRbound⟩ := exists_bound_eval_mvPoly R
  set d := R.totalDegree
  have hu_bound : ∀ p : EuclideanSpace ℝ (Fin 3), ‖u p‖ ≤ (2 * m)⁻¹ * C * (1 + ‖p‖) ^ d := by
    intro p
    change ‖deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R‖ ≤ _
    rw [norm_mul]
    calc ‖deltaPlusSymbol m p‖ * ‖MvPolynomial.eval (fun i ↦ (p i : ℂ)) R‖
        ≤ (2 * m)⁻¹ * (C * (1 + ‖p‖) ^ d) := by
          gcongr
          · exact norm_deltaPlusSymbol_le hm p
          · exact hRbound p
      _ = (2 * m)⁻¹ * C * (1 + ‖p‖) ^ d := by ring
  have hprod_int : ∀ g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      Integrable (Function.uncurry fun p q' : EuclideanSpace ℝ (Fin 3) ↦
        u p * (𝓕 originBumpSchwartz (p - q') * g q')) (volume.prod volume) := by
    intro g
    have hint1 := integrable_one_add_norm_pow_mul_schwartz (𝓕 originBumpSchwartz) d
    have hint2 := integrable_one_add_norm_pow_mul_schwartz g d
    have hconv_dom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ((2 * m)⁻¹ * C) *
          (((1 + ‖x.1 - x.2‖) ^ d * ‖𝓕 originBumpSchwartz (x.1 - x.2)‖) *
            ((1 + ‖x.2‖) ^ d * ‖g x.2‖))) (volume.prod volume) := by
      refine ((hint2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hint1).const_mul
        ((2 * m)⁻¹ * C)).congr (Filter.Eventually.of_forall fun ⟨p, q'⟩ ↦ ?_)
      simp [ContinuousLinearMap.mul_apply', mul_comm, mul_left_comm, mul_assoc]
    refine hconv_dom.mono'
      ((hu_cont.comp continuous_fst).mul
        (((𝓕 originBumpSchwartz).continuous.comp (continuous_fst.sub continuous_snd)).mul
          (g.continuous.comp continuous_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨p, q'⟩ ↦ ?_)
    have htri : 1 + ‖p‖ ≤ (1 + ‖p - q'‖) * (1 + ‖q'‖) := by
      have := norm_le_norm_sub_add p q'
      nlinarith [norm_nonneg (p - q'), norm_nonneg q']
    have hpow : (1 + ‖p‖) ^ d ≤ (1 + ‖p - q'‖) ^ d * (1 + ‖q'‖) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri d
    calc ‖u p * (𝓕 originBumpSchwartz (p - q') * g q')‖
        = ‖u p‖ * (‖𝓕 originBumpSchwartz (p - q')‖ * ‖g q'‖) := by
            simp only [norm_mul]
      _ ≤ ((2 * m)⁻¹ * C * (1 + ‖p‖) ^ d) * (‖𝓕 originBumpSchwartz (p - q')‖ * ‖g q'‖) := by
            gcongr; exact hu_bound p
      _ ≤ ((2 * m)⁻¹ * C * ((1 + ‖p - q'‖) ^ d * (1 + ‖q'‖) ^ d)) *
            (‖𝓕 originBumpSchwartz (p - q')‖ * ‖g q'‖) := by gcongr
      _ = (2 * m)⁻¹ * C * (((1 + ‖p - q'‖) ^ d * ‖𝓕 originBumpSchwartz (p - q')‖) *
            ((1 + ‖q'‖) ^ d * ‖g q'‖)) := by ring
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro q₀
    set S₀ := SchwartzMap.seminorm ℝ 0 0 (𝓕 originBumpSchwartz)
    set S₁ := SchwartzMap.seminorm ℝ (d + 4) 0 (𝓕 originBumpSchwartz)
    set K : ℝ := (2 * m)⁻¹ * C * (2 ^ (d + 4) * (S₀ + S₁) * (1 + (‖q₀‖ + 1)) ^ (d + 4))
    refine continuousAt_of_dominated (bound := fun p : EuclideanSpace ℝ (Fin 3) ↦
        K * (1 + ‖p‖) ^ (-(4 : ℝ))) ?_ ?_ (integrable_one_add_norm_neg_four.const_mul K) ?_
    · exact Filter.Eventually.of_forall fun q' ↦
        (hu_cont.mul ((𝓕 originBumpSchwartz).continuous.comp
          (continuous_id.sub continuous_const))).aestronglyMeasurable
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds q₀ zero_lt_one) fun q' hq' ↦
        Filter.Eventually.of_forall fun p ↦ ?_
      rw [norm_mul]
      have hq'_norm : ‖q'‖ ≤ ‖q₀‖ + 1 := by
        have := norm_sub_norm_le q' q₀; rw [Metric.mem_ball, dist_eq_norm] at hq'; linarith
      have hsub : 1 + ‖p‖ ≤ (1 + (‖q₀‖ + 1)) * (1 + ‖p - q'‖) := by
        have := norm_le_norm_sub_add p q'; nlinarith [norm_nonneg (p - q'), norm_nonneg q₀]
      have hsch0 : ‖𝓕 originBumpSchwartz (p - q')‖ ≤ S₀ := by
        simpa [S₀] using SchwartzMap.norm_le_seminorm ℝ (𝓕 originBumpSchwartz) (p - q')
      have hschk : ‖p - q'‖ ^ (d + 4) * ‖𝓕 originBumpSchwartz (p - q')‖ ≤ S₁ := by
        simpa [S₁] using SchwartzMap.le_seminorm ℝ (d + 4) 0 (𝓕 originBumpSchwartz) (p - q')
      have hdec : ‖𝓕 originBumpSchwartz (p - q')‖ ≤
          2 ^ (d + 4) * (S₀ + S₁) * (1 + ‖p - q'‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
        simpa using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := d + 4)
          (norm_nonneg (p - q')) (norm_nonneg _) hsch0 (by simpa using hschk)
      have hpos1 : 0 < 1 + ‖p‖ := by positivity
      have hpos2 : 0 < 1 + ‖p - q'‖ := by positivity
      have hinv : (1 + ‖p - q'‖) ^ (-((d + 4 : ℕ) : ℝ)) ≤
          (1 + (‖q₀‖ + 1)) ^ (d + 4) * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le, Real.rpow_natCast, Real.rpow_natCast,
          inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hpos1.le hsub (d + 4)
      have hrpow_mul : (1 + ‖p‖) ^ d * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ)) =
          (1 + ‖p‖) ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ‖p‖) d, ← Real.rpow_add hpos1]; congr 1; push_cast; ring
      calc ‖u p‖ * ‖𝓕 originBumpSchwartz (p - q')‖
          ≤ ((2 * m)⁻¹ * C * (1 + ‖p‖) ^ d) * (2 ^ (d + 4) * (S₀ + S₁) *
                ((1 + (‖q₀‖ + 1)) ^ (d + 4) * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ)))) := by
            gcongr
            · exact hu_bound p
            · exact hdec.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
        _ = K * ((1 + ‖p‖) ^ d * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ))) := by simp only [K]; ring
        _ = K * (1 + ‖p‖) ^ (-(4 : ℝ)) := by rw [hrpow_mul]
    · exact Filter.Eventually.of_forall fun p ↦ continuousAt_const.mul
        ((𝓕 originBumpSchwartz).continuous.continuousAt.comp
          (continuousAt_const.sub continuousAt_id))
  have heq_int : ∀ g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ), ∫ q', g q' * (u q' - v q') = 0 := by
    intro g
    set ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := 𝓕⁻ g
    have hg : 𝓕 ψ = g := FourierTransform.fourier_fourierInv_eq g
    have h1 : ∫ p, u p * 𝓕 (ψ - bumpMulSchwartz ψ) p = 0 :=
      hvan (ψ - bumpMulSchwartz ψ) (zero_notMem_tsupport_sub_bumpMul ψ)
    have hlin : ∫ p, u p * 𝓕 (ψ - bumpMulSchwartz ψ) p =
        (∫ p, u p * 𝓕 ψ p) - ∫ p, u p * 𝓕 (bumpMulSchwartz ψ) p := by
      have hsub_fn : (fun p ↦ u p * 𝓕 (ψ - bumpMulSchwartz ψ) p) =
          fun p ↦ u p * 𝓕 ψ p - u p * 𝓕 (bumpMulSchwartz ψ) p := by
        funext p
        rw [show 𝓕 (ψ - bumpMulSchwartz ψ) = 𝓕 ψ - 𝓕 (bumpMulSchwartz ψ) from
          map_sub (SchwartzMap.fourierTransformCLM ℂ) ψ (bumpMulSchwartz ψ)]
        change u p * (𝓕 ψ p - 𝓕 (bumpMulSchwartz ψ) p) = _; ring
      rw [hsub_fn, integral_sub
        (integrable_deltaPlus_mul_mvPoly_mul_schwartz hm R (𝓕 ψ))
        (integrable_deltaPlus_mul_mvPoly_mul_schwartz hm R (𝓕 (bumpMulSchwartz ψ)))]
    rw [hlin, sub_eq_zero, hg] at h1
    have hconv : ∫ p, u p * 𝓕 (bumpMulSchwartz ψ) p = ∫ q', v q' * g q' := by
      have hstep1 : ∀ p, u p * 𝓕 (bumpMulSchwartz ψ) p =
          ∫ q', u p * (𝓕 originBumpSchwartz (p - q') * g q') := fun p ↦ by
        rw [bumpMulSchwartz, fourier_pairing_mul_eq_integral, hg, integral_const_mul]
      simp_rw [hstep1]
      rw [integral_integral_swap (hprod_int g)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q' ↦ ?_)
      simp_rw [← mul_assoc]; rw [integral_mul_const]
    rw [hconv] at h1
    have hv_mul_int : Integrable (fun q' ↦ v q' * g q') := by
      refine ((hprod_int g).integral_prod_right).congr (Filter.Eventually.of_forall fun q' ↦ ?_)
      change ∫ p, u p * (𝓕 originBumpSchwartz (p - q') * g q') = v q' * g q'
      simp_rw [← mul_assoc]; rw [integral_mul_const]
    have hmul : (fun q' ↦ g q' * (u q' - v q')) = fun q' ↦ u q' * g q' - v q' * g q' := by
      funext q'; ring
    rw [hmul, integral_sub (integrable_deltaPlus_mul_mvPoly_mul_schwartz hm R g) hv_mul_int,
      h1, sub_self]
  have hae : ∀ᵐ q' ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), u q' - v q' = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hu_cont.sub hv_cont).locallyIntegrable fun g hg_cd hg_supp ↦ ?_
    let gC : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
      HasCompactSupport.toSchwartzMap
        (HasCompactSupport.comp_left hg_supp Complex.ofReal_zero)
        (Complex.ofRealCLM.contDiff.comp hg_cd)
    have hgC : ∀ x, gC x = (g x : ℂ) := fun _ ↦ rfl
    simpa only [Complex.real_smul, ← hgC] using heq_int gC
  exact sub_eq_zero.mp (congr_fun (Measure.eq_of_ae_eq hae (hu_cont.sub hv_cont) continuous_zero) q)

private def phaseCLM (a b : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (2 * ↑π * I * w) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))) +
  (2 * ↑π * I * (a : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))) +
  (2 * ↑π * I * (b : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3)))

private theorem phaseCLM_apply (a b : ℝ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    phaseCLM a b w x =
      2 * ↑π * I * ((x 0 : ℂ) * w + (x 1 : ℂ) * (a : ℂ) + (x 2 : ℂ) * (b : ℂ)) := by
  simp [phaseCLM]; ring

private theorem norm_phaseCLM_le (a b : ℝ) (w : ℂ) :
    ‖phaseCLM a b w‖ ≤ 2 * π * (‖w‖ + |a| + |b|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [phaseCLM_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc 2 * π * ‖(x 0 : ℂ) * w + (x 1 : ℂ) * (a : ℂ) + (x 2 : ℂ) * (b : ℂ)‖
      ≤ 2 * π * (‖(x 0 : ℂ) * w‖ + ‖(x 1 : ℂ) * (a : ℂ)‖ + ‖(x 2 : ℂ) * (b : ℂ)‖) := by
        gcongr
        calc ‖(x 0 : ℂ) * w + (x 1 : ℂ) * (a : ℂ) + (x 2 : ℂ) * (b : ℂ)‖
            ≤ ‖(x 0 : ℂ) * w + (x 1 : ℂ) * (a : ℂ)‖ + ‖(x 2 : ℂ) * (b : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖(x 0 : ℂ) * w‖ + ‖(x 1 : ℂ) * (a : ℂ)‖ + ‖(x 2 : ℂ) * (b : ℂ)‖ :=
              add_le_add_left (norm_add_le _ _) _
    _ ≤ 2 * π * (‖x‖ * ‖w‖ + ‖x‖ * |a| + ‖x‖ * |b|) := by
        gcongr
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_coord_le x 0) (norm_nonneg _)
        · rw [norm_mul]
          calc ‖(x 1 : ℂ)‖ * ‖(a : ℂ)‖ = ‖(x 1 : ℂ)‖ * |a| := by
                rw [Complex.norm_real a, Real.norm_eq_abs]
            _ ≤ ‖x‖ * |a| := mul_le_mul_of_nonneg_right (norm_coord_le x 1) (abs_nonneg _)
        · rw [norm_mul]
          calc ‖(x 2 : ℂ)‖ * ‖(b : ℂ)‖ = ‖(x 2 : ℂ)‖ * |b| := by
                rw [Complex.norm_real b, Real.norm_eq_abs]
            _ ≤ ‖x‖ * |b| := mul_le_mul_of_nonneg_right (norm_coord_le x 2) (abs_nonneg _)
    _ = 2 * π * (‖w‖ + |a| + |b|) * ‖x‖ := by ring

private theorem iteratedFDeriv_real_cexp_apply (k : ℕ) (z : ℂ) (v : Fin k → ℂ) :
    iteratedFDeriv ℝ k Complex.exp z v = (∏ i : Fin k, v i) * Complex.exp z := by
  induction k generalizing z with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      continuousMultilinearCurryLeftEquiv_symm_apply]
    set M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℂ) ℂ :=
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).restrictScalars ℝ
    have hfun : iteratedFDeriv ℝ k Complex.exp = fun ζ : ℂ ↦ Complex.exp ζ • M := by
      funext ζ; ext w
      rw [ih ζ w, smul_apply, smul_eq_mul, ContinuousMultilinearMap.coe_restrictScalars,
        ContinuousMultilinearMap.mkPiAlgebra_apply, mul_comm]
    rw [hfun]
    have hsmul_deriv : HasFDerivAt (fun ζ : ℂ ↦ Complex.exp ζ • M)
        (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ).smulRight M)
          z :=
      ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).smul_const M
    rw [hsmul_deriv.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_apply, M,
      ContinuousMultilinearMap.coe_restrictScalars,
      ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_succ, Fin.tail]
    ring

private theorem norm_iteratedFDeriv_real_cexp_le (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k Complex.exp z‖ ≤ Real.exp z.re := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.exp_nonneg _) fun v ↦ ?_
  rw [iteratedFDeriv_real_cexp_apply, norm_mul, norm_prod, Complex.norm_exp, mul_comm]

private theorem norm_iteratedFDeriv_exp_phase_le (a b : ℝ) (w : ℂ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (phaseCLM a b w y)) x‖ ≤
      Real.exp (4 * π * (‖w‖ + |a| + |b|)) * (2 * π * (‖w‖ + |a| + |b|)) ^ k := by
  have hcomp := (phaseCLM a b w).norm_iteratedFDeriv_comp_right_le
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞ω))).restrict_scalars ℝ) x (i := k) le_top
  calc ‖iteratedFDeriv ℝ k (Complex.exp ∘ phaseCLM a b w) x‖
      ≤ ‖iteratedFDeriv ℝ k Complex.exp (phaseCLM a b w x)‖ * ‖phaseCLM a b w‖ ^ k := hcomp
    _ ≤ Real.exp (phaseCLM a b w x).re * (2 * π * (‖w‖ + |a| + |b|)) ^ k := by
        gcongr
        · exact norm_iteratedFDeriv_real_cexp_le k (phaseCLM a b w x)
        · exact norm_phaseCLM_le a b w
    _ ≤ Real.exp (4 * π * (‖w‖ + |a| + |b|)) * (2 * π * (‖w‖ + |a| + |b|)) ^ k := by
        gcongr
        calc (phaseCLM a b w x).re ≤ ‖phaseCLM a b w x‖ := Complex.re_le_norm _
          _ ≤ ‖phaseCLM a b w‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * π * (‖w‖ + |a| + |b|)) * 2 := by gcongr; exact norm_phaseCLM_le a b w
          _ = 4 * π * (‖w‖ + |a| + |b|) := by ring

private def weightedBump (a b : ℝ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (phaseCLM a b w x) * originBumpSchwartz x

private def weightedBumpDeriv (a b : ℝ) (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (2 * ↑π * I * (x 0 : ℂ)) * weightedBump a b w x

private def paleyWienerKernel (a b : ℝ) (w : ℂ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  𝓕 (weightedBump a b w) p

private def paleyWienerKernelDeriv (a b : ℝ) (w : ℂ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  𝓕 (weightedBumpDeriv a b w) p

private theorem originBumpSchwartz_apply (x : EuclideanSpace ℝ (Fin 3)) :
    originBumpSchwartz x = (originBump x : ℂ) := rfl

private theorem originBumpSchwartz_eq_zero_of_two_le {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 2 ≤ ‖x‖) : originBumpSchwartz x = 0 := by
  have hdist : originBump.rOut ≤ dist x 0 := by
    simpa [originBump, dist_zero_right] using hx
  rw [originBumpSchwartz_apply, originBump.zero_of_le_dist hdist, Complex.ofReal_zero]

private theorem hasCompactSupport_originBumpSchwartz :
    HasCompactSupport (originBumpSchwartz : EuclideanSpace ℝ (Fin 3) → ℂ) := by
  have hfn : (originBumpSchwartz : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun x ↦ (originBump x : ℂ) := rfl
  rw [hfn]
  exact HasCompactSupport.comp_left originBump.hasCompactSupport Complex.ofReal_zero

private theorem contDiff_weightedBump (a b : ℝ) (z : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedBump a b z) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (phaseCLM a b z x)) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := ((⊤ : ℕ∞) : ℕ∞ω))).restrict_scalars ℝ).comp
      (phaseCLM a b z).contDiff
  exact h1.mul (originBumpSchwartz.smooth (⊤ : ℕ∞))

private theorem contDiff_weightedBumpDeriv (a b : ℝ) (z : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedBumpDeriv a b z) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (2 * ↑π * I) * (x 0 : ℂ)) :=
    contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  have heq : weightedBumpDeriv a b z =
      fun x ↦ ((2 * ↑π * I) * (x 0 : ℂ)) * weightedBump a b z x := by
    funext x; simp only [weightedBumpDeriv]
  rw [heq]
  exact hlin.mul (contDiff_weightedBump a b z)

private theorem paleyWienerKernel_ofReal (a b t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    paleyWienerKernel a b (t : ℂ) p =
      𝓕 originBumpSchwartz (p - WithLp.toLp 2 ![t, a, b]) := by
  rw [paleyWienerKernel, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * (Complex.exp (phaseCLM a b (t : ℂ) x) *
      originBumpSchwartz x) =
    Complex.exp (↑(-2 * π * ⟪x, p - WithLp.toLp 2 ![t, a, b]⟫) * I) * originBumpSchwartz x
  rw [phaseCLM_apply, ← mul_assoc, ← Complex.exp_add]
  congr 1; congr 1
  have hinner : ⟪x, p - WithLp.toLp 2 ![t, a, b]⟫ =
      ⟪x, p⟫ - (x 0 * t + x 1 * a + x 2 * b) := by
    rw [inner_sub_right]; congr 1; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  rw [hinner]; push_cast; ring

private theorem hasDerivAt_paleyWienerKernel (a b : ℝ) (w : ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun z ↦ paleyWienerKernel a b z p) (paleyWienerKernelDeriv a b w p) w := by
  have hball : Metric.ball w 1 ∈ 𝓝 w := Metric.ball_mem_nhds w zero_lt_one
  have hF_eq : ∀ z : ℂ, paleyWienerKernel a b z p =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * weightedBump a b z x := fun z ↦ by
    rw [paleyWienerKernel, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  have hF'_eq : paleyWienerKernelDeriv a b w p =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * weightedBumpDeriv a b w x := by
    rw [paleyWienerKernelDeriv, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  simp_rw [hF_eq, hF'_eq]
  set M : ℝ := 4 * π * Real.exp (4 * π * (‖w‖ + 1 + |a| + |b|))
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      M * ‖originBumpSchwartz x‖) := originBumpSchwartz.integrable.norm.const_mul M
  have hphase_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (↑(-2 * π * ⟪x, p⟫) * I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner (continuous_const : Continuous fun _ ↦ p)))).mul
      continuous_const)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x ↦ Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * weightedBump a b z x)
    (F' := fun z x ↦ Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * weightedBumpDeriv a b z x)
    hball ?_ ?_ ?_ ?_ hbound_int ?_).2
  · exact Filter.Eventually.of_forall fun z ↦
      (hphase_cont.mul (contDiff_weightedBump a b z).continuous).aestronglyMeasurable
  · have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * weightedBump a b w x) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * weightedBump a b w x) =
          (fun x ↦ (Complex.exp (↑(-2 * π * ⟪x, p⟫) * I) * Complex.exp (phaseCLM a b w x)) *
            originBumpSchwartz x) := by funext x; simp only [weightedBump]; ring
      rw [heq]; exact hasCompactSupport_originBumpSchwartz.mul_left
    exact (hphase_cont.mul (contDiff_weightedBump a b w).continuous).integrable_of_hasCompactSupport
      hsupp
  · exact (hphase_cont.mul (contDiff_weightedBumpDeriv a b w).continuous).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x z hz ↦ ?_
    by_cases hx : ‖x‖ < 2
    · have hz_norm : ‖z‖ ≤ ‖w‖ + 1 := by
        have := norm_sub_norm_le z w; rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
      rw [weightedBumpDeriv, weightedBump, norm_mul, norm_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_exp]
      have hx0 : ‖(x 0 : ℂ)‖ ≤ 2 := (norm_coord_le x 0).trans hx.le
      have hre : (phaseCLM a b z x).re ≤ 4 * π * (‖w‖ + 1 + |a| + |b|) := by
        calc (phaseCLM a b z x).re ≤ ‖phaseCLM a b z x‖ := Complex.re_le_norm _
          _ ≤ ‖phaseCLM a b z‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * π * (‖z‖ + |a| + |b|)) * 2 := by gcongr; exact norm_phaseCLM_le a b z
          _ ≤ (2 * π * (‖w‖ + 1 + |a| + |b|)) * 2 := by gcongr
          _ = 4 * π * (‖w‖ + 1 + |a| + |b|) := by ring
      calc 2 * π * ‖(x 0 : ℂ)‖ * (Real.exp (phaseCLM a b z x).re * ‖originBumpSchwartz x‖)
          ≤ 2 * π * 2 * (Real.exp (4 * π * (‖w‖ + 1 + |a| + |b|)) * ‖originBumpSchwartz x‖) := by
            gcongr
        _ = M * ‖originBumpSchwartz x‖ := by simp only [M]; ring
    · rw [weightedBumpDeriv, weightedBump, originBumpSchwartz_eq_zero_of_two_le (not_lt.mp hx)]
      simp [M]
  · refine Filter.Eventually.of_forall fun x z _ ↦ ?_
    have hlin : HasDerivAt (fun ζ : ℂ ↦ phaseCLM a b ζ x) (2 * ↑π * I * (x 0 : ℂ)) z := by
      have hfn : (fun ζ : ℂ ↦ phaseCLM a b ζ x) =
          fun ζ ↦ (2 * ↑π * I * (x 0 : ℂ)) * ζ +
            2 * ↑π * I * ((x 1 : ℂ) * (a : ℂ) + (x 2 : ℂ) * (b : ℂ)) := by
        funext ζ; rw [phaseCLM_apply]; ring
      rw [hfn]
      simpa using ((hasDerivAt_id z).const_mul (2 * ↑π * I * (x 0 : ℂ))).add_const
        (2 * ↑π * I * ((x 1 : ℂ) * (a : ℂ) + (x 2 : ℂ) * (b : ℂ)))
    have hmul := ((hlin.cexp).mul_const (originBumpSchwartz x)).const_mul
      (Complex.exp (↑(-2 * π * ⟪x, p⟫) * I))
    convert hmul using 1
    · funext ζ; rfl
    · simp only [weightedBumpDeriv, weightedBump]; ring

private def x0MulBumpFun (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (2 * ↑π * I * (x 0 : ℂ)) * originBumpSchwartz x

private def x0MulBumpSchwartz : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  HasCompactSupport.toSchwartzMap (f := x0MulBumpFun)
    (hasCompactSupport_originBumpSchwartz.mul_left)
    ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).mul
      (originBumpSchwartz.smooth (⊤ : ℕ∞)))

private theorem exists_uniform_integral_iteratedFDeriv_weightedBumpDeriv (a b : ℝ) (w : ℂ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball w 1,
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x‖ ≤ M := by
  set R : ℝ := ‖w‖ + 1 + |a| + |b|
  set A : ℝ := Real.exp (4 * π * R)
  set B : ℝ := 2 * π * R
  set C_bump : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * (A * B ^ i) *
      (∫ x : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ (n - i) x0MulBumpSchwartz x‖)
  refine ⟨C_bump, Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg (by positivity) _))) (integral_nonneg fun _ ↦ norm_nonneg _), fun z hz ↦ ?_⟩
  have hz_le : ‖z‖ + |a| + |b| ≤ R := by
    have := norm_sub_norm_le z w; rw [Metric.mem_ball, dist_eq_norm] at hz; dsimp only [R]; linarith
  have hfactor : weightedBumpDeriv a b z =
      fun x ↦ Complex.exp (phaseCLM a b z x) * x0MulBumpSchwartz x := by
    funext x
    change (2 * ↑π * I * (x 0 : ℂ)) * (Complex.exp (phaseCLM a b z x) * originBumpSchwartz x) =
      Complex.exp (phaseCLM a b z x) * ((2 * ↑π * I * (x 0 : ℂ)) * originBumpSchwartz x)
    ring
  have hle : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (A * B ^ i) * ‖iteratedFDeriv ℝ (n - i) x0MulBumpSchwartz x‖ := by
    intro x
    by_cases hx : ‖x‖ ≤ 2
    · rw [hfactor]
      have hmul := norm_iteratedFDeriv_mul_le (n := n) (N := ((⊤ : ℕ∞) : ℕ∞ω))
        (((Complex.contDiff_exp (𝕜 := ℂ) (n := ((⊤ : ℕ∞) : ℕ∞ω))).restrict_scalars ℝ).comp
          (phaseCLM a b z).contDiff)
        (x0MulBumpSchwartz.smooth (⊤ : ℕ∞)) x (mod_cast le_top)
      refine hmul.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hphase := norm_iteratedFDeriv_exp_phase_le a b z i x hx
      have hA : Real.exp (4 * π * (‖z‖ + |a| + |b|)) ≤ A := by
        dsimp only [A]; exact Real.exp_le_exp.mpr (by gcongr)
      have hB : 2 * π * (‖z‖ + |a| + |b|) ≤ B := by
        dsimp only [B]; gcongr
      have hAB : Real.exp (4 * π * (‖z‖ + |a| + |b|)) * (2 * π * (‖z‖ + |a| + |b|)) ^ i ≤
          A * B ^ i := by gcongr
      have hphase' : ‖iteratedFDeriv ℝ i (Complex.exp ∘ ⇑(phaseCLM a b z)) x‖ ≤
          A * B ^ i := hphase.trans hAB
      gcongr
    · have hgt : 2 < ‖x‖ := not_le.mp hx
      have hzero_ev : weightedBumpDeriv a b z =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        simp only [weightedBumpDeriv, weightedBump, Pi.zero_apply,
          originBumpSchwartz_eq_zero_of_two_le hy.le, mul_zero]
      have hder_zero : iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x = 0 := by
        have h := hzero_ev.iteratedFDeriv ℝ n
        rw [h.self_of_nhds, iteratedFDeriv_zero]; rfl
      rw [hder_zero, norm_zero]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by positivity) _))) (norm_nonneg _)
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x‖) := by
    have hsupp : HasCompactSupport (weightedBumpDeriv a b z) := by
      have heq : weightedBumpDeriv a b z =
          fun x ↦ ((2 * ↑π * I * (x 0 : ℂ)) * Complex.exp (phaseCLM a b z x)) *
            originBumpSchwartz x := by funext x; simp only [weightedBumpDeriv, weightedBump]; ring
      rw [heq]; exact hasCompactSupport_originBumpSchwartz.mul_left
    have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x‖) :=
      ((contDiff_weightedBumpDeriv a b z).continuous_iteratedFDeriv (mod_cast le_top)).norm
    exact hcont.integrable_of_hasCompactSupport ((hsupp.iteratedFDeriv n).norm)
  have hint_rhs : ∀ i ∈ Finset.range (n + 1),
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (n.choose i : ℝ) * (A * B ^ i) * ‖iteratedFDeriv ℝ (n - i) x0MulBumpSchwartz x‖) := by
    intro i _
    have h0 := SchwartzMap.integrable_pow_mul_iteratedFDeriv
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) x0MulBumpSchwartz 0 (n - i)
    simpa using h0.const_mul ((n.choose i : ℝ) * (A * B ^ i))
  calc ∫ x, ‖iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x‖
      ≤ ∫ x, ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (A * B ^ i) * ‖iteratedFDeriv ℝ (n - i) x0MulBumpSchwartz x‖ :=
        integral_mono hint_lhs (integrable_finsetSum _ hint_rhs) hle
    _ = ∑ i ∈ Finset.range (n + 1),
          ∫ x, (n.choose i : ℝ) * (A * B ^ i) * ‖iteratedFDeriv ℝ (n - i) x0MulBumpSchwartz x‖ :=
        integral_finsetSum _ hint_rhs
    _ = C_bump := Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

private theorem exists_paleyWienerKernelDeriv_bound (a b : ℝ) (w : ℂ) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Metric.ball w 1, ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖paleyWienerKernelDeriv a b z p‖ ≤ K * (1 + ‖p‖) ^ (-(N : ℝ)) := by
  have hex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball w 1,
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ j (weightedBumpDeriv a b z) x‖ ≤ M :=
    fun j ↦ exists_uniform_integral_iteratedFDeriv_weightedBumpDeriv a b w j
  choose M hM_nn hM using hex
  set S : ℝ := ∑ j ∈ Finset.range (N + 1), M j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hM_nn j
  have hM0_nn : 0 ≤ M 0 := hM_nn 0
  refine ⟨2 ^ N * (M 0 + 2 ^ N * S), by positivity, fun z hz p ↦ ?_⟩
  have hsupp : HasCompactSupport (weightedBumpDeriv a b z) := by
    have heq : weightedBumpDeriv a b z =
        fun x ↦ ((2 * ↑π * I * (x 0 : ℂ)) * Complex.exp (phaseCLM a b z x)) *
          originBumpSchwartz x := by funext x; simp only [weightedBumpDeriv, weightedBump]; ring
    rw [heq]; exact hasCompactSupport_originBumpSchwartz.mul_left
  have hcd := contDiff_weightedBumpDeriv a b z
  have hint : ∀ k n : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (weightedBumpDeriv a b z) x‖) := fun k n ↦
    ((continuous_norm.pow k).mul
      ((hcd.continuous_iteratedFDeriv (mod_cast le_top)).norm)).integrable_of_hasCompactSupport
      ((hsupp.iteratedFDeriv n).norm.mul_left)
  have h0 : ‖paleyWienerKernelDeriv a b z p‖ ≤ M 0 := by
    refine (Real.norm_fourier_le_integral_norm (weightedBumpDeriv a b z) p).trans ?_
    simpa [norm_iteratedFDeriv_zero] using hM 0 z hz
  have hN_raw := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (0 : ℕ∞)) (N := (⊤ : ℕ∞))
    hcd (fun k n _ _ ↦ hint k n) (k := 0) (n := N) le_rfl (mod_cast le_top) p
  have hN : ‖p‖ ^ N * ‖paleyWienerKernelDeriv a b z p‖ ≤ 2 ^ N * S := by
    have hsimp : ‖iteratedFDeriv ℝ 0 (𝓕 (weightedBumpDeriv a b z)) p‖ =
        ‖paleyWienerKernelDeriv a b z p‖ := norm_iteratedFDeriv_zero
    rw [hsimp] at hN_raw
    have hsum_eq : (∑ x ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
        ∫ v : EuclideanSpace ℝ (Fin 3),
          ‖v‖ ^ x.1 * ‖iteratedFDeriv ℝ x.2 (weightedBumpDeriv a b z) v‖) ≤ S := by
      rw [Finset.sum_product]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      exact Finset.sum_le_sum fun j _ ↦ hM j z hz
    have hN' : ‖p‖ ^ N * ‖paleyWienerKernelDeriv a b z p‖ ≤
        2 ^ N * ∑ x ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
          ∫ v : EuclideanSpace ℝ (Fin 3),
            ‖v‖ ^ x.1 * ‖iteratedFDeriv ℝ x.2 (weightedBumpDeriv a b z) v‖ := by
      simpa using hN_raw
    exact hN'.trans (mul_le_mul_of_nonneg_left hsum_eq (by positivity))
  simpa using pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
    (norm_nonneg p) (norm_nonneg _) h0 (by simpa using hN)

private theorem exists_entire_extension_on_line {m : ℝ} (hm : 0 < m)
    (R : MvPolynomial (Fin 3) ℂ)
    (hvan : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      ∫ p : EuclideanSpace ℝ (Fin 3),
        deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R * 𝓕 φ p = 0)
    (a b : ℝ) :
    ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ ∀ t : ℝ,
      U (t : ℂ) = deltaPlusSymbol m (WithLp.toLp 2 ![t, a, b]) *
        MvPolynomial.eval (fun i ↦ (![t, a, b] i : ℂ)) R := by
  set u : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦
    deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R
  set U : ℂ → ℂ := fun w ↦ ∫ p : EuclideanSpace ℝ (Fin 3), u p * paleyWienerKernel a b w p
  refine ⟨U, ?_, ?_⟩
  · intro w
    obtain ⟨C, _, hRbound⟩ := exists_bound_eval_mvPoly R
    set d := R.totalDegree
    obtain ⟨K, _, hKbound⟩ := exists_paleyWienerKernelDeriv_bound a b w (d + 4)
    have hball : Metric.ball w 1 ∈ 𝓝 w := Metric.ball_mem_nhds w zero_lt_one
    have hu_cont : Continuous u := (continuous_deltaPlusSymbol hm).mul (continuous_eval_mvPoly R)
    have hbd_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * m)⁻¹ * C * K) * (1 + ‖p‖) ^ (-(4 : ℝ))) :=
      integrable_one_add_norm_neg_four.const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
      (F := fun z p ↦ u p * paleyWienerKernel a b z p)
      (F' := fun z p ↦ u p * paleyWienerKernelDeriv a b z p)
      ?_ ?_ ?_ ?_ hbd_int ?_).2.differentiableAt
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      have hsupp : HasCompactSupport (weightedBump a b z) := by
        have heq : weightedBump a b z =
            fun x ↦ Complex.exp (phaseCLM a b z x) * originBumpSchwartz x := rfl
        rw [heq]; exact hasCompactSupport_originBumpSchwartz.mul_left
      exact (hu_cont.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner ((contDiff_weightedBump a b z).continuous.integrable_of_hasCompactSupport
          hsupp))).aestronglyMeasurable
    · have hsupp : HasCompactSupport (weightedBump a b w) := by
        have heq : weightedBump a b w =
            fun x ↦ Complex.exp (phaseCLM a b w x) * originBumpSchwartz x := rfl
        rw [heq]; exact hasCompactSupport_originBumpSchwartz.mul_left
      let wbS : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
        HasCompactSupport.toSchwartzMap hsupp (contDiff_weightedBump a b w)
      exact integrable_deltaPlus_mul_mvPoly_mul_schwartz hm R (𝓕 wbS)
    · have hsupp : HasCompactSupport (weightedBumpDeriv a b w) := by
        have heq : weightedBumpDeriv a b w =
            fun x ↦ ((2 * ↑π * I * (x 0 : ℂ)) * Complex.exp (phaseCLM a b w x)) *
              originBumpSchwartz x := by funext x; simp only [weightedBumpDeriv, weightedBump]; ring
        rw [heq]; exact hasCompactSupport_originBumpSchwartz.mul_left
      have hint' : Integrable (weightedBumpDeriv a b w) :=
        (contDiff_weightedBumpDeriv a b w).continuous.integrable_of_hasCompactSupport hsupp
      exact (hu_cont.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hint')).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p z hz ↦ ?_
      rw [norm_mul]
      have hpos : 0 < 1 + ‖p‖ := by positivity
      have hrpow_mul : (1 + ‖p‖) ^ d * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ)) =
          (1 + ‖p‖) ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ‖p‖) d, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      have hu_p : ‖u p‖ ≤ (2 * m)⁻¹ * C * (1 + ‖p‖) ^ d := by
        change ‖deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R‖ ≤ _
        rw [norm_mul]
        calc ‖deltaPlusSymbol m p‖ * ‖MvPolynomial.eval (fun i ↦ (p i : ℂ)) R‖
            ≤ (2 * m)⁻¹ * (C * (1 + ‖p‖) ^ d) := by
              gcongr
              · exact norm_deltaPlusSymbol_le hm p
              · exact hRbound p
          _ = (2 * m)⁻¹ * C * (1 + ‖p‖) ^ d := by ring
      calc ‖u p‖ * ‖paleyWienerKernelDeriv a b z p‖
          ≤ ((2 * m)⁻¹ * C * (1 + ‖p‖) ^ d) * (K * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ))) := by
            gcongr; exact hKbound z hz p
        _ = (2 * m)⁻¹ * C * K * ((1 + ‖p‖) ^ d * (1 + ‖p‖) ^ (-((d + 4 : ℕ) : ℝ))) := by ring
        _ = (2 * m)⁻¹ * C * K * (1 + ‖p‖) ^ (-(4 : ℝ)) := by rw [hrpow_mul]
    · exact Filter.Eventually.of_forall fun p z _ ↦
        (hasDerivAt_paleyWienerKernel a b z p).const_mul (u p)
  · intro t
    have hconv := deltaPlus_mul_eq_conv_fourier_bump hm R hvan (WithLp.toLp 2 ![t, a, b])
    rw [show U (t : ℂ) = ∫ p, u p * paleyWienerKernel a b (t : ℂ) p from rfl]
    simp_rw [paleyWienerKernel_ofReal]
    rw [← hconv]

private theorem exists_real_slice_ne_zero (R : MvPolynomial (Fin 3) ℂ) (hR : R ≠ 0) :
    ∃ a b : ℝ,
      (Polynomial.map (MvPolynomial.eval (fun i : Fin 2 ↦ (![a, b] i : ℂ)))
        (MvPolynomial.finSuccEquiv ℂ 2 R)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hR
  refine MvPolynomial.funext_set (s := fun _ : Fin 3 ↦ Set.range ((↑) : ℝ → ℂ))
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx ↦ ?_
  rw [map_zero]
  obtain ⟨t, ht⟩ := hx 0 trivial
  obtain ⟨a, ha⟩ := hx 1 trivial
  obtain ⟨b, hb⟩ := hx 2 trivial
  have hx_eq : x = Fin.cons (t : ℂ) (fun i : Fin 2 ↦ (![a, b] i : ℂ)) := by
    funext μ; fin_cases μ
    · exact ht.symm
    · exact ha.symm
    · exact hb.symm
  rw [hx_eq, MvPolynomial.eval_eq_eval_mv_eval', h a b, Polynomial.eval_zero]

private theorem not_entire_sq_mul_quad_eq_poly_sq {c : ℝ} (hc : 0 < c) (r : Polynomial ℂ)
    (hr : r ≠ 0) (U : ℂ → ℂ) (hU : Differentiable ℂ U)
    (heq : ∀ w : ℂ, 4 * (w ^ 2 + (c : ℂ) ^ 2) * U w ^ 2 = r.eval w ^ 2) : False := by
  set w₀ : ℂ := I * (c : ℂ)
  have hU_an : AnalyticAt ℂ U w₀ := hU.analyticAt w₀
  have hU_ne_top : analyticOrderAt U w₀ ≠ ⊤ := by
    intro htop
    have hU0 : U = 0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w₀
      (fun z ↦ hU.analyticAt z)).mp htop
    exact hr (Polynomial.funext fun w ↦ by
      have hw := heq w; rw [hU0] at hw; simpa using hw.symm)
  have hlin1 : AnalyticAt ℂ (fun w : ℂ ↦ w - w₀) w₀ := analyticAt_id.sub analyticAt_const
  have hlin2 : AnalyticAt ℂ (fun w : ℂ ↦ w + w₀) w₀ := analyticAt_id.add analyticAt_const
  have hquad_eq : (fun w : ℂ ↦ 4 * (w ^ 2 + (c : ℂ) ^ 2) * U w ^ 2) =
      (fun _ : ℂ ↦ (4 : ℂ)) * ((fun w : ℂ ↦ w - w₀) * ((fun w : ℂ ↦ w + w₀) * U ^ 2)) := by
    funext w; simp only [Pi.mul_apply, Pi.pow_apply, w₀]; ring_nf; simp [Complex.I_sq]
  have hord_eq : analyticOrderAt (fun w : ℂ ↦ 4 * (w ^ 2 + (c : ℂ) ^ 2) * U w ^ 2) w₀ =
      analyticOrderAt ((fun w : ℂ ↦ r.eval w) ^ 2) w₀ := by
    congr 1; funext w; exact heq w
  rw [hquad_eq] at hord_eq
  have h4_ord : analyticOrderAt (fun _ : ℂ ↦ (4 : ℂ)) w₀ = 0 :=
    analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num)
  have hplus_ord : analyticOrderAt (fun w : ℂ ↦ w + w₀) w₀ = 0 :=
    hlin2.analyticOrderAt_eq_zero.mpr (by
      rw [show w₀ + w₀ = 2 * I * (c : ℂ) by simp only [w₀]; ring]
      simp [Complex.I_ne_zero, hc.ne'])
  rw [analyticOrderAt_mul analyticAt_const (hlin1.mul (hlin2.mul (hU_an.pow 2))),
    analyticOrderAt_mul hlin1 (hlin2.mul (hU_an.pow 2)),
    analyticOrderAt_mul hlin2 (hU_an.pow 2),
    h4_ord, analyticOrderAt_id_sub_const_self, hplus_ord, analyticOrderAt_pow hU_an 2,
    analyticOrderAt_pow (r.differentiable.analyticAt w₀) 2,
    Polynomial.analyticOrderAt_eval hr w₀, ← Nat.cast_analyticOrderNatAt hU_ne_top] at hord_eq
  simp only [zero_add, nsmul_eq_mul, Nat.cast_ofNat] at hord_eq
  norm_cast at hord_eq
  omega

/-- If `m > 0` and the equal-time commutator distribution vanishes on all Schwartz test functions
supported away from `{0}`, then `α • P₀ = 0`. -/
theorem alpha_mul_polyEven_eq_zero_of_equalTimeCommutatorDist_eq_zero {m : ℝ} (hm : 0 < m)
    (P₀ Q₀ : MvPolynomial (Fin 3) ℂ) (α β : ℂ)
    (hvan : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      equalTimeCommutatorDist m P₀ Q₀ α β φ = 0) :
    α • P₀ = 0 := by
  by_contra hRne
  set R : MvPolynomial (Fin 3) ℂ := α • P₀
  have hvanR : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      ∫ p : EuclideanSpace ℝ (Fin 3),
        deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R * 𝓕 φ p = 0 := by
    intro φ hφ
    have h0 := hvan φ hφ
    rw [equalTimeCommutatorDist_apply] at h0
    have hsplit : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (α * deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) P₀ +
          β * MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀) * 𝓕 φ p) =
        fun p ↦ deltaPlusSymbol m p * MvPolynomial.eval (fun i ↦ (p i : ℂ)) R * 𝓕 φ p +
          β * (MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ * 𝓕 φ p) := by
      funext p; simp only [R, eval_smul_mvPoly]; ring
    rw [hsplit, integral_add (integrable_deltaPlus_mul_mvPoly_mul_schwartz hm R (𝓕 φ))] at h0
    · rw [integral_const_mul,
        equalTimeCommutatorDist_poly_part_eq_zero_of_zero_not_mem_tsupport Q₀ φ hφ,
        mul_zero, add_zero] at h0
      exact h0
    · obtain ⟨C, _, hbound⟩ := exists_bound_eval_mvPoly Q₀
      have hQint : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ * 𝓕 φ p) := by
        refine ((integrable_one_add_norm_pow_mul_schwartz (𝓕 φ) Q₀.totalDegree).const_mul
          C).mono' ((continuous_eval_mvPoly Q₀).mul (𝓕 φ).continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ ?_)
        change ‖MvPolynomial.eval (fun i ↦ (p i : ℂ)) Q₀ * 𝓕 φ p‖ ≤ _
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)
      exact hQint.const_mul β
  obtain ⟨a, b, hr_ne⟩ := exists_real_slice_ne_zero R hRne
  set r : Polynomial ℂ :=
    Polynomial.map (MvPolynomial.eval (fun i : Fin 2 ↦ (![a, b] i : ℂ)))
      (MvPolynomial.finSuccEquiv ℂ 2 R)
  obtain ⟨U, hU_diff, hU_real⟩ := exists_entire_extension_on_line hm R hvanR a b
  set c : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + m ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : (c : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2 + m ^ 2)
  set F : ℂ → ℂ := fun w ↦ 4 * (w ^ 2 + (c : ℂ) ^ 2) * U w ^ 2 - r.eval w ^ 2
  have hF_diff : Differentiable ℂ F :=
    (((differentiable_const 4).mul ((differentiable_id.pow 2).add (differentiable_const _))).mul
      (hU_diff.pow 2)).sub (r.differentiable.pow 2)
  have hF_real : ∀ t : ℝ, F (t : ℂ) = 0 := by
    intro t
    dsimp only [F]
    rw [hU_real t]
    have hE_pos : 0 < massShellEnergy m ![t, a, b] := massShellEnergy_pos hm ![t, a, b]
    have hE_sq : (massShellEnergy m ![t, a, b] : ℂ) ^ 2 = (t : ℂ) ^ 2 + (c : ℂ) ^ 2 := by
      have h1 : (massShellEnergy m ![t, a, b]) ^ 2 = t ^ 2 + a ^ 2 + b ^ 2 + m ^ 2 := by
        rw [massShellEnergy_sq]; simp [dotProduct, Fin.sum_univ_three, sq]
      have h2 : (massShellEnergy m ![t, a, b] : ℂ) ^ 2 =
          (t : ℂ) ^ 2 + (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (m : ℂ) ^ 2 := by exact_mod_cast h1
      rw [h2, hc_sq]; ring
    have hr_eval : r.eval (t : ℂ) = MvPolynomial.eval (fun i ↦ (![t, a, b] i : ℂ)) R := by
      have hcons : (fun i : Fin 3 ↦ (![t, a, b] i : ℂ)) =
          Fin.cons (t : ℂ) (fun i : Fin 2 ↦ (![a, b] i : ℂ)) := by
        funext i; fin_cases i <;> rfl
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
    rw [hr_eval, deltaPlusSymbol_apply]
    have hE_ne : (massShellEnergy m ![t, a, b] : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hE_pos.ne'
    push_cast; rw [← hE_sq]; field_simp [hE_ne]; ring
  have hF_zero : ∀ w : ℂ, F w = 0 := by
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
      rw [Filter.frequently_iff]
      intro s hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
      refine ⟨((ε / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, hF_real (ε / 2)⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith
      · simp [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; linarith
    exact fun w ↦ AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (hF_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
      (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ w)
  exact not_entire_sq_mul_quad_eq_poly_sq hc r hr_ne U hU_diff fun w ↦ sub_eq_zero.mp (hF_zero w)

/-- Characterization of equal-time microscopic causality off the origin (`m > 0`, `P₀ ≠ 0`):
the equal-time commutator distribution vanishes on every Schwartz test function supported away
from `0` if and only if `α = 0`. -/
theorem equalTimeCommutatorDist_iff {m : ℝ} (hm : 0 < m)
    (P₀ Q₀ : MvPolynomial (Fin 3) ℂ) (hP₀ : P₀ ≠ 0) (α β : ℂ) :
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      equalTimeCommutatorDist m P₀ Q₀ α β φ = 0) ↔ α = 0 := by
  constructor
  · intro hvan
    have h0 := alpha_mul_polyEven_eq_zero_of_equalTimeCommutatorDist_eq_zero hm P₀ Q₀ α β hvan
    exact (smul_eq_zero.mp h0).resolve_right hP₀
  · rintro rfl φ hφ
    exact equalTimeCommutatorDist_eq_zero_of_alpha_eq_zero m P₀ Q₀ β φ hφ

end Papers.arxiv_2304_11394
