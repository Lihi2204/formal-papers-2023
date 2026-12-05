module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import Papers.arxiv_2305_19727.Carriers

/-!
# Unbalanced Low-Rank Optimal Transport: Generalized KL Divergence and Dual Objectives

This module formalizes the generalized Kullback–Leibler divergence primitives, Legendre–Fenchel
conjugate of the KL marginal penalty, proximal KL barycenter primal/dual objectives, and
symmetrized KL stopping criterion for *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`), bridging to `InformationTheory.klFun`, `Matrix.relEntropy`,
`InformationTheory.klDiv`, and `TauCeti.fenchelConjugate`.

## Source correspondence

- `sections/contrib.tex`:
  - Marginal KL penalty $F_{\tau, z}$, convex conjugate $F_{\tau, z}^*$, proximal KL barycenter
    primal/dual objectives `\label{eq-barycenter-ulot}`, and
    stopping criterion $\Delta(\bm{\zeta}, \tilde{\bm{\zeta}}, \gamma)$ (lines 27–52, 93–95):
    `klPenalty`, `klPenaltyConj`, `marginalPenalty`, `barycenterPrimalObj`, `barycenterDualObj`,
    `stoppingCriterion`.
- `sections/appendix.tex`:
  - Generalized KL divergence (line 192): `klAtom`, `klDivVec`, `klDivMat`, `klDivTuple`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set MeasureTheory InformationTheory
open scoped BigOperators Matrix ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### Generalized Kullback–Leibler Divergence, Fenchel Conjugate, and Primal/Dual Objectives -/

section KullbackLeibler

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Scalar generalized Kullback–Leibler divergence integrand `p log(p / q) + q - p`. -/
def klAtom (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + q - p

theorem klAtom_def (p q : ℝ) : klAtom p q = p * Real.log (p / q) + q - p := (rfl)

@[simp, grind =]
theorem klAtom_zero_left (q : ℝ) : klAtom 0 q = q := by
  simp [klAtom]

@[simp, grind =]
theorem klAtom_self {q : ℝ} (hq : 0 < q) : klAtom q q = 0 := by
  simp [klAtom, div_self hq.ne']

/-- Bridge to Mathlib's `InformationTheory.klFun`: for `q ≠ 0`, `klAtom p q = q * klFun (p / q)`. -/
theorem klAtom_eq_mul_klFun (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    klAtom p q = q * InformationTheory.klFun (p / q) := by
  rw [klAtom_def, InformationTheory.klFun_apply]
  field_simp [hq]

/-- For `p, q > 0`, `klAtom p q = p * log p - p * log q + q - p`. -/
theorem klAtom_eq_mul_log_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    klAtom p q = p * Real.log p - p * Real.log q + q - p := by
  rw [klAtom_def, Real.log_div hp.ne' hq.ne']
  ring

/-- Exponential tilting formula for `klAtom` under multiplicative scaling by `exp (-γ * d)`. -/
theorem klAtom_mul_exp_neg_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (γ d : ℝ) :
    klAtom p (q * Real.exp (-γ * d)) =
      klAtom p q + γ * (d * p) + (q * Real.exp (-γ * d) - q) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [klAtom_zero_left]
  · have hqexp : 0 < q * Real.exp (-γ * d) := mul_pos hq (Real.exp_pos _)
    rw [klAtom_eq_mul_log_sub hp' hqexp, klAtom_eq_mul_log_sub hp' hq,
      Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- Nonnegativity of `klAtom p q` for `p ≥ 0` and `q > 0` via `InformationTheory.klFun_nonneg`. -/
theorem klAtom_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ klAtom p q := by
  rw [klAtom_eq_mul_klFun p hq.ne']
  exact mul_nonneg hq.le (InformationTheory.klFun_nonneg (div_nonneg hp hq.le))

/-- `klAtom p q = 0` for `p ≥ 0` and `q > 0` iff `p = q` via `klFun_eq_zero_iff`. -/
theorem klAtom_eq_zero_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    klAtom p q = 0 ↔ p = q := by
  rw [klAtom_eq_mul_klFun p hq.ne', mul_eq_zero, or_iff_right hq.ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg hp hq.le), div_eq_one_iff_eq hq.ne']

/-- Exponential tangent identity via `klAtom`: for every `x : ℝ`,
`exp x - 1 - x = klAtom 1 (exp x)`. -/
theorem exp_sub_one_sub_eq_klAtom (x : ℝ) :
    Real.exp x - 1 - x = klAtom 1 (Real.exp x) := by
  rw [klAtom_eq_mul_log_sub zero_lt_one (Real.exp_pos x), Real.log_one, Real.log_exp]
  ring

/-- Nonnegativity of `exp x - 1 - x` for all `x : ℝ`. -/
theorem exp_sub_one_sub_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  rw [exp_sub_one_sub_eq_klAtom]
  exact klAtom_nonneg zero_le_one (Real.exp_pos x)

/-- `exp x - 1 - x = 0` if and only if `x = 0`. -/
theorem exp_sub_one_sub_eq_zero_iff (x : ℝ) : Real.exp x - 1 - x = 0 ↔ x = 0 := by
  rw [exp_sub_one_sub_eq_klAtom, klAtom_eq_zero_iff zero_le_one (Real.exp_pos x),
    eq_comm, Real.exp_eq_one_iff]

/-- Scalar KL Legendre–Fenchel tilting identity: for `p ≥ 0`, `q > 0`, `τ ≠ 0`, and `s : ℝ`,
`p * s - τ * klAtom p q = τ * q * (exp (s / τ) - 1) - τ * klAtom p (q * exp (s / τ))`. -/
theorem mul_sub_klAtom_eq {p q τ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hτ : τ ≠ 0) (s : ℝ) :
    p * s - τ * klAtom p q =
      τ * q * (Real.exp (s / τ) - 1) - τ * klAtom p (q * Real.exp (s / τ)) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [zero_mul, klAtom_zero_left]
    ring
  · have hqexp : 0 < q * Real.exp (s / τ) := mul_pos hq (Real.exp_pos _)
    rw [klAtom_eq_mul_log_sub hp' hq, klAtom_eq_mul_log_sub hp' hqexp,
      Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hps : τ * (p * (s / τ)) = p * s := by
      rw [← mul_assoc, mul_comm τ p, mul_assoc, mul_div_cancel₀ _ hτ]
    linarith

/-- Linear coercivity bound `p ≤ klAtom p q + q * (exp 1 - 1)` for `p ≥ 0` and `q > 0`. -/
theorem le_klAtom_add_mul_exp_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p ≤ klAtom p q + q * (Real.exp 1 - 1) := by
  have h := mul_sub_klAtom_eq hp hq one_ne_zero 1
  simp only [mul_one, one_mul, div_one] at h
  have hkl : 0 ≤ klAtom p (q * Real.exp 1) := klAtom_nonneg hp (mul_pos hq (Real.exp_pos 1))
  linarith

/-- Vector generalized Kullback–Leibler divergence
`KL(p | q) = ∑ i, (p_i log(p_i / q_i) + q_i - p_i)`. -/
def klDivVec (p q : ι → ℝ) : ℝ :=
  ∑ i, klAtom (p i) (q i)

theorem klDivVec_def (p q : ι → ℝ) : klDivVec p q = ∑ i, klAtom (p i) (q i) := (rfl)

/-- Bridge to Mathlib's `InformationTheory.klFun` on vectors. -/
theorem klDivVec_eq_sum_klFun (p : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, q i ≠ 0) :
    klDivVec p q = ∑ i, q i * InformationTheory.klFun (p i / q i) :=
  Finset.sum_congr rfl fun i _ ↦ klAtom_eq_mul_klFun (p i) (hq i)

/-- `KL(q | q) = 0` for any strictly positive vector `q > 0`. -/
theorem klDivVec_self {q : ι → ℝ} (hq : IsPosVec q) : klDivVec q q = 0 :=
  Finset.sum_eq_zero fun i _ ↦ klAtom_self (isPosVec_iff.mp hq i)

/-- Nonnegativity of `KL(p | q)` for `p ≥ 0` and `q > 0`. -/
theorem klDivVec_nonneg {p q : ι → ℝ} (hp : IsNonnegVec p) (hq : IsPosVec q) :
    0 ≤ klDivVec p q :=
  Finset.sum_nonneg fun i _ ↦ klAtom_nonneg (isNonnegVec_iff.mp hp i) (isPosVec_iff.mp hq i)

/-- `KL(p | q) = 0` for `p ≥ 0` and `q > 0` if and only if `p = q`. -/
theorem klDivVec_eq_zero_iff {p q : ι → ℝ} (hp : IsNonnegVec p) (hq : IsPosVec q) :
    klDivVec p q = 0 ↔ p = q := by
  rw [klDivVec_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ klAtom_nonneg (isNonnegVec_iff.mp hp i) (isPosVec_iff.mp hq i))]
  simp only [Finset.mem_univ, true_implies, funext_iff]
  exact forall_congr' fun i ↦ klAtom_eq_zero_iff (isNonnegVec_iff.mp hp i) (isPosVec_iff.mp hq i)

/-- Matrix generalized Kullback–Leibler divergence `KL(P, Ξ)`. -/
def klDivMat (P Ξ : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, klAtom (P i j) (Ξ i j)

theorem klDivMat_def (P Ξ : Matrix ι κ ℝ) :
    klDivMat P Ξ = ∑ i, ∑ j, klAtom (P i j) (Ξ i j) := (rfl)

/-- Bridge to `TauCeti`'s canonical `Matrix.relEntropy`:
`klDivMat P Ξ = Matrix.relEntropy P Ξ + matMass Ξ - matMass P` whenever `Ξ` has nonzero entries. -/
theorem klDivMat_eq_relEntropy_add_mass_sub (P : Matrix ι κ ℝ) {Ξ : Matrix ι κ ℝ}
    (hΞ : ∀ i j, Ξ i j ≠ 0) :
    klDivMat P Ξ = Matrix.relEntropy P Ξ + matMass Ξ - matMass P := by
  rw [klDivMat_def, Matrix.relEntropy_def, matMass_def, matMass_def]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hP : P i j = 0
  · simp [hP, klAtom_zero_left]
  · rw [klAtom_def, Real.log_div hP (hΞ i j)]
    ring

/-- Bridge to Mathlib's `InformationTheory.klDiv` on finite product measures via
`MeasureTheory.Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton`. -/
theorem klDiv_eq_ofReal_klDivMat [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (μ ν : Measure (ι × κ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Ξ : Matrix ι κ ℝ)
    (hμ : ∀ i j, μ.real {(i, j)} = P i j)
    (hν : ∀ i j, ν.real {(i, j)} = Ξ i j)
    (hΞ : ∀ i j, Ξ i j ≠ 0) :
    InformationTheory.klDiv μ ν = ENNReal.ofReal (klDivMat P Ξ) := by
  have hPK : ∀ i j, Ξ i j = 0 → P i j = 0 := fun i j h0 ↦ False.elim (hΞ i j h0)
  rw [MeasureTheory.Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    μ ν P Ξ hμ hν hPK, klDivMat_eq_relEntropy_add_mass_sub P hΞ]
  have hmν : ν.real Set.univ = matMass Ξ := by
    rw [Measure.real, ← Finset.coe_univ, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _),
      Fintype.sum_prod_type, matMass_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hν i j
  have hmμ : μ.real Set.univ = matMass P := by
    rw [Measure.real, ← Finset.coe_univ, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
      Fintype.sum_prod_type, matMass_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hμ i j
  rw [hmν, hmμ]

/-- `KL(Ξ, Ξ) = 0` for any strictly positive matrix `Ξ > 0`. -/
theorem klDivMat_self {Ξ : Matrix ι κ ℝ} (hΞ : IsPosMat Ξ) : klDivMat Ξ Ξ = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    klAtom_self (isPosMat_iff.mp hΞ i j)

/-- Nonnegativity of `KL(P, Ξ)` for `P ≥ 0` and `Ξ > 0`. -/
theorem klDivMat_nonneg {P Ξ : Matrix ι κ ℝ} (hP : IsNonnegMat P) (hΞ : IsPosMat Ξ) :
    0 ≤ klDivMat P Ξ :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    klAtom_nonneg (isNonnegMat_iff.mp hP i j) (isPosMat_iff.mp hΞ i j)

/-- `KL(P, Ξ) = 0` for `P ≥ 0` and `Ξ > 0` if and only if `P = Ξ`. -/
theorem klDivMat_eq_zero_iff {P Ξ : Matrix ι κ ℝ} (hP : IsNonnegMat P) (hΞ : IsPosMat Ξ) :
    klDivMat P Ξ = 0 ↔ P = Ξ := by
  rw [klDivMat_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      klAtom_nonneg (isNonnegMat_iff.mp hP i j) (isPosMat_iff.mp hΞ i j))]
  simp only [Finset.mem_univ, true_implies, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ klAtom_nonneg (isNonnegMat_iff.mp hP i j) (isPosMat_iff.mp hΞ i j))]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun j ↦
    klAtom_eq_zero_iff (isNonnegMat_iff.mp hP i j) (isPosMat_iff.mp hΞ i j)

/-- Joint KL divergence `KL(ζ, ξ) = KL(Q, ξ⁽¹⁾) + KL(R, ξ⁽²⁾) + KL(g, ξ⁽³⁾)` on factor tuples
`ζ = (Q, R, g)`. -/
def klDivTuple (Q Ξ₁ : Matrix ι ρ ℝ) (R Ξ₂ : Matrix κ ρ ℝ) (g ξ₃ : ρ → ℝ) : ℝ :=
  klDivMat Q Ξ₁ + klDivMat R Ξ₂ + klDivVec g ξ₃

theorem klDivTuple_def (Q Ξ₁ : Matrix ι ρ ℝ) (R Ξ₂ : Matrix κ ρ ℝ) (g ξ₃ : ρ → ℝ) :
    klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ = klDivMat Q Ξ₁ + klDivMat R Ξ₂ + klDivVec g ξ₃ := (rfl)

/-- Nonnegativity of `KL(ζ, ξ)` for nonnegative `ζ = (Q, R, g)` and strictly positive
`ξ = (Ξ₁, Ξ₂, ξ₃)`. -/
theorem klDivTuple_nonneg {Q Ξ₁ : Matrix ι ρ ℝ} {R Ξ₂ : Matrix κ ρ ℝ} {g ξ₃ : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃) :
    0 ≤ klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ :=
  add_nonneg (add_nonneg (klDivMat_nonneg hQ hΞ₁) (klDivMat_nonneg hR hΞ₂)) (klDivVec_nonneg hg hξ₃)

/-- `KL(ζ, ξ) = 0` for nonnegative `ζ` and strictly positive `ξ` iff `ζ = ξ`. -/
theorem klDivTuple_eq_zero_iff {Q Ξ₁ : Matrix ι ρ ℝ} {R Ξ₂ : Matrix κ ρ ℝ} {g ξ₃ : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g)
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃) :
    klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ = 0 ↔ Q = Ξ₁ ∧ R = Ξ₂ ∧ g = ξ₃ := by
  have h1 := klDivMat_nonneg hQ hΞ₁
  have h2 := klDivMat_nonneg hR hΞ₂
  have h3 := klDivVec_nonneg hg hξ₃
  rw [klDivTuple_def, ← klDivMat_eq_zero_iff hQ hΞ₁, ← klDivMat_eq_zero_iff hR hΞ₂,
    ← klDivVec_eq_zero_iff hg hξ₃]
  constructor
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hq, hr, hg'⟩
    linarith

/-- Scaled KL marginal penalty `F_{τ, z}(s) = τ KL(s | z)`. -/
def klPenalty (τ : ℝ) (z s : ι → ℝ) : ℝ :=
  τ * klDivVec s z

theorem klPenalty_def (τ : ℝ) (z s : ι → ℝ) : klPenalty τ z s = τ * klDivVec s z := (rfl)

/-- Dot-product bilinear pairing `(x, y) ↦ x ⬝ᵥ y` on `ι → ℝ` for `TauCeti.fenchelConjugate`. -/
private def dotProductBilin (α : Type*) [Fintype α] : (α → ℝ) →ₗ[ℝ] (α → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : α → ℝ ↦ x ⬝ᵥ y)
    (fun _ _ _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _)
    (fun _ _ _ ↦ dotProduct_smul _ _ _)

/-- Extended-real extension of `klPenalty τ z` taking `⊤` off the nonnegative orthant. -/
private def klPenaltyEReal (τ : ℝ) (z y : ι → ℝ) : EReal :=
  by classical exact if IsNonnegVec y then (klPenalty τ z y : EReal) else ⊤

/-- Convex conjugate `F_{τ, z}^*(s)` of the KL marginal penalty via `TauCeti.fenchelConjugate`
on `ι → ℝ`. -/
def klPenaltyConj (τ : ℝ) (z s : ι → ℝ) : ℝ :=
  (TauCeti.fenchelConjugate (dotProductBilin ι) (klPenaltyEReal τ z) s).toReal

/-- Vector KL Legendre–Fenchel tilting identity: for `y ≥ 0`, `z > 0`, and `τ ≠ 0`,
`⟨y, s⟩ - F_{τ, z}(y) = τ ⟨exp(s / τ) - 1, z⟩ - τ KL(y | z ⊙ exp(s / τ))`. -/
theorem dotProduct_sub_klPenalty_eq {y z : ι → ℝ} {τ : ℝ} (hy : IsNonnegVec y) (hz : IsPosVec z)
    (hτ : τ ≠ 0) (s : ι → ℝ) :
    y ⬝ᵥ s - klPenalty τ z y =
      τ * ((fun i ↦ Real.exp (s i / τ) - 1) ⬝ᵥ z) -
        τ * klDivVec y (fun i ↦ z i * Real.exp (s i / τ)) := by
  simp only [dotProduct, klPenalty_def, klDivVec_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := mul_sub_klAtom_eq (isNonnegVec_iff.mp hy i) (isPosVec_iff.mp hz i) hτ (s i)
  linarith

/-- Variational characterization of `klPenaltyConj` as the supremum over `{y | IsNonnegVec y}`
and exact bridge to `TauCeti.fenchelConjugate`. -/
theorem klPenaltyConj_eq {z : ι → ℝ} {τ : ℝ} (hz : IsPosVec z) (hτ : 0 < τ) (s : ι → ℝ) :
    klPenaltyConj τ z s = τ * ((fun i ↦ Real.exp (s i / τ) - 1) ⬝ᵥ z) := by
  let yStar : ι → ℝ := fun i ↦ z i * Real.exp (s i / τ)
  have hyStar_pos : IsPosVec yStar :=
    isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp hz i) (Real.exp_pos _)
  let v : ℝ := τ * ((fun i ↦ Real.exp (s i / τ) - 1) ⬝ᵥ z)
  have hfc : TauCeti.fenchelConjugate (dotProductBilin ι) (klPenaltyEReal τ z) s = (v : EReal) := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (dotProductBilin ι) fun x ↦ ?_
      change ((x ⬝ᵥ s : ℝ) : EReal) - klPenaltyEReal τ z x ≤ (v : EReal)
      by_cases hx : IsNonnegVec x
      · classical
        simp only [klPenaltyEReal, hx, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        rw [dotProduct_sub_klPenalty_eq hx hz hτ.ne' s]
        have hkl : 0 ≤ τ * klDivVec x yStar := mul_nonneg hτ.le (klDivVec_nonneg hx hyStar_pos)
        linarith
      · classical
        simp only [klPenaltyEReal, hx, ↓reduceIte, EReal.sub_top]
        exact bot_le
    · have hle := TauCeti.sub_le_fenchelConjugate (dotProductBilin ι) (klPenaltyEReal τ z) yStar s
      classical
      have hyStar_nn : IsNonnegVec yStar := hyStar_pos.isNonnegVec
      have hLHS : (dotProductBilin ι yStar s : EReal) - klPenaltyEReal τ z yStar = (v : EReal) := by
        simp only [dotProductBilin, LinearMap.mk₂_apply, klPenaltyEReal, hyStar_nn, ↓reduceIte,
          ← EReal.coe_sub]
        congr 1
        rw [dotProduct_sub_klPenalty_eq hyStar_nn hz hτ.ne' s, klDivVec_self hyStar_pos]
        ring
      rwa [hLHS] at hle
  rw [klPenaltyConj, hfc, EReal.toReal_coe]

/-- Supremum characterization of `klPenaltyConj` for `τ > 0` and `z > 0`. -/
theorem klPenaltyConj_eq_sSup {z : ι → ℝ} {τ : ℝ} (hz : IsPosVec z) (hτ : 0 < τ) (s : ι → ℝ) :
    klPenaltyConj τ z s =
      sSup ((fun y ↦ y ⬝ᵥ s - klPenalty τ z y) '' {y | IsNonnegVec y}) := by
  rw [klPenaltyConj_eq hz hτ s]
  let yStar : ι → ℝ := fun i ↦ z i * Real.exp (s i / τ)
  have hyStar_pos : IsPosVec yStar :=
    isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp hz i) (Real.exp_pos _)
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨yStar, hyStar_pos.isNonnegVec, rfl⟩⟩
    ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [dotProduct_sub_klPenalty_eq hy hz hτ.ne' s]
    have hkl : 0 ≤ τ * klDivVec y yStar := mul_nonneg hτ.le (klDivVec_nonneg hy hyStar_pos)
    linarith
  · intro w hw
    refine ⟨_, ⟨yStar, hyStar_pos.isNonnegVec, rfl⟩, ?_⟩
    dsimp only
    rw [dotProduct_sub_klPenalty_eq hyStar_pos.isNonnegVec hz hτ.ne' s, klDivVec_self hyStar_pos]
    linarith

/-- Total marginal KL penalty `𝒢_{a, b}(Q, R, g) = F_{τ₁, a}(Q 1_r) + F_{τ₂, b}(R 1_r)`. -/
def marginalPenalty (τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) : ℝ :=
  klPenalty τ₁ a Q.rowSum + klPenalty τ₂ b R.rowSum

theorem marginalPenalty_def (τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) :
    marginalPenalty τ₁ τ₂ a b Q R = klPenalty τ₁ a Q.rowSum + klPenalty τ₂ b R.rowSum := (rfl)

/-- Proximal KL barycenter primal objective
`1 / γ_k * KL(ζ, ξ_k) + τ₁ KL(Q 1_r | a) + τ₂ KL(R 1_r | b)`. -/
def barycenterPrimalObj (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ + marginalPenalty τ₁ τ₂ a b Q R

theorem barycenterPrimalObj_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
      (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ + marginalPenalty τ₁ τ₂ a b Q R := (rfl)

/-- Dual objective `𝒟_k(f₁, h₁, f₂, h₂)` of the proximal KL barycenter problem. -/
def barycenterDualObj (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : ℝ :=
  -klPenaltyConj τ₁ a (-f₁) -
    (1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + h₁ l)) - 1, Ξ₁⟫_ℝ -
    klPenaltyConj τ₂ b (-f₂) -
    (1 / γ) * ⟪Matrix.of fun j l ↦ Real.exp (γ * (f₂ j + h₂ l)) - 1, Ξ₂⟫_ℝ -
    (1 / γ) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l)) - 1) ⬝ᵥ ξ₃)

theorem barycenterDualObj_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      -klPenaltyConj τ₁ a (-f₁) -
        (1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + h₁ l)) - 1, Ξ₁⟫_ℝ -
        klPenaltyConj τ₂ b (-f₂) -
        (1 / γ) * ⟪Matrix.of fun j l ↦ Real.exp (γ * (f₂ j + h₂ l)) - 1, Ξ₂⟫_ℝ -
        (1 / γ) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l)) - 1) ⬝ᵥ ξ₃) := (rfl)

/-- Symmetrized KL stopping criterion `Δ(ζ, ζ̃, γ) = (1 / γ²) (KL(ζ, ζ̃) + KL(ζ̃, ζ))`. -/
def stoppingCriterion (Q Q' : Matrix ι ρ ℝ) (R R' : Matrix κ ρ ℝ) (g g' : ρ → ℝ) (γ : ℝ) : ℝ :=
  (1 / γ ^ 2) * (klDivTuple Q Q' R R' g g' + klDivTuple Q' Q R' R g' g)

theorem stoppingCriterion_def (Q Q' : Matrix ι ρ ℝ) (R R' : Matrix κ ρ ℝ) (g g' : ρ → ℝ)
    (γ : ℝ) :
    stoppingCriterion Q Q' R R' g g' γ =
      (1 / γ ^ 2) * (klDivTuple Q Q' R R' g g' + klDivTuple Q' Q R' R g' g) := (rfl)

/-- Symmetry of the stopping criterion `Δ(ζ, ζ̃, γ) = Δ(ζ̃, ζ, γ)`. -/
theorem stoppingCriterion_symm (Q Q' : Matrix ι ρ ℝ) (R R' : Matrix κ ρ ℝ) (g g' : ρ → ℝ)
    (γ : ℝ) :
    stoppingCriterion Q Q' R R' g g' γ = stoppingCriterion Q' Q R' R g' g γ := by
  simp only [stoppingCriterion_def, add_comm]

/-- Nonnegativity of `Δ(ζ, ζ̃, γ)` for strictly positive factor tuples. -/
theorem stoppingCriterion_nonneg {Q Q' : Matrix ι ρ ℝ} {R R' : Matrix κ ρ ℝ} {g g' : ρ → ℝ}
    (hQ : IsPosMat Q) (hQ' : IsPosMat Q') (hR : IsPosMat R) (hR' : IsPosMat R')
    (hg : IsPosVec g) (hg' : IsPosVec g') (γ : ℝ) :
    0 ≤ stoppingCriterion Q Q' R R' g g' γ := by
  refine mul_nonneg (one_div_nonneg.mpr (sq_nonneg γ)) (add_nonneg ?_ ?_)
  · exact klDivTuple_nonneg hQ.isNonnegMat hR.isNonnegMat hg.isNonnegVec hQ' hR' hg'
  · exact klDivTuple_nonneg hQ'.isNonnegMat hR'.isNonnegMat hg'.isNonnegVec hQ hR hg

/-- `Δ(ζ, ζ̃, γ) = 0` for strictly positive factor tuples and `γ ≠ 0` iff `ζ = ζ̃`. -/
theorem stoppingCriterion_eq_zero_iff {Q Q' : Matrix ι ρ ℝ} {R R' : Matrix κ ρ ℝ}
    {g g' : ρ → ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    (hQ : IsPosMat Q) (hQ' : IsPosMat Q') (hR : IsPosMat R) (hR' : IsPosMat R')
    (hg : IsPosVec g) (hg' : IsPosVec g') :
    stoppingCriterion Q Q' R R' g g' γ = 0 ↔ Q = Q' ∧ R = R' ∧ g = g' := by
  have h1 := klDivTuple_nonneg hQ.isNonnegMat hR.isNonnegMat hg.isNonnegVec hQ' hR' hg'
  have h2 := klDivTuple_nonneg hQ'.isNonnegMat hR'.isNonnegMat hg'.isNonnegVec hQ hR hg
  have hγ2 : (1 / γ ^ 2) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 hγ)
  rw [stoppingCriterion_def, mul_eq_zero, or_iff_right hγ2,
    ← klDivTuple_eq_zero_iff hQ.isNonnegMat hR.isNonnegMat hg.isNonnegVec hQ' hR' hg']
  constructor
  · intro h
    linarith
  · intro h
    have h' : klDivTuple Q' Q R' R g' g = 0 := by
      rw [klDivTuple_eq_zero_iff hQ'.isNonnegMat hR'.isNonnegMat hg'.isNonnegVec hQ hR hg]
      have ⟨e1, e2, e3⟩ := (klDivTuple_eq_zero_iff hQ.isNonnegMat hR.isNonnegMat
        hg.isNonnegVec hQ' hR' hg').mp h
      exact ⟨e1.symm, e2.symm, e3.symm⟩
    linarith

end KullbackLeibler

end Papers.arxiv_2305_19727
