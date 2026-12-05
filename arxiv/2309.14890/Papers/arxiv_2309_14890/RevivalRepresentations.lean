module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14890.PolynomialRevival

/-!
# Spatial/Temporal Rescalings, Counterexample, and Cosine/Sine Revival Representations

This module completes the unidirectional revival study of `arXiv:2309.14890`
(`fkoqy.tex`) with the $2q$-node counterexample for $P(k) = k^3$,
time- and space-rescaled revival formulas (Remark 2.5), and the cosine/sine multiplier revival
representations (Lemma 3.2).

## Main declarations

* `Papers.«arxiv-2309.14890».unidirectionalRevivalCoeff_X_pow_three_ne_zero`: counterexample at
  $P(k) = k^3$, $p = 1$, $q = 2$ showing all $2q = 4$ delta weights are nonzero.
* `Papers.«arxiv-2309.14890».remark_rescaled_integral_polynomial`,
  `Papers.«arxiv-2309.14890».remark_rescaled_space_integral_polynomial`: time- and space-rescaled
  revival formulas of Remark 2.5.
* `Papers.«arxiv-2309.14890».cosRevivalCoeff`, `Papers.«arxiv-2309.14890».sinRevivalCoeff`,
  `Papers.«arxiv-2309.14890».lemma_revival_representations_cos`,
  `Papers.«arxiv-2309.14890».lemma_revival_representations_sin`,
  `Papers.«arxiv-2309.14890».lemma_revival_representations`: cosine and sine multiplier revival
  representations (Lemma 3.2).

## Source correspondence

* Theorem 2.4 (`\label{thm-olv1}`, `fkoqy.tex:306`) and Remark 2.5 (`fkoqy.tex:313-315`):
  `unidirectionalRevivalCoeff_X_pow_three_ne_zero`, `remark_rescaled_integral_polynomial`,
  `remark_rescaled_space_integral_polynomial`.
* Lemma 3.2 (`\label{Revival Representations}`, Equations `(3.10)`–`(3.11)`, `fkoqy.tex:716-727`):
  `lemma_revival_representations_cos`, `lemma_revival_representations_sin`,
  `lemma_revival_representations`.

## Source notes

In Theorem 2.4 (`\label{thm-olv1}`, `fkoqy.tex:306`), the fundamental solution at $t^* = \pi p / q$
is described as a linear combination of $q$ periodically extended delta functions at the rational
nodes $\pi j / q$; in general up to $2q$ nodes ($0 \le j < 2q$) can have nonzero weight, as
witnessed by `unidirectionalRevivalCoeff_X_pow_three_ne_zero` for $P(k) = k^3$, $p = 1$, $q = 2$.
All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

local instance instFactTwoPiPosRR : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private lemma tendsto_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {l : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | @insert a s ha ih =>
      have hfun : (fun M : ℕ ↦ ∑ i ∈ insert a s, f i M) =
          fun M : ℕ ↦ f a M + ∑ i ∈ s, f i M := by
        ext M
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exp_I_pi_mul_quarter_step (m : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2) =
      if m % 4 = 0 then 1
      else if m % 4 = 1 then Complex.I
      else if m % 4 = 2 then -1
      else -Complex.I := by
  have hexp_half : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) = Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have hexp_three_half : Complex.exp (Complex.I * (Real.pi : ℂ) * 3 / 2) = -Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) * 3 / 2 =
      ((Real.pi : ℂ) * Complex.I) + (Complex.I * (Real.pi : ℂ) / 2) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, hexp_half]
    ring
  let k : ℕ := m / 4
  let r : ℕ := m % 4
  have hm : m = 4 * k + r := (Nat.div_add_mod m 4).symm
  have harg : Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2 =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        Complex.I * (Real.pi : ℂ) * (r : ℂ) / 2 := by
    rw [hm]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hr : r < 4 := Nat.mod_lt m (by decide)
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with hr0 | hr1 | hr2 | hr3
  · change Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / 2) =
      if r = 0 then 1 else if r = 1 then Complex.I else if r = 2 then -1 else -Complex.I
    rw [hr0]; simp
  · change Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / 2) =
      if r = 0 then 1 else if r = 1 then Complex.I else if r = 2 then -1 else -Complex.I
    rw [hr1]; simpa using hexp_half
  · change Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / 2) =
      if r = 0 then 1 else if r = 1 then Complex.I else if r = 2 then -1 else -Complex.I
    rw [hr2]
    rw [show Complex.I * (Real.pi : ℂ) * ((2 : ℕ) : ℂ) / 2 =
      Complex.I * (Real.pi : ℂ) by push_cast; ring, hexp_pi]
    norm_num
  · change Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / 2) =
      if r = 0 then 1 else if r = 1 then Complex.I else if r = 2 then -1 else -Complex.I
    rw [hr3]
    rw [show Complex.I * (Real.pi : ℂ) * ((3 : ℕ) : ℂ) / 2 =
      Complex.I * (Real.pi : ℂ) * 3 / 2 by push_cast; ring, hexp_three_half]
    simp

/-- Counterexample showing that at $t^* = \pi p / q$ with $P(k) = k^3$, $p = 1$, $q = 2$, all
$2q = 4$ rational-node revival weights are nonzero (contrary to the printed "$q$" delta count at
`fkoqy.tex:306`). -/
theorem unidirectionalRevivalCoeff_X_pow_three_ne_zero :
    unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 0 = (1 / 2 : ℂ) ∧
    unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 1 = (-1 / 2 : ℂ) ∧
    unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 2 = (1 / 2 : ℂ) ∧
    unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 3 = (1 / 2 : ℂ) ∧
    ∀ j < 4, unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 j ≠ 0 := by
  have hexp_eval (j r : ℕ) :
      Complex.exp (Complex.I * ((((Polynomial.X : Polynomial ℝ) ^ 3).eval (r : ℝ) : ℝ) : ℂ) *
          ((Real.pi * ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / ((2 : ℕ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * ((r ^ 3 + j * r : ℕ) : ℂ) / 2) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_one, mul_one, Nat.cast_ofNat]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm (j : ℕ) :
      unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 j =
        (1 / 4 : ℂ) *
          ∑ r ∈ Finset.range 4,
            Complex.exp (Complex.I * (Real.pi : ℂ) * ((r ^ 3 + j * r : ℕ) : ℂ) / 2) := by
    rw [unidirectionalRevivalCoeff_apply]
    have hq4 : (2 * (2 : ℕ) : ℕ) = 4 := rfl
    rw [hq4]
    have hinv : (2 * ((2 : ℕ) : ℂ))⁻¹ = (1 / 4 : ℂ) := by norm_num
    rw [hinv]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ hexp_eval j r
  have h0 : unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 0 = (1 / 2 : ℂ) := by
    rw [hterm 0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [exp_I_pi_mul_quarter_step]
    norm_num
    ring
  have h1 :
      unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 1 = (-1 / 2 : ℂ) := by
    rw [hterm 1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [exp_I_pi_mul_quarter_step]
    norm_num
  have h2 : unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 2 = (1 / 2 : ℂ) := by
    rw [hterm 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [exp_I_pi_mul_quarter_step]
    norm_num
    ring
  have h3 : unidirectionalRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 3) 1 2 3 = (1 / 2 : ℂ) := by
    rw [hterm 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [exp_I_pi_mul_quarter_step]
    norm_num
  refine ⟨h0, h1, h2, h3, fun j hj ↦ ?_⟩
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl | rfl
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num

/-- Rescaled dispersion relation $\omega(k) = \alpha P(k)$ ($\alpha \ne 0$) enjoys the identical
revival formula at rescaled rational time $t = \pi p / (\alpha q)$. -/
theorem remark_rescaled_integral_polynomial {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    {α : ℝ} (hα : α ≠ 0) (p : ℤ) {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          Complex.exp (Complex.I * ((α * P.eval (k : ℝ) : ℝ) : ℂ) *
            ((Real.pi * (p : ℝ) / (α * (q : ℝ)) : ℝ) : ℂ)))
      x
      (∑ j ∈ Finset.range (2 * q),
        unidirectionalRevivalCoeff P p q j *
          dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  have hphase (k : ℤ) :
      Complex.I * ((α * P.eval (k : ℝ) : ℝ) : ℂ) *
          ((Real.pi * (p : ℝ) / (α * (q : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((P.eval (k : ℝ) : ℝ) : ℂ) * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    push_cast
    field_simp [hαC]
  simpa only [hphase] using thm_olv1 hP p hq hper hbv x

/-- On an arbitrary spatial period $[0, L]$ ($L > 0$), an $L$-periodic bounded-variation datum
evolves at rational time $t^* = \pi p / q$ into a linear combination of $2q$ spatial translates
by $L j / (2q)$. -/
theorem remark_rescaled_space_integral_polynomial {L : ℝ} (hL : 0 < L)
    {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ) {q : ℕ} (hq : 0 < q)
    {f : ℝ → ℂ} (hper : Function.Periodic f L) (hbv : BoundedVariationOn f (Set.Icc 0 L))
    (x : ℝ) :
    Tendsto
      (fun M : ℕ ↦
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          (fourierCoeffOn hL f k * expMultiplier P p q k) *
            fourier (T := L) k (x : AddCircle L))
      atTop
      (𝓝 (∑ j ∈ Finset.range (2 * q),
        unidirectionalRevivalCoeff P p q j *
          dirichletMidpoint f (x - L * (j : ℝ) / (2 * (q : ℝ))))) := by
  have hfact (M : ℕ) :
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          (fourierCoeffOn hL f k * expMultiplier P p q k) *
            fourier (T := L) k (x : AddCircle L)) =
        ∑ j ∈ Finset.range (2 * q),
          unidirectionalRevivalCoeff P p q j *
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              fourier (T := L) k ((x - L * (j : ℝ) / (2 * (q : ℝ)) : ℝ) : AddCircle L) •
                fourierCoeffOn hL f k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm := sum_idftCoeff_mul_exp hq (expMultiplier_periodic hP p hq) k
    rw [← hm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unidirectionalRevivalCoeff_eq_idftCoeff, smul_eq_mul, fourier_coe_apply, fourier_coe_apply]
    have hL_C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hq_C : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hexp :
        Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) / (L : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            ((x - L * (j : ℝ) / (2 * (q : ℝ)) : ℝ) : ℂ) / (L : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hL_C, hq_C]
      ring
    calc
      fourierCoeffOn hL f k *
          (idftCoeff q (expMultiplier P p q) j *
            Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ))) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) / (L : ℂ))
        = idftCoeff q (expMultiplier P p q) j *
            ((Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) / (L : ℂ))) *
              fourierCoeffOn hL f k) := by ring
      _ = idftCoeff q (expMultiplier P p q) j *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((x - L * (j : ℝ) / (2 * (q : ℝ)) : ℝ) : ℂ) / (L : ℂ)) *
              fourierCoeffOn hL f k) := by rw [hexp]
  simp_rw [hfact]
  refine tendsto_finset_sum' _ fun j _ ↦ ?_
  have hdj := AddCircle.tendsto_fourierPartialSum_periodic_of_boundedVariationOn hL hper hbv
    (x - L * (j : ℝ) / (2 * (q : ℝ)))
  have hmid : (2 : ℂ)⁻¹ •
      (Function.leftLim f (x - L * (j : ℝ) / (2 * (q : ℝ))) +
        Function.rightLim f (x - L * (j : ℝ) / (2 * (q : ℝ)))) =
      dirichletMidpoint f (x - L * (j : ℝ) / (2 * (q : ℝ))) := by
    rw [dirichletMidpoint_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hmid] at hdj
  exact hdj.const_mul (unidirectionalRevivalCoeff P p q j)

/-! ### Lemma 3.2 (`\label{Revival Representations}`) -/

/-- Cosine revival weight $a_j^1(p/q)$ for an integral polynomial $P$. -/
def cosRevivalCoeff (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) : ℂ :=
  idftCoeff q (cosMultiplier P p q) j

theorem cosRevivalCoeff_def :
    cosRevivalCoeff = fun (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) ↦
      idftCoeff q (cosMultiplier P p q) j := by
  rfl

theorem cosRevivalCoeff_eq_idftCoeff (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) :
    cosRevivalCoeff P p q j = idftCoeff q (cosMultiplier P p q) j := by
  rfl

@[simp]
theorem cosRevivalCoeff_apply (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) :
    cosRevivalCoeff P p q j =
      (2 * (q : ℂ))⁻¹ *
        ∑ r ∈ Finset.range (2 * q),
          (Real.cos (P.eval (r : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) := by
  simp [cosRevivalCoeff]

/-- Sine revival weight $a_j^2(p/q)$ for an integral polynomial $P$. -/
def sinRevivalCoeff (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) : ℂ :=
  idftCoeff q (sinMultiplier P p q) j

theorem sinRevivalCoeff_def :
    sinRevivalCoeff = fun (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) ↦
      idftCoeff q (sinMultiplier P p q) j := by
  rfl

theorem sinRevivalCoeff_eq_idftCoeff (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) :
    sinRevivalCoeff P p q j = idftCoeff q (sinMultiplier P p q) j := by
  rfl

@[simp]
theorem sinRevivalCoeff_apply (P : Polynomial ℝ) (p : ℤ) (q : ℕ) (j : ℕ) :
    sinRevivalCoeff P p q j =
      (2 * (q : ℂ))⁻¹ *
        ∑ r ∈ Finset.range (2 * q),
          (Real.sin (P.eval (r : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ)) := by
  simp [sinRevivalCoeff]

/-- Cosine-multiplier revival representation at rational time $t^* = \pi p / q$. -/
theorem lemma_revival_representations_cos {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    (p : ℤ) {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          (Real.cos (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ))
      x
      (∑ j ∈ Finset.range (2 * q),
        cosRevivalCoeff P p q j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  simpa only [cosMultiplier_apply, cosRevivalCoeff_eq_idftCoeff] using
    hasSymmFourierSum_mul_of_periodic hq (cosMultiplier_periodic hP p hq) hper hbv x

/-- Continuity-point specialization of `lemma_revival_representations_cos`. -/
theorem lemma_revival_representations_cos_of_continuousAt {P : Polynomial ℝ}
    (hP : IsIntegralPolynomial P) (p : ℤ) {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) {x : ℝ}
    (hcont : ∀ j < 2 * q, ContinuousAt f (x - Real.pi * (j : ℝ) / (q : ℝ))) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          (Real.cos (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ))
      x
      (∑ j ∈ Finset.range (2 * q),
        cosRevivalCoeff P p q j * f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  simpa only [cosMultiplier_apply, cosRevivalCoeff_eq_idftCoeff] using
    hasSymmFourierSum_mul_of_periodic_of_continuousAt hq (cosMultiplier_periodic hP p hq)
      hper hbv hcont

/-- Sine-multiplier revival representation at rational time $t^* = \pi p / q$. -/
theorem lemma_revival_representations_sin {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    (p : ℤ) {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          (Real.sin (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ))
      x
      (∑ j ∈ Finset.range (2 * q),
        sinRevivalCoeff P p q j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  simpa only [sinMultiplier_apply, sinRevivalCoeff_eq_idftCoeff] using
    hasSymmFourierSum_mul_of_periodic hq (sinMultiplier_periodic hP p hq) hper hbv x

/-- Continuity-point specialization of `lemma_revival_representations_sin`. -/
theorem lemma_revival_representations_sin_of_continuousAt {P : Polynomial ℝ}
    (hP : IsIntegralPolynomial P) (p : ℤ) {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) {x : ℝ}
    (hcont : ∀ j < 2 * q, ContinuousAt f (x - Real.pi * (j : ℝ) / (q : ℝ))) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
          (Real.sin (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ))
      x
      (∑ j ∈ Finset.range (2 * q),
        sinRevivalCoeff P p q j * f (x - Real.pi * (j : ℝ) / (q : ℝ))) := by
  simpa only [sinMultiplier_apply, sinRevivalCoeff_eq_idftCoeff] using
    hasSymmFourierSum_mul_of_periodic_of_continuousAt hq (sinMultiplier_periodic hP p hq)
      hper hbv hcont

/-- Existential formulation providing rational-time revival weights $a_j^1, a_j^2 \in \mathbb{C}$
independent of $f$ and $x$. -/
theorem lemma_revival_representations {P : Polynomial ℝ} (hP : IsIntegralPolynomial P) (p : ℤ)
    {q : ℕ} (hq : 0 < q) :
    ∃ a₁ a₂ : ℕ → ℂ,
      ∀ {f : ℝ → ℂ}, Function.Periodic f (2 * Real.pi) →
        BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)) → ∀ x : ℝ,
          HasSymmFourierSum
            (fun k : ℤ ↦
              periodicFourierCoeff f k *
                (Real.cos (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ))
            x
            (∑ j ∈ Finset.range (2 * q),
              a₁ j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) ∧
          HasSymmFourierSum
            (fun k : ℤ ↦
              periodicFourierCoeff f k *
                (Real.sin (P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ))
            x
            (∑ j ∈ Finset.range (2 * q),
              a₂ j * dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) :=
  ⟨cosRevivalCoeff P p q, sinRevivalCoeff P p q, fun hper hbv x ↦
    ⟨lemma_revival_representations_cos hP p hq hper hbv x,
      lemma_revival_representations_sin hP p hq hper hbv x⟩⟩

end

end Papers.arxiv_2309_14890
