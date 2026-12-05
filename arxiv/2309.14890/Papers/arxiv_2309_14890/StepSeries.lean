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

public import Papers.arxiv_2309_14890.RevivalRepresentations
public import Papers.arxiv_2309_14890.DirichletBounds

/-!
# Step-Datum Trigonometric Series and Box-Function Evaluations (Lemma 2.2)

This module proves Lemma 2.2 (`\label{beam-le1}`) of `arXiv:2309.14890`
(`fkoqy.tex`), expressing the cosine, even-sine, and odd-sine
monomial step series at rational times $t^* = \pi p / q$ as finite box-function combinations on each
open subinterval $(\pi j_0 / q, \pi (j_0 + 1) / q)$, together with uniform partial-sum bounds for
dominated convergence.

## Main declarations

* `Papers.«arxiv-2309.14890».stepCosCoeff`, `Papers.«arxiv-2309.14890».stepSinEvenCoeff`,
  `Papers.«arxiv-2309.14890».stepSinOddCoeff`: real box-function coefficients $a_j(p/q)$,
  $b_j(p/q)$, and $\tilde{b}_j(p/q)$ on `[0, 2π)`.
* `Papers.«arxiv-2309.14890».beam_le1_cos`, `Papers.«arxiv-2309.14890».beam_le1_sin_even`,
  `Papers.«arxiv-2309.14890».beam_le1_sin_odd`: pointwise one-sided series convergence to box
  combinations on every open subinterval $(\pi j_0 / q, \pi (j_0 + 1) / q)$.
* `Papers.«arxiv-2309.14890».exists_bound_partialSum_stepCos`,
  `Papers.«arxiv-2309.14890».exists_bound_partialSum_stepSinEven`,
  `Papers.«arxiv-2309.14890».exists_bound_partialSum_stepSinOdd`: uniform partial-sum bounds over
  all truncation orders and spatial points.

## Source correspondence

* Lemma 2.2 (`\label{beam-le1}`, Equations `(2.5)`–`(2.7)`, `fkoqy.tex:265-289, 317-365`):
  `beam_le1_cos`, `beam_le1_sin_even`, `beam_le1_sin_odd`.

## Source notes

None. All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

/-- Real cosine box coefficient $a_j(p/q)$ on $[0, 2\pi)$. -/
def stepCosCoeff (N p q j₀ : ℕ) : ℝ :=
  (2 *
    (∑ j ∈ Finset.range (2 * q),
      cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q j *
        (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)) - 1).re

theorem stepCosCoeff_def :
    stepCosCoeff = fun (N p q j₀ : ℕ) ↦
      (2 *
        (∑ j ∈ Finset.range (2 * q),
          cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q j *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)) - 1).re := by
  rfl

@[simp]
theorem stepCosCoeff_apply (N p q j₀ : ℕ) :
    stepCosCoeff N p q j₀ =
      (2 *
        (∑ j ∈ Finset.range (2 * q),
          ((2 * (q : ℂ))⁻¹ *
            ∑ r ∈ Finset.range (2 * q),
              (Real.cos ((r : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ))) *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)) - 1).re := by
  simp [stepCosCoeff]

/-- Real even-order sine box coefficient $b_j(p/q)$ on $[0, 2\pi)$ (even $N$). -/
def stepSinEvenCoeff (N p q j₀ : ℕ) : ℝ :=
  (2 *
    ∑ j ∈ Finset.range (2 * q),
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q j *
        (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re

theorem stepSinEvenCoeff_def :
    stepSinEvenCoeff = fun (N p q j₀ : ℕ) ↦
      (2 *
        ∑ j ∈ Finset.range (2 * q),
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q j *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re := by
  rfl

@[simp]
theorem stepSinEvenCoeff_apply (N p q j₀ : ℕ) :
    stepSinEvenCoeff N p q j₀ =
      (2 *
        ∑ j ∈ Finset.range (2 * q),
          ((2 * (q : ℂ))⁻¹ *
            ∑ r ∈ Finset.range (2 * q),
              (Real.sin ((r : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ))) *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re := by
  simp [stepSinEvenCoeff]

/-- Real odd-order sine box coefficient $\tilde{b}_j(p/q)$ on $[0, 2\pi)$ (odd $N$). -/
def stepSinOddCoeff (N p q j₀ : ℕ) : ℝ :=
  (2 * Complex.I *
    ∑ j ∈ Finset.range (2 * q),
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q j *
        (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re

theorem stepSinOddCoeff_def :
    stepSinOddCoeff = fun (N p q j₀ : ℕ) ↦
      (2 * Complex.I *
        ∑ j ∈ Finset.range (2 * q),
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q j *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re := by
  rfl

@[simp]
theorem stepSinOddCoeff_apply (N p q j₀ : ℕ) :
    stepSinOddCoeff N p q j₀ =
      (2 * Complex.I *
        ∑ j ∈ Finset.range (2 * q),
          ((2 * (q : ℂ))⁻¹ *
            ∑ r ∈ Finset.range (2 * q),
              (Real.sin ((r : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) * (r : ℂ) / (q : ℂ))) *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re := by
  simp [stepSinOddCoeff]

private lemma unitStepDatum_sub_rational_info {q j₀ j : ℕ} (hq : 0 < q) (hj₀ : j₀ < 2 * q)
    (hj : j < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    ContinuousAt (fun t : ℝ ↦ (unitStepDatum t : ℂ)) (x - Real.pi * (j : ℝ) / (q : ℝ)) ∧
      (unitStepDatum (x - Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) =
        if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let d : ℕ := (j₀ + 2 * q - j) % (2 * q)
  have hd_lt : d < 2 * q := Nat.mod_lt _ (by omega)
  let s : ℝ := if j ≤ j₀ then 0 else 2 * Real.pi
  have hshift_eq : ∀ t : ℝ, unitStepDatum (t + s) = unitStepDatum t := by
    intro t
    dsimp only [s]
    split_ifs
    · simp
    · exact periodic_unitStepDatum t
  have hy_mem : x - Real.pi * (j : ℝ) / (q : ℝ) + s ∈
      Set.Ioo (Real.pi * (d : ℝ) / (q : ℝ)) (Real.pi * ((d : ℝ) + 1) / (q : ℝ)) := by
    dsimp only [d, s]
    by_cases hle : j ≤ j₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, add_zero]
      have hmod : (j₀ + 2 * q - j) % (2 * q) = j₀ - j := by
        rw [show j₀ + 2 * q - j = (j₀ - j) + 2 * q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub hle]
      constructor
      · have h1 := sub_lt_sub_right hx.1 (Real.pi * (j : ℝ) / (q : ℝ))
        linarith [show Real.pi * ((j₀ : ℝ) - (j : ℝ)) / (q : ℝ) =
          Real.pi * (j₀ : ℝ) / (q : ℝ) - Real.pi * (j : ℝ) / (q : ℝ) by ring]
      · have h2 := sub_lt_sub_right hx.2 (Real.pi * (j : ℝ) / (q : ℝ))
        linarith [show Real.pi * (((j₀ : ℝ) - (j : ℝ)) + 1) / (q : ℝ) =
          Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ) - Real.pi * (j : ℝ) / (q : ℝ) by ring]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have hmod : (j₀ + 2 * q - j) % (2 * q) = j₀ + 2 * q - j :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2pi : 2 * Real.pi = Real.pi * (2 * (q : ℝ)) / (q : ℝ) := by
        field_simp [hqR.ne']
      constructor
      · have h1 := sub_lt_sub_right hx.1 (Real.pi * (j : ℝ) / (q : ℝ))
        have hcalc : Real.pi * ((j₀ : ℝ) + 2 * (q : ℝ) - (j : ℝ)) / (q : ℝ) =
            Real.pi * (j₀ : ℝ) / (q : ℝ) - Real.pi * (j : ℝ) / (q : ℝ) + 2 * Real.pi := by
          rw [h2pi]; ring
        linarith
      · have h2 := sub_lt_sub_right hx.2 (Real.pi * (j : ℝ) / (q : ℝ))
        have hcalc : Real.pi * (((j₀ : ℝ) + 2 * (q : ℝ) - (j : ℝ)) + 1) / (q : ℝ) =
            Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ) - Real.pi * (j : ℝ) / (q : ℝ) + 2 * Real.pi := by
          rw [h2pi]; ring
        linarith
  have hloc (c : ℝ) (hc : ∀ y ∈ Set.Ioo (Real.pi * (d : ℝ) / (q : ℝ))
      (Real.pi * ((d : ℝ) + 1) / (q : ℝ)), unitStepDatum y = c) :
      ContinuousAt (fun t : ℝ ↦ (unitStepDatum t : ℂ)) (x - Real.pi * (j : ℝ) / (q : ℝ)) ∧
        (unitStepDatum (x - Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) = (c : ℂ) := by
    have hev : (fun t : ℝ ↦ (unitStepDatum t : ℂ)) =ᶠ[𝓝 (x - Real.pi * (j : ℝ) / (q : ℝ))]
        fun _ ↦ (c : ℂ) := by
      have hopen : IsOpen ((fun t : ℝ ↦ t + s) ⁻¹'
          Set.Ioo (Real.pi * (d : ℝ) / (q : ℝ)) (Real.pi * ((d : ℝ) + 1) / (q : ℝ))) :=
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hy_mem] with t ht
      rw [← hshift_eq t, hc (t + s) ht]
    exact ⟨continuousAt_const.congr hev.symm, hev.self_of_nhds⟩
  by_cases hdq : q ≤ d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdq h]
    have h1 := hloc 1 fun y hy ↦ by
      apply unitStepDatum_of_mem_Ico_pi_two_pi
      have hd1 : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdq
      have hd2 : (d : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * q by omega)
      refine ⟨?_, ?_⟩
      · have hpi_le : Real.pi ≤ Real.pi * (d : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hqR]; nlinarith [Real.pi_pos]
        linarith [hy.1]
      · have h2pi_ge : Real.pi * ((d : ℝ) + 1) / (q : ℝ) ≤ 2 * Real.pi := by
          rw [div_le_iff₀ hqR]; nlinarith [Real.pi_pos]
        linarith [hy.2]
    simpa using h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdq]
    have h0 := hloc 0 fun y hy ↦ by
      apply unitStepDatum_of_mem_Ico_zero_pi
      have hd1 : (d : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show d + 1 ≤ q by omega)
      refine ⟨?_, ?_⟩
      · have h0_le : 0 ≤ Real.pi * (d : ℝ) / (q : ℝ) := by positivity
        linarith [hy.1]
      · have hpi_ge : Real.pi * ((d : ℝ) + 1) / (q : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hqR]; nlinarith [Real.pi_pos]
        linarith [hy.2]
    simpa using h0

private lemma symmFourierPartialSum_two_mul_unitStep (μ : ℤ → ℂ) (M : ℕ) (x : ℝ) :
    symmFourierPartialSum
        (fun k : ℤ ↦ periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k * μ k) (2 * M) x =
      (1 / 2 : ℂ) * μ 0 +
        ∑ n ∈ Finset.range M,
          (Complex.I / (Real.pi * ((2 * n + 1 : ℕ) : ℂ))) *
            (μ ((2 * n + 1 : ℕ) : ℤ) *
                Complex.exp (Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ)) -
              μ (-((2 * n + 1 : ℕ) : ℤ)) *
                Complex.exp (-Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ))) := by
  induction M with
  | zero =>
      simp [symmFourierPartialSum_apply, periodicFourierCoeff_unitStepDatum]
  | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      simp only [symmFourierPartialSum_apply]
      have hset :
          Finset.Icc (-((2 * (M + 1) : ℕ) : ℤ)) ((2 * (M + 1) : ℕ) : ℤ) =
            insert ((2 * M + 2 : ℕ) : ℤ)
              (insert (-((2 * M + 2 : ℕ) : ℤ))
                (insert ((2 * M + 1 : ℕ) : ℤ)
                  (insert (-((2 * M + 1 : ℕ) : ℤ))
                    (Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ))))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hev1 : periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) ((2 * M + 2 : ℕ) : ℤ) =
          0 := by
        rw [periodicFourierCoeff_unitStepDatum,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity : ((2 * M + 2 : ℕ) : ℤ) ≠ 0),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨(M + 1 : ℤ), by omega⟩ h]
      have hev2 : periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) (-((2 * M + 2 : ℕ) : ℤ)) =
          0 := by
        rw [periodicFourierCoeff_unitStepDatum,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : -((2 * M + 2 : ℕ) : ℤ) ≠ 0),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨-(M + 1 : ℤ), by omega⟩ h]
      have hodd1 : periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) ((2 * M + 1 : ℕ) : ℤ) =
          Complex.I / (Real.pi * ((2 * M + 1 : ℕ) : ℂ)) := by
        rw [periodicFourierCoeff_unitStepDatum,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ((2 * M + 1 : ℕ) : ℤ) ≠ 0),
          ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨M, by omega⟩)]
        simp only [Int.cast_natCast]
      have hodd2 :
          periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) (-((2 * M + 1 : ℕ) : ℤ)) =
            -(Complex.I / (Real.pi * ((2 * M + 1 : ℕ) : ℂ))) := by
        rw [periodicFourierCoeff_unitStepDatum,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : -((2 * M + 1 : ℕ) : ℤ) ≠ 0),
          ite_eq_right_iff.mpr fun h ↦
            absurd h (Int.not_even_iff_odd.mpr ⟨-(M : ℤ) - 1, by omega⟩)]
        rw [Int.cast_neg, Int.cast_natCast, mul_neg, div_neg]
      rw [hev1, hev2, hodd1, hodd2]
      simp only [zero_mul, zero_add, Int.cast_neg, Int.cast_natCast]
      have hneg_exp :
          Complex.exp (Complex.I * -((2 * M + 1 : ℕ) : ℂ) * (x : ℂ)) =
            Complex.exp (-Complex.I * ((2 * M + 1 : ℕ) : ℂ) * (x : ℂ)) := by
        congr 1; ring
      rw [hneg_exp]
      ring

private lemma exp_sub_exp_eq_two_mul_I_mul_sin (n : ℕ) (x : ℝ) :
    Complex.exp (Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ)) -
        Complex.exp (-Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ)) =
      2 * Complex.I * (Real.sin ((2 * n + 1 : ℝ) * x) : ℂ) := by
  have h1 : Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ) =
      (((2 * n + 1 : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : -Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ) =
      (((-((2 * n + 1 : ℝ) * x) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  norm_cast
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma exp_add_exp_eq_two_mul_cos (n : ℕ) (x : ℝ) :
    Complex.exp (Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ)) +
        Complex.exp (-Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ)) =
      2 * (Real.cos ((2 * n + 1 : ℝ) * x) : ℂ) := by
  have h1 : Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ) =
      (((2 * n + 1 : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : -Complex.I * ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ) =
      (((-((2 * n + 1 : ℝ) * x) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  norm_cast
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma two_mul_I_div_pi_mul_odd_eq (n : ℕ) (s t : ℝ) :
    ((-(4 / Real.pi) * (s / (2 * n + 1 : ℝ)) * t : ℝ) : ℂ) =
      2 * (Complex.I / (Real.pi * ((2 * n + 1 : ℕ) : ℂ)) *
        ((s : ℂ) * (2 * Complex.I * (t : ℂ)))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hm : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  push_cast
  field_simp [hpi, hm]
  rw [Complex.I_sq]
  ring

private lemma two_mul_I_sq_div_pi_mul_odd_eq (n : ℕ) (s t : ℝ) :
    ((-(4 / Real.pi) * (s / (2 * n + 1 : ℝ)) * t : ℝ) : ℂ) =
      2 * Complex.I * (Complex.I / (Real.pi * ((2 * n + 1 : ℕ) : ℂ)) *
        ((s : ℂ) * (2 * (t : ℂ)))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hm : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  push_cast
  field_simp [hpi, hm]
  rw [Complex.I_sq]
  ring

private lemma partialSum_stepCos_eq_complex {N : ℕ} (hN : 1 ≤ N) (p q M : ℕ) (x : ℝ) :
    ((∑ n ∈ Finset.range M,
        -(4 / Real.pi) *
          (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
            (2 * n + 1 : ℝ)) *
          Real.sin ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) =
      2 * symmFourierPartialSum
        (fun k : ℤ ↦
          periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k *
            cosMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q k) (2 * M) x - 1 := by
  rw [symmFourierPartialSum_two_mul_unitStep]
  have h0 : cosMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q 0 = 1 := by
    simp [cosMultiplier_apply, zero_pow (by omega : N ≠ 0)]
  rw [h0, mul_one, mul_add]
  have h1 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [h1, add_sub_cancel_left, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcos_neg :
      cosMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q (-((2 * n + 1 : ℕ) : ℤ)) =
        cosMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q ((2 * n + 1 : ℕ) : ℤ) := by
    simp only [cosMultiplier_apply, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_neg,
      Int.cast_natCast]
    rcases Nat.even_or_odd N with hev | hodd
    · rw [hev.neg_pow]
    · rw [hodd.neg_pow, neg_mul, Real.cos_neg]
  rw [hcos_neg, ← mul_sub, cosMultiplier_apply, exp_sub_exp_eq_two_mul_I_mul_sin]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast]
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    two_mul_I_div_pi_mul_odd_eq n
      (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))))
      (Real.sin ((2 * n + 1 : ℝ) * x))

private lemma partialSum_stepSinEven_eq_complex {N : ℕ} (hN : 1 ≤ N) (hNeven : Even N)
    (p q M : ℕ) (x : ℝ) :
    ((∑ n ∈ Finset.range M,
        -(4 / Real.pi) *
          (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
            (2 * n + 1 : ℝ)) *
          Real.sin ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) =
      2 * symmFourierPartialSum
        (fun k : ℤ ↦
          periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k *
            sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q k) (2 * M) x := by
  rw [symmFourierPartialSum_two_mul_unitStep]
  have h0 : sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q 0 = 0 := by
    simp [sinMultiplier_apply, zero_pow (by omega : N ≠ 0)]
  rw [h0, mul_zero, zero_add, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsin_neg :
      sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q (-((2 * n + 1 : ℕ) : ℤ)) =
        sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q ((2 * n + 1 : ℕ) : ℤ) := by
    simp only [sinMultiplier_apply, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_neg,
      Int.cast_natCast, hNeven.neg_pow]
  rw [hsin_neg, ← mul_sub, sinMultiplier_apply, exp_sub_exp_eq_two_mul_I_mul_sin]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast]
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    two_mul_I_div_pi_mul_odd_eq n
      (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))))
      (Real.sin ((2 * n + 1 : ℝ) * x))

private lemma partialSum_stepSinOdd_eq_complex {N : ℕ} (hN : 1 ≤ N) (hNodd : Odd N)
    (p q M : ℕ) (x : ℝ) :
    ((∑ n ∈ Finset.range M,
        -(4 / Real.pi) *
          (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
            (2 * n + 1 : ℝ)) *
          Real.cos ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) =
      2 * Complex.I * symmFourierPartialSum
        (fun k : ℤ ↦
          periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k *
            sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q k) (2 * M) x := by
  rw [symmFourierPartialSum_two_mul_unitStep]
  have h0 : sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q 0 = 0 := by
    simp [sinMultiplier_apply, zero_pow (by omega : N ≠ 0)]
  rw [h0, mul_zero, zero_add, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsin_neg :
      sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q (-((2 * n + 1 : ℕ) : ℤ)) =
        -sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q ((2 * n + 1 : ℕ) : ℤ) := by
    simp only [sinMultiplier_apply, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_neg,
      Int.cast_natCast, hNodd.neg_pow, neg_mul, Real.sin_neg, Complex.ofReal_neg]
  conv_rhs =>
    rw [hsin_neg, neg_mul, sub_neg_eq_add, ← mul_add, sinMultiplier_apply,
      exp_add_exp_eq_two_mul_cos]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_natCast]
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    two_mul_I_sq_div_pi_mul_odd_eq n
      (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))))
      (Real.cos ((2 * n + 1 : ℝ) * x))

private lemma tendsto_two_mul_unitStep_mul {q j₀ : ℕ} (hq : 0 < q) (hj₀ : j₀ < 2 * q)
    {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ)))
    {m : ℤ → ℂ} (hper_m : ∀ k : ℤ, m (k + 2 * (q : ℤ)) = m k) :
    Tendsto
      (fun M : ℕ ↦
        symmFourierPartialSum
          (fun k : ℤ ↦ periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ)) k * m k)
          (2 * M) x)
      atTop
      (𝓝 (∑ j ∈ Finset.range (2 * q),
        idftCoeff q m j * (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0))) := by
  have hinfo (j : ℕ) (hj : j < 2 * q) := unitStepDatum_sub_rational_info hq hj₀ hj hx
  have hper_u : Function.Periodic (fun t : ℝ ↦ (unitStepDatum t : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp [periodic_unitStepDatum t]
  have hrev := hasSymmFourierSum_mul_of_periodic_of_continuousAt hq hper_m hper_u
    boundedVariationOn_complex_unitStepDatum fun j hj ↦ (hinfo j hj).1
  rw [hasSymmFourierSum_iff] at hrev
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hsum :
      ∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j * (unitStepDatum (x - Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) =
        ∑ j ∈ Finset.range (2 * q),
          idftCoeff q m j * (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(hinfo j (Finset.mem_range.mp hj)).2]
  rw [hsum] at hrev
  exact hrev.comp htwo

/-- On every open subinterval $(\pi j_0 / q, \pi (j_0 + 1) / q)$ ($j_0 < 2q$), the cosine step
series converges to the piecewise-constant box combination
$\sum_{j=0}^{2q-1} a_j(p/q) \sigma^{j,q}(x)$. -/
theorem beam_le1_cos {N : ℕ} (hN : 2 ≤ N) (p : ℕ) {q j₀ : ℕ} (hq : 0 < q) (hj₀ : j₀ < 2 * q)
    {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    HasOneSidedSum
      (fun n : ℕ ↦
        -(4 / Real.pi) *
          (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
            (2 * n + 1 : ℝ)) *
          Real.sin ((2 * n + 1 : ℝ) * x))
      (∑ j ∈ Finset.range (2 * q), stepCosCoeff N p q j * boxFun j q x) := by
  rw [sum_mul_boxFun_eq hj₀ _ ⟨hx.1.le, hx.2⟩, hasOneSidedSum_iff]
  have htendC := ((tendsto_two_mul_unitStep_mul hq hj₀ hx
    (cosMultiplier_periodic (isIntegralPolynomial_X_pow N) (p : ℤ) hq)).const_mul
      (2 : ℂ)).sub_const (1 : ℂ)
  have htendR := Complex.continuous_re.continuousAt.tendsto.comp htendC
  rw [show
      (2 *
        (∑ j ∈ Finset.range (2 * q),
          idftCoeff q (cosMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q) j *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)) - 1).re =
        stepCosCoeff N p q j₀ by
      rw [stepCosCoeff_def]
      simp_rw [cosRevivalCoeff_eq_idftCoeff]] at htendR
  refine htendR.congr fun M ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← partialSum_stepCos_eq_complex (by omega : 1 ≤ N) p q M x, Complex.ofReal_re]

/-- For even $N \ge 2$, the sine-sine step series converges to
$\sum_{j=0}^{2q-1} b_j(p/q) \sigma^{j,q}(x)$ on every open subinterval
$(\pi j_0 / q, \pi (j_0 + 1) / q)$. -/
theorem beam_le1_sin_even {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) (p : ℕ) {q j₀ : ℕ}
    (hq : 0 < q) (hj₀ : j₀ < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    HasOneSidedSum
      (fun n : ℕ ↦
        -(4 / Real.pi) *
          (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
            (2 * n + 1 : ℝ)) *
          Real.sin ((2 * n + 1 : ℝ) * x))
      (∑ j ∈ Finset.range (2 * q), stepSinEvenCoeff N p q j * boxFun j q x) := by
  rw [sum_mul_boxFun_eq hj₀ _ ⟨hx.1.le, hx.2⟩, hasOneSidedSum_iff]
  have htendR := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_two_mul_unitStep_mul hq hj₀ hx
      (sinMultiplier_periodic (isIntegralPolynomial_X_pow N) (p : ℤ) hq)).const_mul (2 : ℂ))
  rw [show
      (2 *
        ∑ j ∈ Finset.range (2 * q),
          idftCoeff q (sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q) j *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re =
        stepSinEvenCoeff N p q j₀ by
      rw [stepSinEvenCoeff_def]
      simp_rw [sinRevivalCoeff_eq_idftCoeff]] at htendR
  refine htendR.congr fun M ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← partialSum_stepSinEven_eq_complex (by omega : 1 ≤ N) hNeven p q M x, Complex.ofReal_re]

/-- For odd $N \ge 2$, the sine-cosine step series converges to
$\sum_{j=0}^{2q-1} \tilde{b}_j(p/q) \sigma^{j,q}(x)$ on every open subinterval
$(\pi j_0 / q, \pi (j_0 + 1) / q)$. -/
theorem beam_le1_sin_odd {N : ℕ} (hN : 2 ≤ N) (hNodd : Odd N) (p : ℕ) {q j₀ : ℕ}
    (hq : 0 < q) (hj₀ : j₀ < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    HasOneSidedSum
      (fun n : ℕ ↦
        -(4 / Real.pi) *
          (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
            (2 * n + 1 : ℝ)) *
          Real.cos ((2 * n + 1 : ℝ) * x))
      (∑ j ∈ Finset.range (2 * q), stepSinOddCoeff N p q j * boxFun j q x) := by
  rw [sum_mul_boxFun_eq hj₀ _ ⟨hx.1.le, hx.2⟩, hasOneSidedSum_iff]
  have htendR := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_two_mul_unitStep_mul hq hj₀ hx
      (sinMultiplier_periodic (isIntegralPolynomial_X_pow N) (p : ℤ) hq)).const_mul
        (2 * Complex.I))
  rw [show
      (2 * Complex.I *
        ∑ j ∈ Finset.range (2 * q),
          idftCoeff q (sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q) j *
            (if q ≤ (j₀ + 2 * q - j) % (2 * q) then (1 : ℂ) else 0)).re =
        stepSinOddCoeff N p q j₀ by
      rw [stepSinOddCoeff_def]
      simp_rw [sinRevivalCoeff_eq_idftCoeff]] at htendR
  refine htendR.congr fun M ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← partialSum_stepSinOdd_eq_complex (by omega : 1 ≤ N) hNodd p q M x, Complex.ofReal_re]

private lemma exists_bound_symmFourierPartialSum_unitStep_mul {q : ℕ} (hq : 0 < q) {m : ℤ → ℂ}
    (hper : ∀ k : ℤ, m (k + 2 * (q : ℤ)) = m k) :
    ∃ B : ℝ, ∀ (M : ℕ) (x : ℝ),
      ‖symmFourierPartialSum
        (fun k : ℤ ↦ periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ)) k * m k) M x‖ ≤
        B := by
  let C : ℝ := (16 + 2 * Real.pi) / (2 * Real.pi)
  refine ⟨(∑ j ∈ Finset.range (2 * q), ‖idftCoeff q m j‖) * C, fun M x ↦ ?_⟩
  rw [symmFourierPartialSum_mul_of_periodic hq hper]
  calc
    ‖∑ j ∈ Finset.range (2 * q),
        idftCoeff q m j *
          symmFourierPartialSum (periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ))) M
            (x - Real.pi * (j : ℝ) / (q : ℝ))‖
      ≤ ∑ j ∈ Finset.range (2 * q),
          ‖idftCoeff q m j *
            symmFourierPartialSum (periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ))) M
              (x - Real.pi * (j : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (2 * q), ‖idftCoeff q m j‖ * C := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_symmFourierPartialSum_unitStepDatum_le M _) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (2 * q), ‖idftCoeff q m j‖) * C := (Finset.sum_mul _ _ _).symm

/-- Uniform partial-sum bound for the cosine step series, enabling dominated convergence. -/
theorem exists_bound_partialSum_stepCos {N : ℕ} (hN : 1 ≤ N) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ B : ℝ, ∀ (M : ℕ) (x : ℝ),
      |∑ n ∈ Finset.range M,
          -(4 / Real.pi) *
            (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.sin ((2 * n + 1 : ℝ) * x)| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_symmFourierPartialSum_unitStep_mul hq
    (cosMultiplier_periodic (isIntegralPolynomial_X_pow N) (p : ℤ) hq)
  refine ⟨2 * B + 1, fun M x ↦ ?_⟩
  let S : ℂ := symmFourierPartialSum
    (fun k : ℤ ↦ periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k *
      cosMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q k) (2 * M) x
  have heq := partialSum_stepCos_eq_complex hN p q M x
  have hnorm :
      |∑ n ∈ Finset.range M,
          -(4 / Real.pi) *
            (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.sin ((2 * n + 1 : ℝ) * x)| = ‖2 * S - 1‖ := by
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  calc
    ‖(2 : ℂ) * S - 1‖ ≤ ‖(2 : ℂ) * S‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 * ‖S‖ + 1 := by rw [norm_mul, Complex.norm_ofNat, norm_one]
    _ ≤ 2 * B + 1 := by linarith [hB (2 * M) x]

/-- Uniform partial-sum bound for the even-order sine step series, enabling dominated convergence
for term-by-term integration. -/
theorem exists_bound_partialSum_stepSinEven {N : ℕ} (hN : 1 ≤ N) (hNeven : Even N) (p : ℕ)
    {q : ℕ} (hq : 0 < q) :
    ∃ B : ℝ, ∀ (M : ℕ) (x : ℝ),
      |∑ n ∈ Finset.range M,
          -(4 / Real.pi) *
            (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.sin ((2 * n + 1 : ℝ) * x)| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_symmFourierPartialSum_unitStep_mul hq
    (sinMultiplier_periodic (isIntegralPolynomial_X_pow N) (p : ℤ) hq)
  refine ⟨2 * B, fun M x ↦ ?_⟩
  let S : ℂ := symmFourierPartialSum
    (fun k : ℤ ↦ periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k *
      sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q k) (2 * M) x
  have heq := partialSum_stepSinEven_eq_complex hN hNeven p q M x
  have hnorm :
      |∑ n ∈ Finset.range M,
          -(4 / Real.pi) *
            (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.sin ((2 * n + 1 : ℝ) * x)| = ‖2 * S‖ := by
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (hB (2 * M) x) (by positivity)

/-- Uniform partial-sum bound for the odd-order sine step series, enabling dominated convergence for
term-by-term integration. -/
theorem exists_bound_partialSum_stepSinOdd {N : ℕ} (hN : 1 ≤ N) (hNodd : Odd N) (p : ℕ)
    {q : ℕ} (hq : 0 < q) :
    ∃ B : ℝ, ∀ (M : ℕ) (x : ℝ),
      |∑ n ∈ Finset.range M,
          -(4 / Real.pi) *
            (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.cos ((2 * n + 1 : ℝ) * x)| ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_symmFourierPartialSum_unitStep_mul hq
    (sinMultiplier_periodic (isIntegralPolynomial_X_pow N) (p : ℤ) hq)
  refine ⟨2 * B, fun M x ↦ ?_⟩
  let S : ℂ := symmFourierPartialSum
    (fun k : ℤ ↦ periodicFourierCoeff (fun t ↦ (unitStepDatum t : ℂ)) k *
      sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) (p : ℤ) q k) (2 * M) x
  have heq := partialSum_stepSinOdd_eq_complex hN hNodd p q M x
  have hnorm :
      |∑ n ∈ Finset.range M,
          -(4 / Real.pi) *
            (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.cos ((2 * n + 1 : ℝ) * x)| = ‖2 * Complex.I * S‖ := by
    rw [← heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  exact mul_le_mul_of_nonneg_left (hB (2 * M) x) (by positivity)

end

end Papers.arxiv_2309_14890
